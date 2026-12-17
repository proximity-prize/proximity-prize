import ProximityPrize.SubmissionLower.Heights99Core
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
namespace Koala6980.Height2415

namespace Main99_0
section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 7281 48447 3216069 i
private def rightHeight (i:ℕ):=slopeValue 7281 48447 1522386 i
private def rowHeight (i:ℕ):=slopeValue 7281 48447 4738455 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3216069 ≤ 7281*i + 48447*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:1522386 ≤ 7281*j + 48447*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10690,leftHeight i.val) = 14917:=
  sum_trim _ _ 442 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 15205,rightHeight i.val) = 3407:=
  sum_trim _ _ 210 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10690 + 15205),rowHeight i.val) = 32200:=
  sum_trim _ _ 651 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7281 * i + 48447 * l < 3216069 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7281 * i + 48447 * l < 1522386 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 13768 ∣ Polynomial.resultant F G 10690 15205:=by
  have hf: ∀ i,(Polynomial.X:Polynomial R) ^ (leftHeight i) ∣ F.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    unfold leftHeight slopeValue at hl
    omega
  have hg: ∀ i,(Polynomial.X:Polynomial R) ^ (rightHeight i) ∣ G.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    unfold rightHeight slopeValue at hl
    omega
  unfold Polynomial.resultant
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=10690) (n:=15205))
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_left,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - leftHeight j.val ≤ rightHeight (i.val - j.val) by omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_right,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le (i.val - j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - rightHeight j.val ≤ leftHeight (i.val - j.val) by omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add,rowHeight_sum]
    simp only [colHeight,Fin.addCases_left,Fin.addCases_right,leftHeight_sum,rightHeight_sum]
    decide

end Determinants
end Main99_0

namespace Main99_1
section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 7281 48447 3216069 i
private def rightHeight (i:ℕ):=slopeValue 7281 48447 2226416 i
private def rowHeight (i:ℕ):=slopeValue 7281 48447 5442485 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3216069 ≤ 7281*i + 48447*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:2226416 ≤ 7281*j + 48447*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10690,leftHeight i.val) = 14917:=
  sum_trim _ _ 442 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 15205,rightHeight i.val) = 7202:=
  sum_trim _ _ 306 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10690 + 15205),rowHeight i.val) = 42416:=
  sum_trim _ _ 748 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7281 * i + 48447 * l < 3216069 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7281 * i + 48447 * l < 2226416 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 20138 ∣ Polynomial.resultant F G 10690 15205:=by
  have hf: ∀ i,(Polynomial.X:Polynomial R) ^ (leftHeight i) ∣ F.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    unfold leftHeight slopeValue at hl
    omega
  have hg: ∀ i,(Polynomial.X:Polynomial R) ^ (rightHeight i) ∣ G.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    unfold rightHeight slopeValue at hl
    omega
  unfold Polynomial.resultant
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=10690) (n:=15205))
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_left,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - leftHeight j.val ≤ rightHeight (i.val - j.val) by omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_right,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le (i.val - j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - rightHeight j.val ≤ leftHeight (i.val - j.val) by omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add,rowHeight_sum]
    simp only [colHeight,Fin.addCases_left,Fin.addCases_right,leftHeight_sum,rightHeight_sum]
    decide

end Determinants
end Main99_1

namespace Main99_2
section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 7281 48447 3216069 i
private def rightHeight (i:ℕ):=slopeValue 7281 48447 2305275 i
private def rowHeight (i:ℕ):=slopeValue 7281 48447 5521344 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3216069 ≤ 7281*i + 48447*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:2305275 ≤ 7281*j + 48447*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10690,leftHeight i.val) = 14917:=
  sum_trim _ _ 442 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 15205,rightHeight i.val) = 7715:=
  sum_trim _ _ 317 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10690 + 15205),rowHeight i.val) = 43650:=
  sum_trim _ _ 759 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7281 * i + 48447 * l < 3216069 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7281 * i + 48447 * l < 2305275 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 20851 ∣ Polynomial.resultant F G 10690 15205:=by
  have hf: ∀ i,(Polynomial.X:Polynomial R) ^ (leftHeight i) ∣ F.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    unfold leftHeight slopeValue at hl
    omega
  have hg: ∀ i,(Polynomial.X:Polynomial R) ^ (rightHeight i) ∣ G.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    unfold rightHeight slopeValue at hl
    omega
  unfold Polynomial.resultant
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=10690) (n:=15205))
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_left,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - leftHeight j.val ≤ rightHeight (i.val - j.val) by omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_right,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le (i.val - j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - rightHeight j.val ≤ leftHeight (i.val - j.val) by omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add,rowHeight_sum]
    simp only [colHeight,Fin.addCases_left,Fin.addCases_right,leftHeight_sum,rightHeight_sum]
    decide

end Determinants
end Main99_2

namespace Main99_3
section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 7281 48447 3216069 i
private def rightHeight (i:ℕ):=slopeValue 7281 48447 2344705 i
private def rowHeight (i:ℕ):=slopeValue 7281 48447 5560774 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3216069 ≤ 7281*i + 48447*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:2344705 ≤ 7281*j + 48447*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10690,leftHeight i.val) = 14917:=
  sum_trim _ _ 442 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 15205,rightHeight i.val) = 7979:=
  sum_trim _ _ 323 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10690 + 15205),rowHeight i.val) = 44273:=
  sum_trim _ _ 764 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7281 * i + 48447 * l < 3216069 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7281 * i + 48447 * l < 2344705 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 21207 ∣ Polynomial.resultant F G 10690 15205:=by
  have hf: ∀ i,(Polynomial.X:Polynomial R) ^ (leftHeight i) ∣ F.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    unfold leftHeight slopeValue at hl
    omega
  have hg: ∀ i,(Polynomial.X:Polynomial R) ^ (rightHeight i) ∣ G.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    unfold rightHeight slopeValue at hl
    omega
  unfold Polynomial.resultant
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=10690) (n:=15205))
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_left,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - leftHeight j.val ≤ rightHeight (i.val - j.val) by omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_right,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le (i.val - j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - rightHeight j.val ≤ leftHeight (i.val - j.val) by omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add,rowHeight_sum]
    simp only [colHeight,Fin.addCases_left,Fin.addCases_right,leftHeight_sum,rightHeight_sum]
    decide

end Determinants
end Main99_3

namespace Main99_4
section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 7281 48447 3216069 i
private def rightHeight (i:ℕ):=slopeValue 7281 48447 2367209 i
private def rowHeight (i:ℕ):=slopeValue 7281 48447 5583278 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3216069 ≤ 7281*i + 48447*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:2367209 ≤ 7281*j + 48447*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10690,leftHeight i.val) = 14917:=
  sum_trim _ _ 442 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 15205,rightHeight i.val) = 8131:=
  sum_trim _ _ 326 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10690 + 15205),rowHeight i.val) = 44628:=
  sum_trim _ _ 767 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7281 * i + 48447 * l < 3216069 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7281 * i + 48447 * l < 2367209 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 21411 ∣ Polynomial.resultant F G 10690 15205:=by
  have hf: ∀ i,(Polynomial.X:Polynomial R) ^ (leftHeight i) ∣ F.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    unfold leftHeight slopeValue at hl
    omega
  have hg: ∀ i,(Polynomial.X:Polynomial R) ^ (rightHeight i) ∣ G.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    unfold rightHeight slopeValue at hl
    omega
  unfold Polynomial.resultant
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=10690) (n:=15205))
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_left,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - leftHeight j.val ≤ rightHeight (i.val - j.val) by omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_right,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le (i.val - j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - rightHeight j.val ≤ leftHeight (i.val - j.val) by omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add,rowHeight_sum]
    simp only [colHeight,Fin.addCases_left,Fin.addCases_right,leftHeight_sum,rightHeight_sum]
    decide

end Determinants
end Main99_4

namespace Main99_5
section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 7281 48447 3216069 i
private def rightHeight (i:ℕ):=slopeValue 7281 48447 2384135 i
private def rowHeight (i:ℕ):=slopeValue 7281 48447 5600204 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3216069 ≤ 7281*i + 48447*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:2384135 ≤ 7281*j + 48447*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10690,leftHeight i.val) = 14917:=
  sum_trim _ _ 442 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 15205,rightHeight i.val) = 8246:=
  sum_trim _ _ 328 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10690 + 15205),rowHeight i.val) = 44896:=
  sum_trim _ _ 770 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7281 * i + 48447 * l < 3216069 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7281 * i + 48447 * l < 2384135 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 21562 ∣ Polynomial.resultant F G 10690 15205:=by
  have hf: ∀ i,(Polynomial.X:Polynomial R) ^ (leftHeight i) ∣ F.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    unfold leftHeight slopeValue at hl
    omega
  have hg: ∀ i,(Polynomial.X:Polynomial R) ^ (rightHeight i) ∣ G.coeff i:=by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    unfold rightHeight slopeValue at hl
    omega
  unfold Polynomial.resultant
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=10690) (n:=15205))
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_left,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - leftHeight j.val ≤ rightHeight (i.val - j.val) by omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [Polynomial.sylvester,Matrix.of_apply,colHeight,Fin.addCases_right,Set.mem_Icc]
      split_ifs with h
      · have hr:=rowHeight_le (i.val - j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show rowHeight i.val - rightHeight j.val ≤ leftHeight (i.val - j.val) by omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add,rowHeight_sum]
    simp only [colHeight,Fin.addCases_left,Fin.addCases_right,leftHeight_sum,rightHeight_sum]
    decide

end Determinants
end Main99_5

theorem ray99 (i : ℕ) (hi:i≤5) : RayOrder 2427 3216069 (rhs99 i) (K99 i) := by
  interval_cases i
  · exact Main99_0.resultant_order_2415
  · exact Main99_1.resultant_order_2415
  · exact Main99_2.resultant_order_2415
  · exact Main99_3.resultant_order_2415
  · exact Main99_4.resultant_order_2415
  · exact Main99_5.resultant_order_2415

end Koala6980.Height2415
