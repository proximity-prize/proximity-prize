import ProximityPrize.SubmissionLower.Heights99Core

section MergedDet99
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
namespace Koala6980.Height2415

namespace Main99_0
section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 7200 48428 3135292 i
private def rightHeight (i:ℕ):=slopeValue 7200 48428 1494526 i
private def rowHeight (i:ℕ):=slopeValue 7200 48428 4629818 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3135292 ≤ 7200*i + 48428*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:1494526 ≤ 7200*j + 48428*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10690,leftHeight i.val) = 14347:=
  sum_trim _ _ 436 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 15205,rightHeight i.val) = 3322:=
  sum_trim _ _ 208 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10690 + 15205),rowHeight i.val) = 31108:=
  sum_trim _ _ 644 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7200 * i + 48428 * l < 3135292 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7200 * i + 48428 * l < 1494526 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 13439 ∣ Polynomial.resultant F G 10690 15205:=by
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

private def leftHeight (i:ℕ):=slopeValue 7200 48428 3135292 i
private def rightHeight (i:ℕ):=slopeValue 7200 48428 2194472 i
private def rowHeight (i:ℕ):=slopeValue 7200 48428 5329764 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3135292 ≤ 7200*i + 48428*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:2194472 ≤ 7200*j + 48428*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10690,leftHeight i.val) = 14347:=
  sum_trim _ _ 436 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 15205,rightHeight i.val) = 7082:=
  sum_trim _ _ 305 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10690 + 15205),rowHeight i.val) = 41160:=
  sum_trim _ _ 741 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7200 * i + 48428 * l < 3135292 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7200 * i + 48428 * l < 2194472 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 19731 ∣ Polynomial.resultant F G 10690 15205:=by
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

private def leftHeight (i:ℕ):=slopeValue 7200 48428 3135292 i
private def rightHeight (i:ℕ):=slopeValue 7200 48428 2272874 i
private def rowHeight (i:ℕ):=slopeValue 7200 48428 5408166 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3135292 ≤ 7200*i + 48428*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:2272874 ≤ 7200*j + 48428*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10690,leftHeight i.val) = 14347:=
  sum_trim _ _ 436 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 15205,rightHeight i.val) = 7589:=
  sum_trim _ _ 316 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10690 + 15205),rowHeight i.val) = 42373:=
  sum_trim _ _ 752 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7200 * i + 48428 * l < 3135292 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7200 * i + 48428 * l < 2272874 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 20437 ∣ Polynomial.resultant F G 10690 15205:=by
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

private def leftHeight (i:ℕ):=slopeValue 7200 48428 3135292 i
private def rightHeight (i:ℕ):=slopeValue 7200 48428 2312075 i
private def rowHeight (i:ℕ):=slopeValue 7200 48428 5447367 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3135292 ≤ 7200*i + 48428*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:2312075 ≤ 7200*j + 48428*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10690,leftHeight i.val) = 14347:=
  sum_trim _ _ 436 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 15205,rightHeight i.val) = 7850:=
  sum_trim _ _ 322 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10690 + 15205),rowHeight i.val) = 42986:=
  sum_trim _ _ 757 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7200 * i + 48428 * l < 3135292 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7200 * i + 48428 * l < 2312075 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 20789 ∣ Polynomial.resultant F G 10690 15205:=by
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

private def leftHeight (i:ℕ):=slopeValue 7200 48428 3135292 i
private def rightHeight (i:ℕ):=slopeValue 7200 48428 2334449 i
private def rowHeight (i:ℕ):=slopeValue 7200 48428 5469741 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3135292 ≤ 7200*i + 48428*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:2334449 ≤ 7200*j + 48428*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10690,leftHeight i.val) = 14347:=
  sum_trim _ _ 436 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 15205,rightHeight i.val) = 8002:=
  sum_trim _ _ 325 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10690 + 15205),rowHeight i.val) = 43337:=
  sum_trim _ _ 760 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7200 * i + 48428 * l < 3135292 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7200 * i + 48428 * l < 2334449 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 20988 ∣ Polynomial.resultant F G 10690 15205:=by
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

private def leftHeight (i:ℕ):=slopeValue 7200 48428 3135292 i
private def rightHeight (i:ℕ):=slopeValue 7200 48428 2351276 i
private def rowHeight (i:ℕ):=slopeValue 7200 48428 5486568 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3135292 ≤ 7200*i + 48428*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:2351276 ≤ 7200*j + 48428*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10690,leftHeight i.val) = 14347:=
  sum_trim _ _ 436 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 15205,rightHeight i.val) = 8116:=
  sum_trim _ _ 327 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10690 + 15205),rowHeight i.val) = 43605:=
  sum_trim _ _ 763 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7200 * i + 48428 * l < 3135292 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7200 * i + 48428 * l < 2351276 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 21142 ∣ Polynomial.resultant F G 10690 15205:=by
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

theorem ray99 (i : ℕ) (hi:i≤5) : RayOrder 2400 3135292 (rhs99 i) (K99 i) := by
  interval_cases i
  · exact Main99_0.resultant_order_2415
  · exact Main99_1.resultant_order_2415
  · exact Main99_2.resultant_order_2415
  · exact Main99_3.resultant_order_2415
  · exact Main99_4.resultant_order_2415
  · exact Main99_5.resultant_order_2415

end Koala6980.Height2415

end MergedDet99

section MergedExtras99
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
noncomputable section
namespace Koala6980.Height2415
open Polynomial Finset
open K1 K1_13 K1_13_4_3 K1_13_4_5 Low6969Fat
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines translate_map)
open P3_6_4 (moving_lower total_prod index_prod eval_prod_factor_ne_zero resultant_taylor_formal)
open Koala6971.HeightContact (seed_motion filteredRows)
open Koala6971.HeightFactors
open Koala6979.Finish14
open FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators

variable {w:I → K} {Γ: Finset K} {s:K → Polynomial K}
abbrev Agree99 (w:I → K) (Γ:Finset K) (s:K → Polynomial K) :=
  ∀ γ ∈ Γ,∃ T:Finset I,179497 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i

theorem extra99 (hw:Agree99 w Γ s) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 2400) {i r n c t:ℕ}
    (f:GenericRow) (hi:Irreducible f) (ha:0 < jetTotal f)
    (hu:0 < seedDegree f) (hj:jetIndex f=2)
    (ht:conditions99 (jetTotal f) (seedDegree f) i r n c t) :
    ∃ Q : Lower, Q ≠ 0 ∧
      176132545+Q.totalDegree ≤ largeMax99 i ∧
      59558500+lowerIndex Q ≤ largeIdx99 i ∧
      ∀ γ ∈ Γ,
        MvPolynomial.eval (atPoint (inclConst (P.z γ)) (trajectory (extend (s γ)))) f = 0 →
          Q ∈ RingHom.ker (MvPolynomial.eval (trajectory (extend (s γ)))) ^ K99 i := by
  classical
  obtain ⟨_,_,_,hrn,hbnd,hjnd,acc,cost,low,_⟩:=ht
  have rank := second99 w P L hh acc
  obtain ⟨Q,hQ,havoid⟩ :
      ∃ Q ∈ filteredRows w P L 2400 t,¬ f ∣ toGeneric Q := by
    by_contra! h
    have hh:=single99 (plan99 t c) rank hi ha hu h
    have hn:=hh.mix rfl (jetTotal f-1) 2 (seedDegree f) hu le_rfl (by omega) hj.ge le_rfl
    change c < _ at hn
    rw [fast_eq99] at hn
    exact (not_lt_of_ge low) hn
  let G:=toGeneric Q
  have hrel:IsRelPrime f G:=hi.isRelPrime_iff_not_dvd.mpr havoid
  have caps:Caps27 secondBox G:=necessary_caps (plan99 t c) hQ
  have hb:jetTotal G≤6820:=caps.1.1
  have hJ:jetIndex G≤2300:=caps.1.2.1
  have hs:seedDegree G≤15205:=caps.2
  let R:=actualSeedResultant f G
  obtain ⟨htot,hind⟩:=K1_13_4_5_2.proof f G
  refine ⟨R^n,pow_ne_zero _ (actual_resultant_ne_zero hi hu hrel),?_,?_,?_⟩
  · have H:R.totalDegree ≤ 6820*seedDegree f+jetTotal f*15205:=by
      refine htot.trans ?_
      rw [mul_comm 6820,mul_comm (jetTotal f) 15205,add_comm (seedDegree f*6820)]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hs) (Nat.mul_le_mul_left _ hb)
    refine le_trans (Nat.add_le_add_left ?_ _) hbnd
    exact (MvPolynomial.totalDegree_pow R n).trans (by rw [mul_comm];exact Nat.mul_le_mul_right _ H)
  · have H:lowerIndex R ≤ 2300*seedDegree f+2*15205:=by
      refine hind.trans ?_
      rw [hj,mul_comm 2300,mul_comm 2 15205,add_comm (seedDegree f*2300)]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hs) (Nat.mul_le_mul_left _ hJ)
    refine le_trans (Nat.add_le_add_left ?_ _) hjnd
    rw [lowerIndex_eq_weighted] at H ⊢
    exact (MvPolynomial.weightedTotalDegree_pow_le _ R n).trans (by rw [mul_comm];exact Nat.mul_le_mul_right _ H)
  · intro γ hγ hz
    let d:=903228904-t
    have ord:=filtered_order_80L (d:=d) hw P L hh (by unfold d;omega) Q hQ hγ
    have ho:=aux_order99 2400 f G (inclConst (P.z γ)) (trajectory (extend (s γ)))
      (by decide) (by decide) hu hz r d (by unfold d;omega) ord
    have hmem:=lower_order_mem ho
    apply Ideal.pow_le_pow_right hrn
    rw [pow_mul]
    exact Ideal.pow_mem_pow hmem _

end Koala6980.Height2415
end


end MergedExtras99
