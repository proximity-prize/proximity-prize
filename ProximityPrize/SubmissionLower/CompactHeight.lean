import ProximityPrize.SubmissionLower.CompactFinish
import ProximityPrize.SubmissionLower.Cover87

section Pack
/-! For agreement 179526 use the two sharp physical cuts at height 2421.
The row and column potentials all use the original ray 7263 i + 48457 t.
A lower requested order leaves more height for the middle window. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

namespace Koala6980.Height2415

section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 7263 48457 3270948 i
private def rightHeight (i:ℕ):=slopeValue 7263 48457 976871 i
private def rowHeight (i:ℕ):=slopeValue 7263 48457 4247819 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3270948 ≤ 7263*i + 48457*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:976871 ≤ 7263*j + 48457*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10297,leftHeight i.val) = 15460:=
  sum_trim _ _ 451 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 14433,rightHeight i.val) = 1435:=
  sum_trim _ _ 135 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10297 + 14433),rowHeight i.val) = 25973:=
  sum_trim _ _ 585 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7263 * i + 48457 * l < 3270948 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7263 * i + 48457 * l < 976871 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 8949 ∣ Polynomial.resultant F G 10297 14433:=by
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
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=10297) (n:=14433))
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


namespace Main88_1
section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 7263 48457 3270948 i
private def rightHeight (i:ℕ):=slopeValue 7263 48457 1257837 i
private def rowHeight (i:ℕ):=slopeValue 7263 48457 4528785 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3270948 ≤ 7263*i + 48457*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:1257837 ≤ 7263*j + 48457*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10297,leftHeight i.val) = 15460:=
  sum_trim _ _ 451 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 14433,rightHeight i.val) = 2349:=
  sum_trim _ _ 174 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10297 + 14433),rowHeight i.val) = 29498:=
  sum_trim _ _ 624 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7263 * i + 48457 * l < 3270948 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7263 * i + 48457 * l < 1257837 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 11648 ∣ Polynomial.resultant F G 10297 14433:=by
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
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=10297) (n:=14433))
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


end Main88_1

namespace Main88_2
section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 7263 48457 3270948 i
private def rightHeight (i:ℕ):=slopeValue 7263 48457 1332507 i
private def rowHeight (i:ℕ):=slopeValue 7263 48457 4603455 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3270948 ≤ 7263*i + 48457*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:1332507 ≤ 7263*j + 48457*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10297,leftHeight i.val) = 15460:=
  sum_trim _ _ 451 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 14433,rightHeight i.val) = 2631:=
  sum_trim _ _ 184 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10297 + 14433),rowHeight i.val) = 30474:=
  sum_trim _ _ 634 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7263 * i + 48457 * l < 3270948 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7263 * i + 48457 * l < 1332507 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 12363 ∣ Polynomial.resultant F G 10297 14433:=by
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
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=10297) (n:=14433))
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


end Main88_2

namespace Main88_3
section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 7263 48457 3270948 i
private def rightHeight (i:ℕ):=slopeValue 7263 48457 1356695 i
private def rowHeight (i:ℕ):=slopeValue 7263 48457 4627643 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3270948 ≤ 7263*i + 48457*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:1356695 ≤ 7263*j + 48457*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10297,leftHeight i.val) = 15460:=
  sum_trim _ _ 451 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 14433,rightHeight i.val) = 2725:=
  sum_trim _ _ 187 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10297 + 14433),rowHeight i.val) = 30795:=
  sum_trim _ _ 638 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7263 * i + 48457 * l < 3270948 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7263 * i + 48457 * l < 1356695 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 12600 ∣ Polynomial.resultant F G 10297 14433:=by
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
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=10297) (n:=14433))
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


end Main88_3

namespace Main88_4
section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 7263 48457 3270948 i
private def rightHeight (i:ℕ):=slopeValue 7263 48457 1191744 i
private def rowHeight (i:ℕ):=slopeValue 7263 48457 4462692 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:3270948 ≤ 7263*i + 48457*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:1191744 ≤ 7263*j + 48457*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 10297,leftHeight i.val) = 15460:=
  sum_trim _ _ 451 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 14433,rightHeight i.val) = 2114:=
  sum_trim _ _ 165 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (10297 + 14433),rowHeight i.val) = 28649:=
  sum_trim _ _ 615 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_2415 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,7263 * i + 48457 * l < 3270948 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,7263 * i + 48457 * l < 1191744 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 11017 ∣ Polynomial.resultant F G 10297 14433:=by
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
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=10297) (n:=14433))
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


end Main88_4

end Koala6980.Height2415
end Pack

section Pack
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

namespace Koala6980.Height2415
def BoundsReady := ∀ (b : CompactPhysical.Bound) (h : ℕ),
  (b.seed=10297 ∨ b.seed=14433) → CompactPhysical.Local b h

section Banks2415
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2
open CompactPhysical

private def lowBound : Bound := ⟨894359052,10297,by decide,by decide⟩

private theorem firstLayer2415 (known : BoundsReady) {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 2421) :
    Low6969Fat.HasRank27 w P L firstBox 894359052 1 := by
  refine CompactPhysical.left w P L lowBound rfl  (known lowBound _ (by decide)) ?_
  let h := P.H.natDegree
  change 1 + 262144*((10297+1)*10380274989985) + h*421632364775178606 ≤
    (10297+1)*((4518034+2258*h)*7204963881 + 10557609575819 + (131071+h)*20587754465129)
  change h ≤ 2421 at hh
  omega

private def highBound : Bound := ⟨896653129,14433,by decide,by decide⟩

private theorem secondLayer2415 (known : BoundsReady) {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 2421) :
    Koala6971.HeightFactors.CompactRank w P L 896653129 279471500763017132836 := by
  refine CompactPhysical.right w P L highBound rfl 279471500763017132836 (known highBound _ (by decide)) ?_
  let h := P.H.natDegree
  change 279471500763017132836 + 262144*((14433+1)*10380274989985) + h*574081136563112854 ≤
    (14433+1)*((6812111+2258*h)*7204963881 + 10557609575819 + (131071+h)*20587754465129)
  change h ≤ 2421 at hh
  omega

private def cfg2415:Koala6971.HeightFactors.Profile:=
  ⟨2421,896653129,279471500763017132836,0,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

namespace Main88_1
private def highBound : Bound := ⟨896372163,14433,by decide,by decide⟩

private theorem secondLayer2415 (known : BoundsReady) {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 2421) :
    Koala6971.HeightFactors.CompactRank w P L 896372163 250252056533481274369 := by
  refine CompactPhysical.right w P L highBound rfl 250252056533481274369 (known highBound _ (by decide)) ?_
  let h := P.H.natDegree
  change 250252056533481274369 + 262144*((14433+1)*10380274989985) + h*574081136563112854 ≤
    (14433+1)*((6531145+2258*h)*7204963881 + 10557609575819 + (131071+h)*20587754465129)
  change h ≤ 2421 at hh
  omega

private def cfg2415:Koala6971.HeightFactors.Profile:=
  ⟨2421,896372163,250252056533481274369,1,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

end Main88_1
namespace Main88_2
private def highBound : Bound := ⟨896297493,14433,by decide,by decide⟩

private theorem secondLayer2415 (known : BoundsReady) {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 2421) :
    Koala6971.HeightFactors.CompactRank w P L 896297493 242486586677990004148 := by
  refine CompactPhysical.right w P L highBound rfl 242486586677990004148 (known highBound _ (by decide)) ?_
  let h := P.H.natDegree
  change 242486586677990004148 + 262144*((14433+1)*10380274989985) + h*574081136563112854 ≤
    (14433+1)*((6456475+2258*h)*7204963881 + 10557609575819 + (131071+h)*20587754465129)
  change h ≤ 2421 at hh
  omega

private def cfg2415:Koala6971.HeightFactors.Profile:=
  ⟨2421,896297493,242486586677990004148,2,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

end Main88_2
namespace Main88_3
private def highBound : Bound := ⟨896273305,14433,by decide,by decide⟩

private theorem secondLayer2415 (known : BoundsReady) {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 2421) :
    Koala6971.HeightFactors.CompactRank w P L 896273305 239971122903367236673 := by
  refine CompactPhysical.right w P L highBound rfl 239971122903367236673 (known highBound _ (by decide)) ?_
  let h := P.H.natDegree
  change 239971122903367236673 + 262144*((14433+1)*10380274989985) + h*574081136563112854 ≤
    (14433+1)*((6432287+2258*h)*7204963881 + 10557609575819 + (131071+h)*20587754465129)
  change h ≤ 2421 at hh
  omega

private def cfg2415:Koala6971.HeightFactors.Profile:=
  ⟨2421,896273305,239971122903367236673,3,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

end Main88_3
namespace Main88_4
private def highBound : Bound := ⟨896438256,14433,by decide,by decide⟩

private theorem secondLayer2415 (known : BoundsReady) {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 2421) :
    Koala6971.HeightFactors.CompactRank w P L 896438256 257125419275156031736 := by
  refine CompactPhysical.right w P L highBound rfl 257125419275156031736 (known highBound _ (by decide)) ?_
  let h := P.H.natDegree
  change 257125419275156031736 + 262144*((14433+1)*10380274989985) + h*574081136563112854 ≤
    (14433+1)*((6597238+2258*h)*7204963881 + 10557609575819 + (131071+h)*20587754465129)
  change h ≤ 2421 at hh
  omega

private def cfg2415:Koala6971.HeightFactors.Profile:=
  ⟨2421,896438256,257125419275156031736,4,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

end Main88_4
end
end Banks2415
section ContactElimRay80
noncomputable section
open Polynomial Finset
open K1 K1_13 K1_13_4_3 K1_13_4_5 Low6969Fat
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight MixedOrder PairOrders CommonPair toGeneric
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines translate_map)
open P3_6_4 (moving_lower total_prod index_prod eval_prod_factor_ne_zero resultant_taylor_formal)
open Koala6971.HeightContact (seed_motion)
open FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators

private def weightAt80 (cap:ℕ) (a:SeedVar →₀ ℕ):ℕ:=
  (3 * cap) * a none + 48457 * a.some.degree

private theorem weightAt80_add (cap:ℕ) (a b:SeedVar →₀ ℕ) :
    weightAt80 cap (a + b) = weightAt80 cap a + weightAt80 cap b:=by
  have hd: (a + b).some.degree = a.some.degree + b.some.degree:=by
    change ((a + b).some.sum fun _ n => n) = (a.some.sum fun _ n => n) + (b.some.sum fun _ n => n)
    have hs: (a + b).some = a.some + b.some:=by ext i; rfl
    rw [hs,Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  unfold weightAt80
  rw [Finsupp.add_apply,hd,Nat.mul_add,Nat.mul_add]
  omega

private theorem weightAt80_le_71 (cap:ℕ) (a:SeedVar →₀ ℕ) :
    weightAt80 cap a ≤ Koala6971.HeightContact.weightAt cap a:=by
  change (3 * cap) * a none + 48457 * a.some.degree ≤ (3 * cap) * a none + 48651 * a.some.degree
  omega

private def OrderAtHeight80 (cap:ℕ) (F:GenericRow) (z:GenericX) (y:Fin 3 → GenericX) (d:ℕ):Prop:=
  ∀ a ∈ (K1_13_4.translate (atPoint z y) F).support,d ≤ weightAt80 cap a

private theorem orderAtHeight80_iff_coeff {cap d:ℕ} {F:GenericRow} {z:GenericX}
    {y:Fin 3 → GenericX} :
    OrderAtHeight80 cap F z y d ↔
      ∀ a,weightAt80 cap a < d → (K1_13_4.translate (atPoint z y) F).coeff a = 0:=by
  constructor
  · intro h a ha
    by_contra hne
    exact (Nat.not_lt_of_ge (h a (MvPolynomial.mem_support_iff.mpr hne))) ha
  · intro h a ha
    by_contra! hlt
    exact (MvPolynomial.mem_support_iff.mp ha) (h a hlt)

private theorem mixedHasse_order80 {cap d:ℕ} {F:PhysicalRow} {z:GenericX}
    {y:Fin 3 → GenericX} (a:SeedVar →₀ ℕ)
    (hF:OrderAtHeight80 cap (K1_13_4.toGeneric F) z y (d + weightAt80 cap a)) :
    OrderAtHeight80 cap (K1_13_4.toGeneric (mixedHasse a F)) z y d:=by
  apply orderAtHeight80_iff_coeff.mpr
  intro b hb
  have hlt:weightAt80 cap (a + b) < d + weightAt80 cap a:=by rw [weightAt80_add]; omega
  have hz:=orderAtHeight80_iff_coeff.mp hF _ hlt
  rw [← partial_eq_mixedHasse,K1_13_4.toGeneric,map_partial,translate_partial]
  exact coeff_partial_eq_zero _ _ _ hz

private def Bounded80L (F:Polynomial (Polynomial Geom)) (b:ℕ):Prop:=
  ∀ j,(F.coeff j).natDegree ≤ b + 48457 * j

private theorem bounded80L_mul {F G:Polynomial (Polynomial Geom)} {a b:ℕ}
    (hF:Bounded80L F a) (hG:Bounded80L G b):Bounded80L (F * G) (a + b):=by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum,Nat.mul_add]
  omega

private theorem bounded80L_C (f:Polynomial Geom) {a:ℕ} (hf:f.natDegree ≤ a) :
    Bounded80L (Polynomial.C f) a:=by
  intro j
  by_cases h:j = 0
  · simpa [h] using hf
  · simp [Polynomial.coeff_C,h]

private theorem bounded80L_prod {ι:Type*} (A:Finset ι)
    (f:ι → Polynomial (Polynomial Geom)) (b:ι → ℕ) (hf: ∀ i ∈ A,Bounded80L (f i) (b i)) :
    Bounded80L (∏ i ∈ A,f i) (∑ i ∈ A,b i):=by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using bounded80L_C (1:Polynomial Geom) (a:=0) (by simp)
  | insert i A hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact bounded80L_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem bounded80L_pow {f:Polynomial (Polynomial Geom)} {b:ℕ}
    (hf:Bounded80L f b) (n:ℕ):Bounded80L (f ^ n) (b * n):=by
  induction n with
  | zero => simpa using bounded80L_C (1:Polynomial Geom) (a:=0) (by simp)
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact bounded80L_mul ih hf

private theorem line_degree_80L (Q:Row 3) (T U:Polynomial Geom) (t:ℕ)
    (hQ:RawCut t Q) (hT:T.natDegree ≤ 131071) (hU:U.natDegree ≤ 179528)
    (j:ℕ): ((line Q T U).coeff j).natDegree ≤ t + 48457 * j:=by
  let b (i:Fin 3):ℕ:=131071 - i.val
  let F (i:Fin 3):Polynomial (Polynomial Geom):=
    Polynomial.C (K1_13.jet T i) + Polynomial.C (K1_13.jet U i) * Polynomial.X
  have hF (i:Fin 3):Bounded80L (F i) (b i):=by
    intro k
    have ht: (K1_13.jet T i).natDegree ≤ b i:=
      (natDegree_hasseDeriv_le T i.val).trans (Nat.sub_le_sub_right hT _)
    have hu: (K1_13.jet U i).natDegree ≤ b i + 48457:=by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
      have hi:=i.isLt
      change 179528 - i.val ≤ (131071 - i.val) + 48457
      omega
    change ((F i).coeff k).natDegree ≤ b i + 48457 * k
    rw [show F i = _ from rfl,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X]
    by_cases h0:k = 0
    · simpa [h0] using ht
    · by_cases h1:k = 1
      · simpa [h1] using hu
      · simp [h0,h1]
  unfold line
  rw [MvPolynomial.eval₂_eq,Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro a ha
  have hterm:=bounded80L_mul (bounded80L_C (Q.coeff a) le_rfl)
    (bounded80L_prod a.support (fun i => F i ^ a i) (fun i => b i * a i)
      (fun i _ => bounded80L_pow (hF i) (a i))) j
  exact hterm.trans (Nat.add_le_add_right (hQ a ha) _)

private theorem raw_locator_order_80L (w:I → K) (H res T:Polynomial Geom) (t k:ℕ) (Q:Row 3)
    (hT:T.natDegree ≤ 131071)
    (hhits: ∃ A:Finset I,179526 ≤ A.card ∧
      ∀ i ∈ A,(H * T + res).eval (embed (node i)) = embed (w i))
    (hc:RawContact 5000 w H res Q) (hQ:RawCut t Q)
    (hcut:t + 48457 * k < 5000 * 179526) :
    LowerOrder (MvPolynomial.map inclX Q) (trajectory T) (k + 1):=by
  classical
  obtain ⟨B,hB,hhits⟩:=hhits
  obtain ⟨A,hAB,hA⟩:=Finset.exists_subset_card_eq hB
  let x (i:I):=embed (node i)
  have ho:OrderAt Q T (k + 1):=by
    apply order_of_locator_lines Q T (locator x A) (locator_monic x A).ne_zero
    intro V hV j hj
    let L:=locator x A
    let U:=L * V
    have hU:U.natDegree ≤ 179528:=
      natDegree_mul_le.trans (by rw [locator_natDegree,hA]; omega)
    have hcontact (i:I) (hi:i ∈ A) (c:Geom) :
        (Polynomial.X - C (x i)) ^ 5000 ∣ (line Q T U).eval (C c):=by
      rw [eval_line]
      apply hc i
      have hL:L.eval (x i) = 0:=locator_eval_zero x A i hi
      have hU0:U.eval (x i) = 0:=by simp [U,hL]
      have ht: (T + c • U).eval (x i) = T.eval (x i):=by simp [eval_smul,hU0]
      change (H * (T + c • U) + res).eval (x i) = _
      rw [eval_add,eval_mul,ht,← eval_mul,← eval_add]
      exact hhits i (hAB hi)
    have hx:Function.Injective x:=
      (RingHom.injective embed).comp IRSProfile.domain.injective
    apply K1_11.eq_zero_of_many_contacts A x hx 5000
    · exact fun i hi => coeff_contact _ _ _ (hcontact i hi) j
    · rw [hA]
      exact (line_degree_80L Q T U t hQ hT hU j).trans_lt (by omega)
  intro a
  rw [translate_map]
  intro ha
  exact ho a (MvPolynomial.support_map_subset _ _ ha)

private theorem source_order_80L {cap:ℕ} {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,179526 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (L:ResidueChart P)
    {box t F} (hF:Source w P L box t F) {γ} (hγ:γ ∈ Γ)
    (hh:P.H.natDegree ≤ cap) {d:ℕ} (hd:t + d ≤ 5000 * 179526) :
    OrderAtHeight80 cap (K1_13_4.toGeneric F) (inclConst (P.z γ)) (trajectory (extend (s γ))) d:=by
  set z:=inclConst (P.z γ)
  set y:=trajectory (extend (s γ))
  apply orderAtHeight80_iff_coeff.mpr
  intro m hm
  let a:SeedVar →₀ ℕ:=Finsupp.single none (m none)
  let b:SeedVar →₀ ℕ:=m.some.optionElim 0
  have hab:a + b = m:=by
    ext i; cases i <;> simp [a,b]
  have hdis: ∀ i,i ∉ a.support ∨ i ∉ b.support:=by
    intro i; cases i <;> simp [a,b,Finsupp.mem_support_iff]
  have hlt:t + (3 * cap) * m none + 48457 * m.some.degree < 5000 * 179526:=by
    change (3 * cap) * m none + 48457 * m.some.degree < d at hm
    omega
  have hD:=seed_motion w P L hh box t F hF (m none)
  let res:=residueAt L.numerator L.denominator (P.z γ)
  obtain ⟨Q,hQ,hrestore⟩:=K1_13_4_3_2.proof w Γ s P L _ _ _ hD γ hγ
  obtain ⟨T,hT,hST⟩:=L.quotient γ hγ
  change extend (s γ) = P.H * T + res at hST
  obtain ⟨A,hA,hhits⟩:=hw γ hγ
  have hhit: ∃ B:Finset I,179526 ≤ B.card ∧
      ∀ i ∈ B,(P.H * T + res).eval (embed (node i)) = embed (w i):=by
    refine ⟨A,hA,fun i hi => ?_⟩
    rw [← hST,extend,Polynomial.eval_map,Polynomial.eval₂_at_apply,hhits i hi]
  have hcontact:=rawContact_of_restore 5000 w P.H res (P.z γ) (box.b + box.j) _ Q
    P.nodes hD.2.2.1 hrestore
  have ho_raw:=raw_locator_order_80L w P.H res T _ m.some.degree Q hT hhit hcontact hQ hlt
  have ho:LowerOrder (atSeed z (K1_13_4.toGeneric (clearedSeed P.H (m none) F))) y (m.some.degree + 1):=by
    rw [show y = trajectory (P.H * T + res) by rw [← hST]]
    exact trueOrder_of_raw P.H res T (P.z γ) (box.b + box.j) (m.some.degree + 1) _ Q
      P.monic.ne_zero hrestore ho_raw
  have hc:=coeff_eq_zero_of_lowerOrder ho m.some (Nat.lt_succ_self _)
  change (K1_13_4.translate y (atSeed z (K1_13_4.toGeneric (clearedSeed P.H (m none) F)))).coeff m.some = 0 at hc
  have hmap :
      K1_13_4.translate y (atSeed z (K1_13_4.toGeneric (clearedSeed P.H (m none) F))) =
        MvPolynomial.C (inclX (P.H ^ (3 * m none))) *
          K1_13_4.translate y (atSeed z (K1_13_4.toGeneric (mixedHasse a F))):=by
    simp [clearedSeed,K1_13_4.toGeneric,a,atSeed,K1_13_4.translate]
  rw [hmap,MvPolynomial.coeff_C_mul] at hc
  have hn:inclX (P.H ^ (3 * m none)) ≠ 0:=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericX)).mpr (pow_ne_zero _ P.monic.ne_zero)
  have hcoef:= (mul_eq_zero.mp hc).resolve_left hn
  rw [translate_atSeed,coeff_atSeed_zero,← partial_eq_mixedHasse,K1_13_4.toGeneric,map_partial,
    translate_partial] at hcoef
  change (hasse a (K1_13_4.translate (atPoint z y) (K1_13_4.toGeneric F))).coeff b = 0 at hcoef
  rw [coeff_partial_eq_of_disjoint _ _ _ hdis,hab] at hcoef
  exact hcoef

private theorem filtered_order_80L {cap cut d:ℕ} {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,179526 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (L:ResidueChart P) (hh:P.H.natDegree ≤ cap)
    (bound:cut + d ≤ 5000 * 179526) (G:PhysicalRow)
    (hG:G ∈ Koala6971.HeightContact.filteredRows w P L cap cut) {γ} (hγ:γ ∈ Γ) :
    OrderAtHeight80 cap (K1_13_4.toGeneric G) (inclConst (P.z γ)) (trajectory (extend (s γ))) d:=by
  let z:=inclConst (P.z γ)
  let y:=trajectory (extend (s γ))
  change G ∈ Submodule.span Geom _ at hG
  induction hG using Submodule.span_induction with
  | mem Q hQ =>
      obtain ⟨t,F,a,hF,ht,rfl⟩:=hQ
      apply mixedHasse_order80
      apply source_order_80L hw P L hF.1 hγ hh
      have hle:=weightAt80_le_71 cap a
      change t + Koala6971.HeightContact.weightAt cap a ≤ cut at ht
      omega
  | zero =>
    exact orderAtHeight80_iff_coeff.mpr (fun _ _ => by simp [K1_13_4.toGeneric])
  | add Q R _ _ hQ hR =>
    exact orderAtHeight80_iff_coeff.mpr (fun a ha => by
      simp only [K1_13_4.toGeneric,map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
      exact (congrArg₂ (· + ·)
        (orderAtHeight80_iff_coeff.mp hQ a ha) (orderAtHeight80_iff_coeff.mp hR a ha)).trans (add_zero 0))
  | smul c Q _ hQ =>
    apply orderAtHeight80_iff_coeff.mpr
    intro a ha
    have hsmul:c • Q = MvPolynomial.C (Polynomial.C c) * Q:=by
      rw [Algebra.smul_def]; rfl
    rw [hsmul]
    simp only [K1_13_4.toGeneric,map_mul,MvPolynomial.map_C,K1_13_4.translate,MvPolynomial.eval₂Hom_C,
      MvPolynomial.coeff_C_mul]
    exact mul_eq_zero.mpr (Or.inr (orderAtHeight80_iff_coeff.mp hQ a ha))

private theorem mixedWeight80_pos {cap:ℕ} (positive:0 < 3 * cap) {a:SeedVar →₀ ℕ} (ha:a ≠ 0) :
    0 < weightAt80 cap a:=by
  by_contra! h
  change (3 * cap) * a none + 48457 * a.some.degree ≤ 0 at h
  have hn:a none = 0:=by
    by_contra hn
    have:=Nat.mul_pos positive (Nat.pos_of_ne_zero hn)
    omega
  have hd:a.some.degree = 0:=by omega
  have hs:= (Finsupp.degree_eq_zero_iff _).mp hd
  apply ha
  ext i
  cases i with
  | none => simpa using hn
  | some i => simpa using DFunLike.congr_fun hs i

private theorem order80_cancel_coeff {cap:ℕ} (positive:0 < 3 * cap) (A B:GenericRow) (d:ℕ)
    (hA:A.coeff 0 ≠ 0) (hAB: ∀ a,weightAt80 cap a < d → (A * B).coeff a = 0) :
    ∀ a,weightAt80 cap a < d → B.coeff a = 0:=by
  classical
  suffices h: ∀ n a,weightAt80 cap a = n → n < d → B.coeff a = 0 from fun a ha => h _ a rfl ha
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha hd
    have hab:=hAB a (ha.symm ▸ hd)
    rw [MvPolynomial.coeff_mul,Finset.sum_eq_single_of_mem (0,a) (by simp)] at hab
    · exact (mul_eq_zero.mp hab).resolve_left hA
    · intro b hb hbne
      have hs:=Finset.HasAntidiagonal.mem_antidiagonal.mp hb
      have hb₁:b.1 ≠ 0:=by
        intro hz; apply hbne; exact Prod.ext hz (by simpa [hz] using hs)
      have hw:=weightAt80_add cap b.1 b.2
      rw [hs,ha] at hw
      have hpos:=mixedWeight80_pos positive hb₁
      rw [ih (weightAt80 cap b.2) (by omega) b.2 rfl (by omega),mul_zero]

private theorem translated_const80 (F:GenericRow) (z:GenericX) (y:Fin 3 → GenericX) :
    (K1_13_4.translate (atPoint z y) F).coeff 0 = MvPolynomial.eval (atPoint z y) F:=by
  let e:GenericRow →+* GenericX:=MvPolynomial.eval (fun _ => 0)
  have he:e.comp (K1_13_4.translate (atPoint z y)) = MvPolynomial.eval (atPoint z y):=by
    apply MvPolynomial.ringHom_ext
    · intro x; simp [e,K1_13_4.translate]
    · intro i; simp [e,K1_13_4.translate]
  rw [← MvPolynomial.constantCoeff_eq,← MvPolynomial.eval_zero']
  exact DFunLike.congr_fun he F

private theorem mixedOrder80_cancel {cap:ℕ} (positive:0 < 3 * cap) (A B:GenericRow)
    (z:GenericX) (y:Fin 3 → GenericX) (d:ℕ)
    (hA:MvPolynomial.eval (atPoint z y) A ≠ 0) (h:OrderAtHeight80 cap (A * B) z y d) :
    OrderAtHeight80 cap B z y d:=by
  intro a ha
  by_contra! hlt
  refine (MvPolynomial.mem_support_iff.mp ha) (order80_cancel_coeff positive
    (K1_13_4.translate (atPoint z y) A) (K1_13_4.translate (atPoint z y) B) d ?_ ?_ a hlt)
  · rwa [translated_const80]
  · intro b hb
    rw [← map_mul]
    by_contra hne
    exact (Nat.not_lt_of_ge (h b (MvPolynomial.mem_support_iff.mpr hne))) hb

private theorem eliminate_common_80 {cap first second:ℕ} (positive:0 < 3 * cap)
    (Γ:Finset K) (z:K → Geom) (S:K → Polynomial Geom) (hzinj:Function.Injective z)
    {F G:GenericRow} {allow:ℕ} (D:CommonPair F G allow)
    (g:Koala6987.Four) (ok:0 < allow → Koala6987.StrongHead allow g)
    (hOrders: ∀ γ ∈ Γ,
      OrderAtHeight80 cap F (inclConst (z γ)) (trajectory (S γ)) first ∧
      OrderAtHeight80 cap G (inclConst (z γ)) (trajectory (S γ)) second) :
    ∃ (Q:Lower),Q ≠ 0 ∧
      Q.totalDegree ≤ 452 ∧ lowerIndex Q ≤ 160 ∧
      ∀ γ ∈ Γ,γ ∉ seedBook Γ z D.pure → Koala6987.Read g (S γ) → MvPolynomial.eval (trajectory (S γ)) Q = 0 ∨
        (OrderAtHeight80 cap D.left (inclConst (z γ)) (trajectory (S γ)) first ∧
         OrderAtHeight80 cap D.right (inclConst (z γ)) (trajectory (S γ)) second):=by
  classical
  have fix_ne (f:GenericRow) (hf:f ∈ D.fixed):f ≠ 0:= (D.fixed_kind f hf).1.ne_zero
  choose! q qn qt qi qe using (fun f hf => fixed_lower f (fix_ne f hf) (D.fixed_kind f hf).2.2)
  obtain ⟨R,Rn,Rt,Ri,avoid⟩ := Koala6987.cover87 D g ok
  let P:Lower:= ∏ f ∈ D.fixed,q f
  have Pn:P ≠ 0:=Finset.prod_ne_zero_iff.mpr qn
  have Pt:P.totalDegree ≤ 60:=by
    change (∏ f ∈ D.fixed,q f).totalDegree ≤ 60
    rw [total_prod _ _ qn]
    calc _ = ∑ f ∈ D.fixed,jetTotal f:=Finset.sum_congr rfl qt
      _ ≤ _:=by simpa only [jetTotal,MvPolynomial.weightedTotalDegree_prod _ _ _ fix_ne] using D.fixed_total
  have Pi:lowerIndex P ≤ 17:=by
    change lowerIndex (∏ f ∈ D.fixed,q f) ≤ 17
    rw [index_prod _ _ qn]
    calc _ = ∑ f ∈ D.fixed,jetIndex f:=Finset.sum_congr rfl qi
      _ ≤ _:=by simpa only [jetIndex,MvPolynomial.weightedTotalDegree_prod _ _ _ fix_ne] using D.fixed_index
  refine ⟨P * R,mul_ne_zero Pn Rn,?_,?_,?_⟩
  · simp only [← MvPolynomial.weightedTotalDegree_one] at Pt Rt ⊢
    rw [MvPolynomial.weightedTotalDegree_mul _ _ _ Pn Rn]
    exact (Nat.add_le_add Pt Rt).trans (show 60 + 392 ≤ 452 by decide)
  · simp only [lowerIndex_eq_weighted] at Pi Ri ⊢
    rw [MvPolynomial.weightedTotalDegree_mul _ _ _ Pn Rn]
    exact (Nat.add_le_add Pi Ri).trans (show 17 + 143 ≤ 160 by decide)
  · intro γ hγ hnot hit
    let a:=inclConst (z γ)
    let y:=trajectory (S γ)
    change MvPolynomial.eval y (P * R) = 0 ∨ _
    by_cases hn:MvPolynomial.eval y (P * R) = 0
    · exact Or.inl hn
    rw [map_mul] at hn
    have hfixed (f:GenericRow) (hf:f ∈ D.fixed):MvPolynomial.eval (atPoint a y) f ≠ 0:=by
      rw [qe f hf]; exact eval_prod_factor_ne_zero (left_ne_zero_of_mul hn) hf
    have hmoving (f:GenericRow) (hf:f ∈ D.moving):MvPolynomial.eval (atPoint a y) f ≠ 0:=by
      exact avoid (z γ) (S γ) hit (right_ne_zero_of_mul hn) f hf
    have hp:D.pure.eval a ≠ 0:=fun he => hnot (mem_seedBook.mpr ⟨hγ,he⟩)
    let A:=pureSeed D.pure * (∏ f ∈ D.fixed,f ^ D.exponent f) * (∏ f ∈ D.moving,f ^ D.exponent f)
    have hA:MvPolynomial.eval (atPoint a y) A ≠ 0:=by
      simp only [A,map_mul,map_prod,map_pow,pure_eval]
      exact mul_ne_zero (mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr
        fun f hf => pow_ne_zero _ (hfixed f hf))) (Finset.prod_ne_zero_iff.mpr
        fun f hf => pow_ne_zero _ (hmoving f hf))
    refine Or.inr ⟨mixedOrder80_cancel positive A D.left a y _ hA ?_,
      mixedOrder80_cancel positive A D.right a y _ hA ?_⟩
    · simpa only [A,← D.left_eq] using (hOrders γ hγ).1
    · simpa only [A,← D.right_eq] using (hOrders γ hγ).2

private def ray80 (v:Fin 3 → GenericX):Lower →+* Polynomial GenericX:=
  MvPolynomial.eval₂Hom C (fun i => C (v i) * Polynomial.X)

private theorem ray80_monomial (v:Fin 3 → GenericX) (a:Fin 3 →₀ ℕ) (c:GenericX) :
    ray80 v (MvPolynomial.monomial a c) =
      monomial a.degree (MvPolynomial.eval v (MvPolynomial.monomial a c)):=by
  rw [← C_mul_X_pow_eq_monomial]
  simp only [ray80,MvPolynomial.eval₂Hom_monomial,MvPolynomial.eval_monomial,mul_pow,Finsupp.prod]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finsupp.degree_apply,← mul_assoc]
  simp only [map_mul,map_prod,map_pow]

private theorem ray80_coeff (v:Fin 3 → GenericX) (Q:Lower) (j:ℕ) :
    (ray80 v Q).coeff j = MvPolynomial.eval v (MvPolynomial.homogeneousComponent j Q):=by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [ray80_monomial,coeff_monomial,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial c rfl)]
    by_cases h:a.degree = j
    · simp [h]
    · simp [Ne.symm h]
  | add Q R hQ hR =>
    rw [map_add,coeff_add,hQ,hR,map_add,map_add]

private theorem line_translation80 (F:GenericRow) (z:GenericX) (y v:Fin 3 → GenericX) :
    ((asSeedPoly F).map ((ray80 v).comp (K1_13_4.translate y))).comp (Polynomial.X + C (C z)) =
      (asSeedPoly (K1_13_4.translate (atPoint z y) F)).map (ray80 v):=by
  let e:= (MvPolynomial.optionEquivLeft GenericX (Fin 3)).toRingHom
  let left:= (compRingHom (Polynomial.X + C (C z))).comp
    ((mapRingHom ((ray80 v).comp (K1_13_4.translate y))).comp e)
  let right:= (mapRingHom (ray80 v)).comp (e.comp (K1_13_4.translate (atPoint z y)))
  have he:left = right:=by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [left,right,e,K1_13_4.translate,ray80]
    · intro i; cases i <;> simp [left,right,e,K1_13_4.translate,ray80,atPoint]
  exact DFunLike.congr_fun he F

private theorem line_order80 (cap:ℕ) (F:GenericRow) (z:GenericX) (y v:Fin 3 → GenericX)
    (d:ℕ) (hF:OrderAtHeight80 cap F z y d) :
    ∀ i j,(3 * cap) * i + 48457 * j < d →
      ((((asSeedPoly F).map ((ray80 v).comp (K1_13_4.translate y))).taylor (C z)).coeff i).coeff j = 0:=by
  intro i j h
  change ((((asSeedPoly F).map ((ray80 v).comp (K1_13_4.translate y))).comp
    (Polynomial.X + C (C z))).coeff i).coeff j = 0
  rw [line_translation80,coeff_map,ray80_coeff]
  suffices hc:MvPolynomial.homogeneousComponent j
      ((asSeedPoly (K1_13_4.translate (atPoint z y) F)).coeff i) = 0 by
    rw [hc,map_zero]
  apply MvPolynomial.homogeneousComponent_eq_zero'
  intro a ha hj
  have hmem:a.optionElim i ∈ (K1_13_4.translate (atPoint z y) F).support:=by
    rw [← MvPolynomial.mem_support_coeff_optionEquivLeft]; exact ha
  have hb:=hF _ hmem
  have hweight:weightAt80 cap (a.optionElim i) = (3 * cap) * i + 48457 * j:=by
    change (3 * cap) * a.optionElim i none + 48457 * (a.optionElim i).some.degree = _
    rw [Finsupp.optionElim_apply_none,Finsupp.some_optionElim,hj]
  rw [hweight] at hb
  exact (Nat.not_lt_of_ge hb) h

private theorem order_of_rays80 (Q:Lower) (y:Fin 3 → GenericX) (d:ℕ)
    (h: ∀ v,Polynomial.X ^ d ∣ ray80 v (K1_13_4.translate y Q)) :
    LowerOrder Q y d:=by
  let _:Infinite GenericX:=Infinite.of_injective inclConst inclConst.injective
  intro a ha
  change d ≤ a.degree
  by_contra! ha'
  have hm:MvPolynomial.homogeneousComponent a.degree (K1_13_4.translate y Q) = 0:=by
    apply MvPolynomial.funext
    intro v
    rw [map_zero,← ray80_coeff]
    exact (X_pow_dvd_iff (n:=d) (f:=ray80 v (K1_13_4.translate y Q))).mp (h v) a.degree ha'
  have hc:=congrArg (fun P:Lower => P.coeff a) hm
  simp [MvPolynomial.coeff_homogeneousComponent] at hc
  exact (MvPolynomial.mem_support_iff.mp ha) hc

private theorem order80_pad {cap d:ℕ} {F:GenericRow} {z:GenericX} {y:Fin 3 → GenericX}
    (a:Polynomial Geom) (h:OrderAtHeight80 cap F z y d) :
    OrderAtHeight80 cap (pad F a) z y d:=by
  classical
  intro m hm
  rw [pad,map_mul] at hm
  obtain ⟨u,hu,v,_,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  exact (h u hu).trans (by rw [weightAt80_add]; exact Nat.le_add_right _ _)

def RayOrder (h a b r:ℕ):Prop:=
  ∀ F G:Polynomial (Polynomial GenericX),
    (∀ i t:ℕ,(3*h)*i + 48457*t < a → (F.coeff i).coeff t = 0) →
    (∀ i t:ℕ,(3*h)*i + 48457*t < b → (G.coeff i).coeff t = 0) →
    (Polynomial.X:Polynomial GenericX)^r ∣ resultant F G 10297 14433

def Uniform87 (Γ:Finset K) (s:K → Polynomial K) (r:ℕ) (allow:ℕ):Prop :=
  ∃ E ⊆ Γ, E.card ≤ 59600 ∧
  ∀ g:Koala6987.Four, (0 < allow → Koala6987.StrongHead allow g) →
    ∃ (Q:Lower) (F G:GenericRow) (J:PaddedPair27 F G),
      Q ≠ 0 ∧ Q.totalDegree ≤ 452 ∧ MvPolynomial.weightedTotalDegree Fin.val Q ≤ 160 ∧ IsRelPrime F G ∧
      ∀ a ∈ Γ,a ∉ E → Koala6987.Read g (extend (s a)) →
       MvPolynomial.eval (trajectory (extend (s a))) Q = 0 ∨
         LowerOrder (seedResultant27 (pad F J.a) (pad G J.b)) (trajectory (extend (s a))) r

theorem common_contact {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,179526 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (L:ResidueChart P) (cfg:Koala6971.HeightFactors.Profile)
    (hh:P.H.natDegree ≤ cfg.height) {cut a b r:ℕ}
    (left:HasRank27 w P L firstBox cut 1)
    (right:Koala6971.HeightFactors.CompactRank w P L cfg.cut cfg.rank)
    (ca:cut + a ≤ 5000 * 179526) (cb:cfg.cut + b ≤ 5000 * 179526)
    (det:RayOrder cfg.height a b r):Uniform87 Γ s r cfg.allow:=by
  obtain ⟨f,ind,memb⟩:=left
  let i:Fin 1:=0
  have src:=memb i
  obtain ⟨G,hG,⟨D⟩⟩:=Koala6971.HeightFactors.select cfg w Γ s P L
    (f i) (ind.ne_zero i) ⟨src.1.1,src.2⟩ right
  have hOrders: ∀ γ ∈ Γ,
      OrderAtHeight80 cfg.height (K1_13_4.toGeneric (f i)) (inclConst (P.z γ)) (trajectory (extend (s γ))) a ∧
      OrderAtHeight80 cfg.height (K1_13_4.toGeneric G) (inclConst (P.z γ)) (trajectory (extend (s γ))) b:=
    fun γ hγ =>
      ⟨source_order_80L hw P L src.1 hγ hh ca,
       filtered_order_80L hw P L hh cb G hG hγ⟩
  refine ⟨seedBook Γ P.z D.pure,fun _ h => (mem_seedBook.mp h).1,
    (count_seed_roots Γ P.z P.injective D.pure D.pure_ne).trans D.pure_degree,?_⟩
  intro g ok
  obtain ⟨Q,hQ,htQ,hiQ,hcover⟩:=
    eliminate_common_80 cfg.positive Γ P.z (fun γ => extend (s γ)) P.injective D g ok hOrders
  obtain ⟨J⟩:=padded27 D.left_ne D.right_ne D.proper D.left_caps D.right_caps
  let R:=seedResultant27 (pad D.left J.a) (pad D.right J.b)
  refine ⟨Q,D.left,D.right,J,hQ,htQ,?_,D.proper,?_⟩
  · rwa [← lowerIndex_eq_weighted]
  intro γ hγ hb hit
  rcases hcover γ hγ hb hit with he | ho
  · exact Or.inl he
  · refine Or.inr ?_
    change LowerOrder R (trajectory (extend (s γ))) r
    apply order_of_rays80
    intro v
    have hline :
        resultant ((asSeedPoly (pad D.left J.a)).map ((ray80 v).comp (K1_13_4.translate (trajectory (extend (s γ))))))
          ((asSeedPoly (pad D.right J.b)).map ((ray80 v).comp (K1_13_4.translate (trajectory (extend (s γ))))))
          10297 14433 =
        ray80 v (K1_13_4.translate (trajectory (extend (s γ))) R):=by
      unfold R seedResultant27
      rw [resultant_map_map,RingHom.comp_apply]
    rw [← hline,← resultant_taylor_formal _ _ (C (inclConst (P.z γ)))
      (natDegree_map_le.trans J.degree_left.le) (natDegree_map_le.trans J.degree_right.le)]
    exact det _ _
      (line_order80 cfg.height (pad D.left J.a) (inclConst (P.z γ)) (trajectory (extend (s γ))) v _
        (order80_pad J.a ho.1))
      (line_order80 cfg.height (pad D.right J.b) (inclConst (P.z γ)) (trajectory (extend (s γ))) v _
        (order80_pad J.b ho.2))

theorem contact2415 (known : BoundsReady) {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,179526 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (hh:P.H.natDegree ≤ 2421):Koala6979.Finish14.Contact Γ s 8949:=by
  obtain ⟨L⟩:=K1_13_4_1.proof Γ s P
  have h := common_contact hw P L cfg2415 hh (a:=3270948) (b:=976871) (r:=8949)
    (firstLayer2415 known w P L hh) (secondLayer2415 known w P L hh) (by decide) (by decide)
    (resultant_order_2415 (R:=GenericX))

  obtain ⟨E,sub,sz,hh⟩ := h
  obtain ⟨Q,F,G,J,hq,ht,hi,hf,hall⟩ := hh 0 (by intro hn; exact False.elim ((by decide : ¬ 0 < (0:ℕ)) hn))
  refine ⟨E,Q,F,G,J,sub,sz,hq,ht,hi,hf,?_⟩
  intro γ hγ hem
  exact hall γ hγ hem (by unfold Koala6987.Read;rw [map_zero])

theorem contact88_1 (known : BoundsReady) {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,179526 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (hh:P.H.natDegree ≤ 2421):Koala6979.Finish14.Strong87 Γ s 13 11648:=by
  obtain ⟨L⟩:=K1_13_4_1.proof Γ s P
  have h := common_contact hw P L Main88_1.cfg2415 hh (a:=3270948) (b:=1257837) (r:=11648)
    (firstLayer2415 known w P L hh) (Main88_1.secondLayer2415 known w P L hh) (by decide) (by decide)
    (Main88_1.resultant_order_2415 (R:=GenericX))

  obtain ⟨E,sub,sz,hh⟩ := h
  refine ⟨E,sub,sz,?_⟩
  intro g gi gl gb tiny gj gt
  obtain ⟨Q,F,G,J,hq,ht,hi,_,hall⟩ := hh g (fun _ => ⟨gi,gl,gb,tiny,by omega,gj,gt⟩)
  refine ⟨Q,seedResultant27 (pad F J.a) (pad G J.b),hq,J.nonzero,ht,hi,J.total,?_,hall⟩
  exact (lowerIndex_eq_weighted _).symm.le.trans J.index

theorem contact88_2 (known : BoundsReady) {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,179526 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (hh:P.H.natDegree ≤ 2421):Koala6979.Finish14.Strong87 Γ s 17 12363:=by
  obtain ⟨L⟩:=K1_13_4_1.proof Γ s P
  have h := common_contact hw P L Main88_2.cfg2415 hh (a:=3270948) (b:=1332507) (r:=12363)
    (firstLayer2415 known w P L hh) (Main88_2.secondLayer2415 known w P L hh) (by decide) (by decide)
    (Main88_2.resultant_order_2415 (R:=GenericX))

  obtain ⟨E,sub,sz,hh⟩ := h
  refine ⟨E,sub,sz,?_⟩
  intro g gi gl gb tiny gj gt
  obtain ⟨Q,F,G,J,hq,ht,hi,_,hall⟩ := hh g (fun _ => ⟨gi,gl,gb,tiny,by omega,gj,gt⟩)
  refine ⟨Q,seedResultant27 (pad F J.a) (pad G J.b),hq,J.nonzero,ht,hi,J.total,?_,hall⟩
  exact (lowerIndex_eq_weighted _).symm.le.trans J.index

theorem contact88_3 (known : BoundsReady) {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,179526 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (hh:P.H.natDegree ≤ 2421):Koala6979.Finish14.Strong87 Γ s 21 12600:=by
  obtain ⟨L⟩:=K1_13_4_1.proof Γ s P
  have h := common_contact hw P L Main88_3.cfg2415 hh (a:=3270948) (b:=1356695) (r:=12600)
    (firstLayer2415 known w P L hh) (Main88_3.secondLayer2415 known w P L hh) (by decide) (by decide)
    (Main88_3.resultant_order_2415 (R:=GenericX))

  obtain ⟨E,sub,sz,hh⟩ := h
  refine ⟨E,sub,sz,?_⟩
  intro g gi gl gb tiny gj gt
  obtain ⟨Q,F,G,J,hq,ht,hi,_,hall⟩ := hh g (fun _ => ⟨gi,gl,gb,tiny,by omega,gj,gt⟩)
  refine ⟨Q,seedResultant27 (pad F J.a) (pad G J.b),hq,J.nonzero,ht,hi,J.total,?_,hall⟩
  exact (lowerIndex_eq_weighted _).symm.le.trans J.index

theorem contact88_4 (known : BoundsReady) {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,179526 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (hh:P.H.natDegree ≤ 2421):Koala6979.Finish14.Strong87 Γ s 9 11017:=by
  obtain ⟨L⟩:=K1_13_4_1.proof Γ s P
  have h := common_contact hw P L Main88_4.cfg2415 hh (a:=3270948) (b:=1191744) (r:=11017)
    (firstLayer2415 known w P L hh) (Main88_4.secondLayer2415 known w P L hh) (by decide) (by decide)
    (Main88_4.resultant_order_2415 (R:=GenericX))

  obtain ⟨E,sub,sz,hh⟩ := h
  refine ⟨E,sub,sz,?_⟩
  intro g gi gl gb tiny gj gt
  obtain ⟨Q,F,G,J,hq,ht,hi,_,hall⟩ := hh g (fun _ => ⟨gi,gl,gb,tiny,by omega,gj,gt⟩)
  refine ⟨Q,seedResultant27 (pad F J.a) (pad G J.b),hq,J.nonzero,ht,hi,J.total,?_,hall⟩
  exact (lowerIndex_eq_weighted _).symm.le.trans J.index

end
end ContactElimRay80

noncomputable section
open Polynomial Finset
open P1 (K I node)
open K1_13 (Geom embed extend PoleData)
open ProximityPrize.Benchmark
open scoped Polynomial BigOperators Classical

section Family
variable {u:P1.Words} {del:Finset I} {Γ:Finset K}
variable (M:P1.ModelAt 34163 u del) (F:P1.FamilyAt 179526 M Γ)

/-- The bound is valid even if a marked scalar is zero. -/
theorem scalar_degree (γ:K) (hγ:γ ∈ Γ) :
    (F.scalar γ).natDegree ≤ 131071 + M.overhead.toNat:=by
  rcases (F.mark γ hγ).scalar_degree with hz | hd
  · simp [hz]
  · change ((F.scalar γ).natDegree:ℤ) ≤ 131071 + M.overhead at hd
    omega

/-- The same pole works for every mark. Only divisibility of the pole is
used, so repeated roots of the original denominator are allowed. -/
theorem pole_of_family (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 2421) :
    ∃ P:PoleData Γ F.scalar,P.H.natDegree = M.overhead.toNat ∧
      P.H ∣ extend M.E ∧ P.z = (fun γ => embed (M.label γ)) ∧
      P.c = extend M.factor ∧ P.q = extend M.Q ∧
      P.a₀ = extend M.A₀ ∧ P.a₁ = extend M.A₁:=by
  have room:M.overhead.toNat ≤ (extend M.E).natDegree:=by
    rw [extend,natDegree_map]
    unfold P1.ModelAt.overhead
    omega
  obtain ⟨H,mon,deg,div⟩:=K1_13.trim_divisor _ (M.E_monic.map embed) _ room
  have unit {B:Polynomial K} (h:IsCoprime B M.E):IsCoprime (extend B) H:=
    (h.map (Polynomial.mapRingHom embed)).of_isCoprime_of_dvd_right div
  have amp (γ:K) :
      extend (M.amplitude γ) = extend M.A₀ + C (embed (M.label γ)) * extend M.A₁:=by
    simp only [P1.ModelAt.amplitude,extend,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_C]
  have regular (i:I):H.eval (embed (node i)) ≠ 0:=by
    intro hz
    have hn: (extend M.E).eval (embed (node i)) ≠ 0:=by
      rw [extend,Polynomial.eval_map_apply]
      exact (map_ne_zero embed).mpr (M.E_nodes i)
    obtain ⟨U,hu⟩:=div
    apply hn
    change (M.E.map embed).eval (embed (node i)) = 0
    rw [hu,eval_mul,hz,zero_mul]
  have inj:Function.Injective (fun γ => embed (M.label γ)):=by
    intro a b hab
    exact sub_left_inj.mp (embed.injective hab)
  refine ⟨⟨H,mon,⟨by omega,by omega⟩,regular,?_,fun γ => embed (M.label γ),inj,
    extend M.factor,extend M.Q,extend M.A₀,extend M.A₁,
    unit M.coprime_factor.symm,unit M.offset_reduced,unit M.first_amplitude_unit,
    ?_,?_⟩,deg,div,rfl,rfl,rfl,rfl,rfl⟩
  · intro γ hγ
    rw [deg]
    exact scalar_degree M F γ hγ
  · intro γ hγ
    rw [← amp]
    exact unit (F.mark γ hγ).pole_unit
  · intro γ hγ
    rw [← amp]
    have hd:M.E ∣ M.factor * M.amplitude γ * F.scalar γ + C (M.label γ) * M.Q:=by
      refine ⟨M.decoder (F.mark γ hγ).bad,?_⟩
      rw [← (F.mark γ hγ).identity,sub_add_cancel]
    simpa only [extend,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
      using div.trans (Polynomial.map_dvd embed hd)

theorem family_contact2415 (known : BoundsReady) (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 2421) :
    Koala6979.Finish14.Contact Γ F.scalar 8949:=by
  obtain ⟨P,hdeg,_⟩:=pole_of_family M F lo hi
  exact contact2415 known (w:=M.word) (fun γ h =>
    ⟨(F.mark γ h).bad.support,(F.mark γ h).bad.agreement,(F.mark γ h).scalar_hits⟩) P (by omega)

theorem family_contact88_1 (known : BoundsReady) (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 2421) :
    Koala6979.Finish14.Strong87 Γ F.scalar 13 11648:=by
  obtain ⟨P,hdeg,_⟩:=pole_of_family M F lo hi
  exact contact88_1 known (w:=M.word) (fun γ h =>
    ⟨(F.mark γ h).bad.support,(F.mark γ h).bad.agreement,(F.mark γ h).scalar_hits⟩) P (by omega)

theorem family_contact88_2 (known : BoundsReady) (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 2421) :
    Koala6979.Finish14.Strong87 Γ F.scalar 17 12363:=by
  obtain ⟨P,hdeg,_⟩:=pole_of_family M F lo hi
  exact contact88_2 known (w:=M.word) (fun γ h =>
    ⟨(F.mark γ h).bad.support,(F.mark γ h).bad.agreement,(F.mark γ h).scalar_hits⟩) P (by omega)

theorem family_contact88_3 (known : BoundsReady) (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 2421) :
    Koala6979.Finish14.Strong87 Γ F.scalar 21 12600:=by
  obtain ⟨P,hdeg,_⟩:=pole_of_family M F lo hi
  exact contact88_3 known (w:=M.word) (fun γ h =>
    ⟨(F.mark γ h).bad.support,(F.mark γ h).bad.agreement,(F.mark γ h).scalar_hits⟩) P (by omega)

theorem family_contact88_4 (known : BoundsReady) (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 2421) :
    Koala6979.Finish14.Strong87 Γ F.scalar 9 11017:=by
  obtain ⟨P,hdeg,_⟩:=pole_of_family M F lo hi
  exact contact88_4 known (w:=M.word) (fun γ h =>
    ⟨(F.mark γ h).bad.support,(F.mark γ h).bad.agreement,(F.mark γ h).scalar_hits⟩) P (by omega)

end Family
end
end Koala6980.Height2415
#print axioms Koala6980.Height2415.family_contact2415
#print axioms Koala6980.Height2415.family_contact88_1
#print axioms Koala6980.Height2415.family_contact88_2
#print axioms Koala6980.Height2415.family_contact88_3
#print axioms Koala6980.Height2415.family_contact88_4
end Pack
