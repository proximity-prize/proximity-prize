import ProximityPrize.SubmissionLower.Finish14Joint

/-! For agreement 178837 reuse the physical cuts at heights up to 400.
The determinant gives order at least 11503 across all three height ranges. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

namespace Koala7000.Height1640

namespace Early1
section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 360 47768 1030000 i
private def rightHeight (i:ℕ):=slopeValue 360 47768 203000 i
private def rowHeight (i:ℕ):=slopeValue 360 47768 1233000 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:1030000 ≤ 360*i + 47768*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:203000 ≤ 360*j + 47768*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 11800,leftHeight i.val) = 32305:=
  sum_trim _ _ 2862 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 19100,rightHeight i.val) = 1495:=
  sum_trim _ _ 564 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (11800 + 19100),rowHeight i.val) = 45938:=
  sum_trim _ _ 3425 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_1640 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,360 * i + 47768 * l < 1030000 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,360 * i + 47768 * l < 203000 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 9004 ∣ Polynomial.resultant F G 11800 19100:=by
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
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=11800) (n:=19100))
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

section Banks1640
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
open Koala6971.TrimBank

private theorem firstLayer1640 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 120) :
    Low6969Fat.HasRank27 w P L (Bank.first).box 893155000 1:=by
  let h:=P.H.natDegree
  let loss:=895338645 + 310 * h - 893155000
  have room:loss ≤ P0_9_4_1.rawBase .first + 2300 * h:=by
    change 895338645 + 310 * h - 893155000 ≤ 5497627 + 2300 * h
    omega
  let W:Window .first h:= ⟨loss,11800,by decide,room⟩
  have rwBase:P0_9_4_1.rawBase .first + 2300 * h - W.loss = 3313982 + 1990 * h:=by
    change 5497627 + 2300 * h - (895338645 + 310 * h - 893155000) = _
    omega
  apply layer_physical .first w P L W 310 893155000 1 0 (by decide) (by decide) (by dsimp [W]; decide)
  · change 895338645 + 9089 * h - (895338645 + 310 * h - 893155000) ≤ 893155000 + 8779 * h
    omega
  · change 1 + 262144 * ((11800 + 1) * 10697571688375) + h * Koala6971.LayerCard.cost (Bank.first).box 310 11800 0 ≤
      (11800 + 1) * moment 6789 (P0_9_4_1.rawBase .first + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase,layerFee6789,affine6789]
    change h ≤ 120 at hh
    omega

private theorem secondLayer1640 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 120) :
    Low6969Fat.HasRank27 w P L (Bank.second).box 893982000 65000000000000000000:=by
  let h:=P.H.natDegree
  let loss:=898315006 + 140 * h - 893982000
  have room:loss ≤ P0_9_4_1.rawBase .second + 2300 * h:=by
    change 898315006 + 140 * h - 893982000 ≤ 4410787 + 2300 * h
    omega
  let W:Window .second h:= ⟨loss,19100,by decide,room⟩
  have rwBase:P0_9_4_1.rawBase .second + 2300 * h - W.loss = 77781 + 2160 * h:=by
    change 4410787 + 2300 * h - (898315006 + 140 * h - 893982000) = _
    omega
  apply layer_physical .second w P L W 140 893982000 65000000000000000000 0
    (by decide) (by decide) (by dsimp [W]; decide)
  · change 898315006 + 9120 * h - (898315006 + 140 * h - 893982000) ≤ 893982000 + 8980 * h
    omega
  · change 65000000000000000000 + 262144 * ((19100 + 1) * 10697783317215) +
        h * Koala6971.LayerCard.cost (Bank.second).box 140 19100 0 ≤
      (19100 + 1) * moment 6820 (P0_9_4_1.rawBase .second + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase,layerFee6820,affine6820]
    change h ≤ 120 at hh
    omega

private def cfg1640:Koala6971.HeightFactors.Profile:=
  ⟨120,893982000,65000000000000000000,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

end
end Banks1640

end Early1

namespace Early
section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 645 47768 1030000 i
private def rightHeight (i:ℕ):=slopeValue 645 47768 365000 i
private def rowHeight (i:ℕ):=slopeValue 645 47768 1395000 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:1030000 ≤ 645*i + 47768*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:365000 ≤ 645*j + 47768*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 11800,leftHeight i.val) = 18034:=
  sum_trim _ _ 1597 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 19100,rightHeight i.val) = 2456:=
  sum_trim _ _ 566 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (11800 + 19100),rowHeight i.val) = 32684:=
  sum_trim _ _ 2163 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_1640 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,645 * i + 47768 * l < 1030000 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,645 * i + 47768 * l < 365000 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 9004 ∣ Polynomial.resultant F G 11800 19100:=by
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
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=11800) (n:=19100))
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

section Banks1640
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
open Koala6971.TrimBank

private theorem firstLayer1640 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 215) :
    Low6969Fat.HasRank27 w P L (Bank.first).box 893155000 1:=by
  let h:=P.H.natDegree
  let loss:=895338645 + 310 * h - 893155000
  have room:loss ≤ P0_9_4_1.rawBase .first + 2300 * h:=by
    change 895338645 + 310 * h - 893155000 ≤ 5497627 + 2300 * h
    omega
  let W:Window .first h:= ⟨loss,11800,by decide,room⟩
  have rwBase:P0_9_4_1.rawBase .first + 2300 * h - W.loss = 3313982 + 1990 * h:=by
    change 5497627 + 2300 * h - (895338645 + 310 * h - 893155000) = _
    omega
  apply layer_physical .first w P L W 310 893155000 1 0 (by decide) (by decide) (by dsimp [W]; decide)
  · change 895338645 + 9089 * h - (895338645 + 310 * h - 893155000) ≤ 893155000 + 8779 * h
    omega
  · change 1 + 262144 * ((11800 + 1) * 10697571688375) + h * Koala6971.LayerCard.cost (Bank.first).box 310 11800 0 ≤
      (11800 + 1) * moment 6789 (P0_9_4_1.rawBase .first + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase,layerFee6789,affine6789]
    change h ≤ 215 at hh
    omega

private theorem secondLayer1640 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 215) (lo:120 < P.H.natDegree) :
    Low6969Fat.HasRank27 w P L (Bank.second).box 893820000 65000000000000000000:=by
  let h:=P.H.natDegree
  change 120 < h at lo
  let loss:=898315006 + 140 * h - 893820000
  have room:loss ≤ P0_9_4_1.rawBase .second + 2300 * h:=by
    change 898315006 + 140 * h - 893820000 ≤ 4410787 + 2300 * h
    omega
  let W:Window .second h:= ⟨loss,19100,by decide,room⟩
  have rwBase:P0_9_4_1.rawBase .second + 2300 * h - W.loss = 2160 * h - 84219:=by
    change 4410787 + 2300 * h - (898315006 + 140 * h - 893820000) = _
    omega
  apply layer_physical .second w P L W 140 893820000 65000000000000000000 0
    (by decide) (by decide) (by dsimp [W]; decide)
  · change 898315006 + 9120 * h - (898315006 + 140 * h - 893820000) ≤ 893820000 + 8980 * h
    omega
  · change 65000000000000000000 + 262144 * ((19100 + 1) * 10697783317215) +
        h * Koala6971.LayerCard.cost (Bank.second).box 140 19100 0 ≤
      (19100 + 1) * moment 6820 (P0_9_4_1.rawBase .second + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase,layerFee6820,affine6820]
    change h ≤ 215 at hh
    omega

private def cfg1640:Koala6971.HeightFactors.Profile:=
  ⟨215,893820000,65000000000000000000,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

end
end Banks1640

end Early

section Determinants
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)

private def leftHeight (i:ℕ):=slopeValue 1200 47768 927179 i
private def rightHeight (i:ℕ):=slopeValue 1200 47768 557216 i
private def rowHeight (i:ℕ):=slopeValue 1200 47768 1484395 i

private theorem rowHeight_le (i j:ℕ):rowHeight (i + j) ≤ leftHeight i + rightHeight j:=by
  have hl:927179 ≤ 1200*i + 47768*leftHeight i:=by unfold leftHeight slopeValue; omega
  have hr:557216 ≤ 1200*j + 47768*rightHeight j:=by unfold rightHeight slopeValue; omega
  unfold rowHeight slopeValue
  omega

private theorem leftHeight_sum: (∑ i:Fin 11800,leftHeight i.val) = 7900:=
  sum_trim _ _ 773 _ (by decide) (by intro i hi; unfold leftHeight slopeValue; omega) (by decide)

private theorem rightHeight_sum: (∑ i:Fin 19100,rightHeight i.val) = 2951:=
  sum_trim _ _ 465 _ (by decide) (by intro i hi; unfold rightHeight slopeValue; omega) (by decide)

private theorem rowHeight_sum: (∑ i:Fin (11800 + 19100),rowHeight i.val) = 19855:=
  sum_trim _ _ 1237 _ (by decide) (by intro i hi; unfold rowHeight slopeValue; omega) (by decide)

private def colHeight {m n:ℕ} (j:Fin (m + n)):ℕ:=
  j.addCases (fun i:Fin m => leftHeight i) (fun i:Fin n => rightHeight i)

theorem resultant_order_1640 {R:Type*} [CommRing R]
    (F G:Polynomial (Polynomial R))
    (hF: ∀ i l:ℕ,1200 * i + 47768 * l < 927179 → (F.coeff i).coeff l = 0)
    (hG: ∀ i l:ℕ,1200 * i + 47768 * l < 557216 → (G.coeff i).coeff l = 0) :
    (Polynomial.X:Polynomial R) ^ 9004 ∣ Polynomial.resultant F G 11800 19100:=by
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
  apply determinant _ (fun i => rowHeight i.val) (colHeight (m:=11800) (n:=19100))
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

section Banks1640
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
open Koala6971.TrimBank

private theorem firstLayer1640 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 400) :
    Low6969Fat.HasRank27 w P L (Bank.first).box 893257821 1:=by
  let h:=P.H.natDegree
  let loss:=895338645 + 310 * h - 893257821
  have room:loss ≤ P0_9_4_1.rawBase .first + 2300 * h:=by
    change 895338645 + 310 * h - 893257821 ≤ 5497627 + 2300 * h
    omega
  let W:Window .first h:= ⟨loss,11800,by decide,room⟩
  have rwBase:P0_9_4_1.rawBase .first + 2300 * h - W.loss = 3416803 + 1990 * h:=by
    change 5497627 + 2300 * h - (895338645 + 310 * h - 893257821) = _
    omega
  apply layer_physical .first w P L W 310 893257821 1 0 (by decide) (by decide) (by dsimp [W]; decide)
  · change 895338645 + 9089 * h - (895338645 + 310 * h - 893257821) ≤ 893257821 + 8779 * h
    omega
  · change 1 + 262144 * ((11800 + 1) * 10697571688375) + h * Koala6971.LayerCard.cost (Bank.first).box 310 11800 0 ≤
      (11800 + 1) * moment 6789 (P0_9_4_1.rawBase .first + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase,layerFee6789,affine6789]
    change h ≤ 400 at hh
    omega

private theorem secondLayer1640 {Γ s} (w:I → K) (P:PoleData Γ s) (L:ResidueChart P)
    (hh:P.H.natDegree ≤ 400) (lo:215 < P.H.natDegree) :
    Low6969Fat.HasRank27 w P L (Bank.second).box 893627784 65000000000000000000:=by
  let h:=P.H.natDegree
  change 215 < h at lo
  let loss:=898315006 + 140 * h - 893627784
  have room:loss ≤ P0_9_4_1.rawBase .second + 2300 * h:=by
    change 898315006 + 140 * h - 893627784 ≤ 4410787 + 2300 * h
    omega
  let W:Window .second h:= ⟨loss,19100,by decide,room⟩
  have rwBase:P0_9_4_1.rawBase .second + 2300 * h - W.loss = 2160 * h - 276435:=by
    change 4410787 + 2300 * h - (898315006 + 140 * h - 893627784) = _
    omega
  apply layer_physical .second w P L W 140 893627784 65000000000000000000 0
    (by decide) (by decide) (by dsimp [W]; decide)
  · change 898315006 + 9120 * h - (898315006 + 140 * h - 893627784) ≤ 893627784 + 8980 * h
    omega
  · change 65000000000000000000 + 262144 * ((19100 + 1) * 10697783317215) +
        h * Koala6971.LayerCard.cost (Bank.second).box 140 19100 0 ≤
      (19100 + 1) * moment 6820 (P0_9_4_1.rawBase .second + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase,layerFee6820,affine6820]
    change h ≤ 400 at hh
    omega

private def cfg1640:Koala6971.HeightFactors.Profile:=
  ⟨400,893627784,65000000000000000000,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

end
end Banks1640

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
  (3 * cap) * a none + 47768 * a.some.degree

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
  unfold weightAt80 Koala6971.HeightContact.weightAt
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
  ∀ j,(F.coeff j).natDegree ≤ b + 47768 * j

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
    (hQ:RawCut t Q) (hT:T.natDegree ≤ 131071) (hU:U.natDegree ≤ 178839)
    (j:ℕ): ((line Q T U).coeff j).natDegree ≤ t + 47768 * j:=by
  let b (i:Fin 3):ℕ:=131071 - i.val
  let F (i:Fin 3):Polynomial (Polynomial Geom):=
    Polynomial.C (K1_13.jet T i) + Polynomial.C (K1_13.jet U i) * Polynomial.X
  have hF (i:Fin 3):Bounded80L (F i) (b i):=by
    intro k
    have ht: (K1_13.jet T i).natDegree ≤ b i:=
      (natDegree_hasseDeriv_le T i.val).trans (Nat.sub_le_sub_right hT _)
    have hu: (K1_13.jet U i).natDegree ≤ b i + 47768:=by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
      have hi:=i.isLt
      change 178839 - i.val ≤ (131071 - i.val) + 47768
      omega
    change ((F i).coeff k).natDegree ≤ b i + 47768 * k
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
    (hhits: ∃ A:Finset I,178837 ≤ A.card ∧
      ∀ i ∈ A,(H * T + res).eval (embed (node i)) = embed (w i))
    (hc:RawContact 5000 w H res Q) (hQ:RawCut t Q)
    (hcut:t + 47768 * k < 5000 * 178837) :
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
    have hU:U.natDegree ≤ 178839:=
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
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,178837 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (L:ResidueChart P)
    {box t F} (hF:Source w P L box t F) {γ} (hγ:γ ∈ Γ)
    (hh:P.H.natDegree ≤ cap) {d:ℕ} (hd:t + d ≤ 5000 * 178837) :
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
  have hlt:t + (3 * cap) * m none + 47768 * m.some.degree < 5000 * 178837:=by
    change (3 * cap) * m none + 47768 * m.some.degree < d at hm
    omega
  have hD:=seed_motion w P L hh box t F hF (m none)
  let res:=residueAt L.numerator L.denominator (P.z γ)
  obtain ⟨Q,hQ,hrestore⟩:=K1_13_4_3_2.proof w Γ s P L _ _ _ hD γ hγ
  obtain ⟨T,hT,hST⟩:=L.quotient γ hγ
  change extend (s γ) = P.H * T + res at hST
  obtain ⟨A,hA,hhits⟩:=hw γ hγ
  have hhit: ∃ B:Finset I,178837 ≤ B.card ∧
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
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,178837 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (L:ResidueChart P) (hh:P.H.natDegree ≤ cap)
    (bound:cut + d ≤ 5000 * 178837) (G:PhysicalRow)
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
  change (3 * cap) * a none + 47768 * a.some.degree ≤ 0 at h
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
    {F G:GenericRow} (D:CommonPair70 F G)
    (hF : F ≠ 0) (hFC : Low6969Fat.Caps27 firstBox F)
    (hOrders: ∀ γ ∈ Γ,
      OrderAtHeight80 cap F (inclConst (z γ)) (trajectory (S γ)) first ∧
      OrderAtHeight80 cap G (inclConst (z γ)) (trajectory (S γ)) second) :
    ∃ (book:Finset K) (P R:Lower),book ⊆ Γ ∧ book.card ≤ 59600 ∧ P ≠ 0 ∧ R ≠ 0 ∧
      P.totalDegree + jetTotal D.left ≤ 6789 ∧ lowerIndex P + jetIndex D.left ≤ 2300 ∧
      R.totalDegree ≤ 250 ∧ lowerIndex R ≤ 80 ∧
      ∀ γ ∈ Γ,γ ∉ book → MvPolynomial.eval (trajectory (S γ)) (P * R) = 0 ∨
        (OrderAtHeight80 cap D.left (inclConst (z γ)) (trajectory (S γ)) first ∧
         OrderAtHeight80 cap D.right (inclConst (z γ)) (trajectory (S γ)) second):=by
  classical
  have fix_ne (f:GenericRow) (hf:f ∈ D.fixed):f ≠ 0:= (D.fixed_kind f hf).1.ne_zero
  have mov_ne (f:GenericRow) (hf:f ∈ D.moving):f ≠ 0:= (D.moving_kind f hf).1.ne_zero
  have mov_total: (∑ f ∈ D.moving,jetTotal f) ≤ 7:=by
    simpa only [jetTotal,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne] using D.moving_total
  have mov_index: (∑ f ∈ D.moving,jetIndex f) ≤ 2:=by
    simpa only [jetIndex,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne] using D.moving_index
  have mov_seed: (∑ f ∈ D.moving,seedDegree f) ≤ 45:=by
    simpa only [seedDegree,MvPolynomial.degreeOf_prod_eq _ _ mov_ne] using D.moving_seed
  let combinedSeed := seedDegree (∏ f ∈ D.moving, f)
  have seed_eq : (∑ f ∈ D.moving, seedDegree f) = combinedSeed := by
    simp only [combinedSeed,seedDegree,MvPolynomial.degreeOf_prod_eq _ _ mov_ne]
  have seed_le (f:GenericRow) (hf:f ∈ D.moving):seedDegree f ≤ combinedSeed:=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans_eq seed_eq
  choose! q qn qt qi qe using (fun f hf => fixed_lower f (fix_ne f hf) (D.fixed_kind f hf).2.2)
  have exists_moving (f:GenericRow) (hf:f ∈ D.moving):=
    moving_lower f (D.moving_kind f hf).1 (D.moving_kind f hf).2.1
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans (mov_total.trans (by decide)))
      (D.moving_kind f hf).2.2.1 (D.moving_kind f hf).2.2.2
  choose! r rn rt ri re using exists_moving
  let P:Lower:= ∏ f ∈ D.fixed,q f
  let R:Lower:= ∏ f ∈ D.moving,r f
  have Pn:P ≠ 0:=Finset.prod_ne_zero_iff.mpr qn
  have Rn:R ≠ 0:=Finset.prod_ne_zero_iff.mpr rn
  have Pt:P.totalDegree = ∑ f ∈ D.fixed,jetTotal f:=by
    unfold P
    rw [total_prod _ _ qn]
    exact Finset.sum_congr rfl qt
  have Pi:lowerIndex P = ∑ f ∈ D.fixed,jetIndex f:=by
    unfold P
    rw [index_prod _ _ qn]
    exact Finset.sum_congr rfl qi
  have div : (∏ f ∈ D.fixed, f) * D.left ∣ F := by
    refine dvd_trans ?_ (dvd_of_eq D.left_eq.symm)
    apply mul_dvd_mul_right
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Finset.prod_dvd_prod_of_dvd _ _ fun f hf => dvd_pow_self f (D.fixed_pos f hf).ne') _) _
  have Jt : jetTotal ((∏ f ∈ D.fixed, f) * D.left) ≤ 6789 :=
    (MvPolynomial.weightedTotalDegree_le_of_dvd _ div hF).trans hFC.1.1
  have Ji : jetIndex ((∏ f ∈ D.fixed, f) * D.left) ≤ 2300 :=
    (MvPolynomial.weightedTotalDegree_le_of_dvd _ div hF).trans hFC.1.2.1
  have Jn : (∏ f ∈ D.fixed, f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fix_ne
  have T : P.totalDegree + jetTotal D.left ≤ 6789 := by
    rw [Pt]
    simpa only [jetTotal, MvPolynomial.weightedTotalDegree_mul _ _ _ Jn D.left_ne,
      MvPolynomial.weightedTotalDegree_prod _ _ _ fix_ne] using Jt
  have I : lowerIndex P + jetIndex D.left ≤ 2300 := by
    rw [Pi]
    simpa only [jetIndex, MvPolynomial.weightedTotalDegree_mul _ _ _ Jn D.left_ne,
      MvPolynomial.weightedTotalDegree_prod _ _ _ fix_ne] using Ji
  have Rt:R.totalDegree ≤ 250:=by
    change (∏ f ∈ D.moving,r f).totalDegree ≤ 250
    rw [total_prod _ _ rn]
    calc _ ≤ ∑ f ∈ D.moving,(2 * combinedSeed) * jetTotal f:=
          Finset.sum_le_sum fun f hf => (rt f hf).trans
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_le f hf)))
      _ = 2 * (jetTotal (∏ f ∈ D.moving, f) * combinedSeed) := by
            rw [← Finset.mul_sum]
            simp only [jetTotal,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne]
            ring
      _ ≤ _ := Nat.mul_le_mul_left 2 D.moving_total_seed
  have Ri:lowerIndex R ≤ 80:=by
    change lowerIndex (∏ f ∈ D.moving,r f) ≤ 80
    rw [index_prod _ _ rn]
    calc _ ≤ ∑ f ∈ D.moving,((2 * combinedSeed) * jetIndex f + seedDegree f):=by
          apply Finset.sum_le_sum; intro f hf
          refine (ri f hf).trans ?_
          rw [Nat.add_mul,one_mul,Nat.mul_right_comm 2]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_le f hf))) _
      _ = (2 * jetIndex (∏ f ∈ D.moving,f) + 1) * combinedSeed := by
          rw [Finset.sum_add_distrib,← Finset.mul_sum,seed_eq]
          simp only [jetIndex,MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne]
          ring
      _ ≤ _ := D.moving_index_seed
  let book:=seedBook Γ z D.pure
  have hbook:book.card ≤ 59600:=
    (count_seed_roots Γ z hzinj D.pure D.pure_ne).trans D.pure_degree
  refine ⟨book,P,R,fun _ h => (mem_seedBook.mp h).1,hbook,Pn,Rn,T,I,Rt,Ri,?_⟩
  · intro γ hγ hnot
    let a:=inclConst (z γ)
    let y:=trajectory (S γ)
    change MvPolynomial.eval y (P * R) = 0 ∨ _
    by_cases hn:MvPolynomial.eval y (P * R) = 0
    · exact Or.inl hn
    rw [map_mul] at hn
    have hfixed (f:GenericRow) (hf:f ∈ D.fixed):MvPolynomial.eval (atPoint a y) f ≠ 0:=by
      rw [qe f hf]; exact eval_prod_factor_ne_zero (left_ne_zero_of_mul hn) hf
    have hmoving (f:GenericRow) (hf:f ∈ D.moving):MvPolynomial.eval (atPoint a y) f ≠ 0:=by
      intro h0; exact (eval_prod_factor_ne_zero (right_ne_zero_of_mul hn) hf) (re f hf _ _ h0)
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
    ∀ i j,(3 * cap) * i + 47768 * j < d →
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
  have hweight:weightAt80 cap (a.optionElim i) = (3 * cap) * i + 47768 * j:=by
    change (3 * cap) * a.optionElim i none + 47768 * (a.optionElim i).some.degree = _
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
    (∀ i t:ℕ,(3*h)*i + 47768*t < a → (F.coeff i).coeff t = 0) →
    (∀ i t:ℕ,(3*h)*i + 47768*t < b → (G.coeff i).coeff t = 0) →
    (Polynomial.X:Polynomial GenericX)^r ∣ resultant F G 11800 19100

open K1_13_4_6 (deg_resultant deg_pad_coeff)

theorem common_contact {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,178837 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (L:ResidueChart P) (cfg:Koala6971.HeightFactors.Profile)
    (hh:P.H.natDegree ≤ cfg.height) {cut a b r:ℕ}
    (left:HasRank27 w P L firstBox cut 1)
    (right:HasRank27 w P L secondBox cfg.cut cfg.rank)
    (ca:cut + a ≤ 5000 * 178837) (cb:cfg.cut + b ≤ 5000 * 178837)
    (det:RayOrder cfg.height a b r):Koala6979.Finish14.Contact Γ s r:=by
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
  obtain ⟨book,A,Q,hsub,hcard,hA,hQ,htA,hiA,htQ,hiQ,hcover⟩:=
    eliminate_common_80 cfg.positive Γ P.z (fun γ => extend (s γ)) P.injective D
      (K1_13_4_4.toGeneric_ne_zero (ind.ne_zero i))
      (Low6969FatSlots.toGeneric_caps27 ⟨src.1.1,src.2⟩) hOrders
  obtain ⟨J⟩:=padded27 D.left_ne D.right_ne D.proper D.left_caps D.right_caps
  let R:=seedResultant27 (pad D.left J.a) (pad D.right J.b)
  have tr : R.totalDegree ≤ 11800 * 6820 + 19100 * jetTotal D.left := by
    have h := deg_resultant (1 : Fin 3 → ℕ) (asSeedPoly (pad D.left J.a))
      (asSeedPoly (pad D.right J.b)) 11800 19100 (jetTotal D.left) 6820
      (fun i => deg_pad_coeff _ D.left J.a i)
      (fun i => (deg_pad_coeff _ D.right J.b i).trans D.right_caps.1.1)
    simpa only [R,seedResultant27,MvPolynomial.weightedTotalDegree_one] using h
  have ir : lowerIndex R ≤ 11800 * 2300 + 19100 * jetIndex D.left := by
    rw [lowerIndex_eq_weighted]
    exact deg_resultant Fin.val (asSeedPoly (pad D.left J.a))
      (asSeedPoly (pad D.right J.b)) 11800 19100 (jetIndex D.left) 2300
      (fun i => deg_pad_coeff _ D.left J.a i)
      (fun i => (deg_pad_coeff _ D.right J.b i).trans D.right_caps.1.2.1)
  refine ⟨book,A,Q,D.left,D.right,J,hsub,hcard,hA,hQ,?_,?_,htQ.trans (by decide),?_,D.proper,?_⟩
  · change R.totalDegree + 9004 * A.totalDegree ≤ 210145900
    omega
  · change lowerIndex R + 9004 * lowerIndex A ≤ 71070000
    omega
  · rw [← lowerIndex_eq_weighted]
    exact hiQ.trans (by decide)
  intro γ hγ hb
  rcases hcover γ hγ hb with he | ho
  · exact Or.inl he
  · refine Or.inr ?_
    change LowerOrder R (trajectory (extend (s γ))) r
    apply order_of_rays80
    intro v
    have hline :
        resultant ((asSeedPoly (pad D.left J.a)).map ((ray80 v).comp (K1_13_4.translate (trajectory (extend (s γ))))))
          ((asSeedPoly (pad D.right J.b)).map ((ray80 v).comp (K1_13_4.translate (trajectory (extend (s γ))))))
          11800 19100 =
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

theorem contact1640 {w:I → K} {Γ:Finset K} {s:K → Polynomial K}
    (hw: ∀ γ ∈ Γ,∃ T:Finset I,178837 ≤ T.card ∧ ∀ i ∈ T,(s γ).eval (node i) = w i)
    (P:PoleData Γ s) (hh:P.H.natDegree ≤ 400):Koala6979.Finish14.Contact Γ s 9004:=by
  obtain ⟨L⟩:=K1_13_4_1.proof Γ s P
  by_cases lh1 : P.H.natDegree ≤ 120
  · exact common_contact hw P L Early1.cfg1640 lh1 (a:=1030000) (b:=203000) (r:=9004)
      (Early1.firstLayer1640 w P L lh1) (Early1.secondLayer1640 w P L lh1) (by decide) (by decide)
      (Early1.resultant_order_1640 (R:=GenericX))
  by_cases lh : P.H.natDegree ≤ 215
  · exact common_contact hw P L Early.cfg1640 lh (a:=1030000) (b:=365000) (r:=9004)
      (Early.firstLayer1640 w P L lh) (Early.secondLayer1640 w P L lh (Nat.lt_of_not_ge lh1)) (by decide) (by decide)
      (Early.resultant_order_1640 (R:=GenericX))
  exact common_contact hw P L cfg1640 hh (a:=927179) (b:=557216) (r:=9004)
    (firstLayer1640 w P L hh) (secondLayer1640 w P L hh (Nat.lt_of_not_ge lh)) (by decide) (by decide)
    (resultant_order_1640 (R:=GenericX))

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
variable {C₀ N : ℕ} (M:P1.ModelAt C₀ u del) (F:P1.FamilyAt N M Γ)

/-- The bound is valid even if a marked scalar is zero. -/
theorem scalar_degree (γ:K) (hγ:γ ∈ Γ) :
    (F.scalar γ).natDegree ≤ 131071 + M.overhead.toNat:=by
  rcases (F.mark γ hγ).scalar_degree with hz | hd
  · simp [hz]
  · change ((F.scalar γ).natDegree:ℤ) ≤ 131071 + M.overhead at hd
    omega

/-- The same pole works for every mark. Only divisibility of the pole is
used, so repeated roots of the original denominator are allowed. -/
theorem pole_of_family (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 400) :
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

theorem family_contact1640 (ha : 178837 ≤ N) (lo:1 ≤ M.overhead) (hi:M.overhead ≤ 400) :
    Koala6979.Finish14.Contact Γ F.scalar 9004:=by
  obtain ⟨P,hdeg,_⟩:=pole_of_family M F lo hi
  exact contact1640 (w:=M.word) (fun γ h =>
    ⟨(F.mark γ h).bad.support,ha.trans (F.mark γ h).bad.agreement,(F.mark γ h).scalar_hits⟩) P (by omega)

end Family
end
end Koala7000.Height1640
