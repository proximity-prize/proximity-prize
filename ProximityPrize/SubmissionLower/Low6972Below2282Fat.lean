import ProximityPrize.SubmissionLower.Low6972Below2282Base
import ProximityPrize.SubmissionLower.Layer6971LayerFamilies

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-!
# Low-Window Fat-Factor Equations (`A = 179,711`) and Pricing for `M.overhead ≤ 2282`

1. Derives `fat_of_family_2308_72` at agreement `179,711` by reusing `Layer6971LayerBanks`'s
   height-`2308` banks, `Layer6971HeightFactors.select`, `Layer6971HeightElim`, `Layer6971HeightRay`,
   and `Layer6971LayerFamilies.from_pair` with the `A = 179,711` contact order (`a = 4,392,929`,
   `b = 2,032,267`, monotone step `48,651 ≥ 48,642`) and 6-slope tropical resultant hull giving
   resultant order `26,518 ≥ 21,437 = Low6969Fat.fatOrder`.
2. Adapts `Low6969FatCount.proof` to `Messages2282`, proving
   `scaleDen * Γ.card ≤ scaleNum * fatPrice (shape f)`.
-/

namespace Koala6972.Low2282Fat

section Layer2308Hull72
open Polynomial
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)
open scoped BigOperators

private def hf72 (i : ℕ) := slopeValue 6924 48651 4392929 i
private def hg72 (i : ℕ) := slopeValue 6924 48651 2032267 i
private def hrow72 (i : ℕ) :=
  max (slopeValue 1 8 929 i)
    (max (slopeValue 36 253 33410 i)
      (max (slopeValue 38 267 35263 i)
        (max (slopeValue 1 7 926 i)
          (max (slopeValue 1 5 663 i)
            (slopeValue 1 2 266 i)))))

private theorem hf_sup0 (i : ℕ) : 635 ≤ 1 * i + 8 * hf72 i := by
  have minimum : ∀ l : Fin 91, 635 ≤ 1 * ((4392929 + 6923 - 48651 * l.val) / 6924) + 8 * l.val := by decide
  by_cases h : hf72 i < 91
  · have ht := minimum ⟨hf72 i, h⟩
    change 635 ≤ 1 * ((4392929 + 6923 - 48651 * hf72 i) / 6924) + 8 * hf72 i at ht
    have hi : (4392929 + 6923 - 48651 * hf72 i) / 6924 ≤ i := by unfold hf72 slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem hf_sup1 (i : ℕ) : 22842 ≤ 36 * i + 253 * hf72 i := by
  have minimum : ∀ l : Fin 91, 22842 ≤ 36 * ((4392929 + 6923 - 48651 * l.val) / 6924) + 253 * l.val := by decide
  by_cases h : hf72 i < 91
  · have ht := minimum ⟨hf72 i, h⟩
    change 22842 ≤ 36 * ((4392929 + 6923 - 48651 * hf72 i) / 6924) + 253 * hf72 i at ht
    have hi : (4392929 + 6923 - 48651 * hf72 i) / 6924 ≤ i := by unfold hf72 slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem hf_sup2 (i : ℕ) : 24109 ≤ 38 * i + 267 * hf72 i := by
  have minimum : ∀ l : Fin 91, 24109 ≤ 38 * ((4392929 + 6923 - 48651 * l.val) / 6924) + 267 * l.val := by decide
  by_cases h : hf72 i < 91
  · have ht := minimum ⟨hf72 i, h⟩
    change 24109 ≤ 38 * ((4392929 + 6923 - 48651 * hf72 i) / 6924) + 267 * hf72 i at ht
    have hi : (4392929 + 6923 - 48651 * hf72 i) / 6924 ≤ i := by unfold hf72 slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem hf_sup3 (i : ℕ) : 633 ≤ 1 * i + 7 * hf72 i := by
  have minimum : ∀ l : Fin 91, 633 ≤ 1 * ((4392929 + 6923 - 48651 * l.val) / 6924) + 7 * l.val := by decide
  by_cases h : hf72 i < 91
  · have ht := minimum ⟨hf72 i, h⟩
    change 633 ≤ 1 * ((4392929 + 6923 - 48651 * hf72 i) / 6924) + 7 * hf72 i at ht
    have hi : (4392929 + 6923 - 48651 * hf72 i) / 6924 ≤ i := by unfold hf72 slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem hf_sup4 (i : ℕ) : 453 ≤ 1 * i + 5 * hf72 i := by
  have minimum : ∀ l : Fin 91, 453 ≤ 1 * ((4392929 + 6923 - 48651 * l.val) / 6924) + 5 * l.val := by decide
  by_cases h : hf72 i < 91
  · have ht := minimum ⟨hf72 i, h⟩
    change 453 ≤ 1 * ((4392929 + 6923 - 48651 * hf72 i) / 6924) + 5 * hf72 i at ht
    have hi : (4392929 + 6923 - 48651 * hf72 i) / 6924 ≤ i := by unfold hf72 slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem hf_sup5 (i : ℕ) : 182 ≤ 1 * i + 2 * hf72 i := by
  have minimum : ∀ l : Fin 91, 182 ≤ 1 * ((4392929 + 6923 - 48651 * l.val) / 6924) + 2 * l.val := by decide
  by_cases h : hf72 i < 91
  · have ht := minimum ⟨hf72 i, h⟩
    change 182 ≤ 1 * ((4392929 + 6923 - 48651 * hf72 i) / 6924) + 2 * hf72 i at ht
    have hi : (4392929 + 6923 - 48651 * hf72 i) / 6924 ≤ i := by unfold hf72 slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega

private theorem hg_sup0 (i : ℕ) : 294 ≤ 1 * i + 8 * hg72 i := by
  have minimum : ∀ l : Fin 42, 294 ≤ 1 * ((2032267 + 6923 - 48651 * l.val) / 6924) + 8 * l.val := by decide
  by_cases h : hg72 i < 42
  · have ht := minimum ⟨hg72 i, h⟩
    change 294 ≤ 1 * ((2032267 + 6923 - 48651 * hg72 i) / 6924) + 8 * hg72 i at ht
    have hi : (2032267 + 6923 - 48651 * hg72 i) / 6924 ≤ i := by unfold hg72 slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem hg_sup1 (i : ℕ) : 10568 ≤ 36 * i + 253 * hg72 i := by
  have minimum : ∀ l : Fin 42, 10568 ≤ 36 * ((2032267 + 6923 - 48651 * l.val) / 6924) + 253 * l.val := by decide
  by_cases h : hg72 i < 42
  · have ht := minimum ⟨hg72 i, h⟩
    change 10568 ≤ 36 * ((2032267 + 6923 - 48651 * hg72 i) / 6924) + 253 * hg72 i at ht
    have hi : (2032267 + 6923 - 48651 * hg72 i) / 6924 ≤ i := by unfold hg72 slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem hg_sup2 (i : ℕ) : 11154 ≤ 38 * i + 267 * hg72 i := by
  have minimum : ∀ l : Fin 42, 11154 ≤ 38 * ((2032267 + 6923 - 48651 * l.val) / 6924) + 267 * l.val := by decide
  by_cases h : hg72 i < 42
  · have ht := minimum ⟨hg72 i, h⟩
    change 11154 ≤ 38 * ((2032267 + 6923 - 48651 * hg72 i) / 6924) + 267 * hg72 i at ht
    have hi : (2032267 + 6923 - 48651 * hg72 i) / 6924 ≤ i := by unfold hg72 slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem hg_sup3 (i : ℕ) : 293 ≤ 1 * i + 7 * hg72 i := by
  have minimum : ∀ l : Fin 42, 293 ≤ 1 * ((2032267 + 6923 - 48651 * l.val) / 6924) + 7 * l.val := by decide
  by_cases h : hg72 i < 42
  · have ht := minimum ⟨hg72 i, h⟩
    change 293 ≤ 1 * ((2032267 + 6923 - 48651 * hg72 i) / 6924) + 7 * hg72 i at ht
    have hi : (2032267 + 6923 - 48651 * hg72 i) / 6924 ≤ i := by unfold hg72 slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem hg_sup4 (i : ℕ) : 210 ≤ 1 * i + 5 * hg72 i := by
  have minimum : ∀ l : Fin 42, 210 ≤ 1 * ((2032267 + 6923 - 48651 * l.val) / 6924) + 5 * l.val := by decide
  by_cases h : hg72 i < 42
  · have ht := minimum ⟨hg72 i, h⟩
    change 210 ≤ 1 * ((2032267 + 6923 - 48651 * hg72 i) / 6924) + 5 * hg72 i at ht
    have hi : (2032267 + 6923 - 48651 * hg72 i) / 6924 ≤ i := by unfold hg72 slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega
private theorem hg_sup5 (i : ℕ) : 84 ≤ 1 * i + 2 * hg72 i := by
  have minimum : ∀ l : Fin 42, 84 ≤ 1 * ((2032267 + 6923 - 48651 * l.val) / 6924) + 2 * l.val := by decide
  by_cases h : hg72 i < 42
  · have ht := minimum ⟨hg72 i, h⟩
    change 84 ≤ 1 * ((2032267 + 6923 - 48651 * hg72 i) / 6924) + 2 * hg72 i at ht
    have hi : (2032267 + 6923 - 48651 * hg72 i) / 6924 ≤ i := by unfold hg72 slopeValue; omega
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)
  · omega

private theorem hrow72_le (i j : ℕ) : hrow72 (i + j) ≤ hf72 i + hg72 j := by
  unfold hrow72
  simp only [max_le_iff]
  have h0 : slopeValue 1 8 929 (i + j) ≤ hf72 i + hg72 j := by
    have hp := hf_sup0 i; have hq := hg_sup0 j; unfold slopeValue; omega
  have h1 : slopeValue 36 253 33410 (i + j) ≤ hf72 i + hg72 j := by
    have hp := hf_sup1 i; have hq := hg_sup1 j; unfold slopeValue; omega
  have h2 : slopeValue 38 267 35263 (i + j) ≤ hf72 i + hg72 j := by
    have hp := hf_sup2 i; have hq := hg_sup2 j; unfold slopeValue; omega
  have h3 : slopeValue 1 7 926 (i + j) ≤ hf72 i + hg72 j := by
    have hp := hf_sup3 i; have hq := hg_sup3 j; unfold slopeValue; omega
  have h4 : slopeValue 1 5 663 (i + j) ≤ hf72 i + hg72 j := by
    have hp := hf_sup4 i; have hq := hg_sup4 j; unfold slopeValue; omega
  have h5 : slopeValue 1 2 266 (i + j) ≤ hf72 i + hg72 j := by
    have hp := hf_sup5 i; have hq := hg_sup5 j; unfold slopeValue; omega
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private theorem hf72_sum : (∑ i : Fin 24400, hf72 i.val) = 29011 := by
  exact sum_trim _ _ 635 _ (by decide) (by intro i hi; unfold hf72 slopeValue; omega) (by decide)
private theorem hg72_sum : (∑ i : Fin 35200, hg72 i.val) = 6299 := by
  exact sum_trim _ _ 294 _ (by decide) (by intro i hi; unfold hg72 slopeValue; omega) (by decide)
private theorem hrow72_sum : (∑ i : Fin (24400 + 35200), hrow72 i.val) = 61828 := by
  exact sum_trim _ _ 929 _ (by decide) (by intro i hi; unfold hrow72 slopeValue; omega) (by decide)

private def hcol72 {m n : ℕ} (j : Fin (m + n)) : ℕ :=
  j.addCases (fun i : Fin m => hf72 i) (fun i : Fin n => hg72 i)

private theorem resultant_order_2308_72_gen {R : Type*} [CommRing R]
    (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 6924 * i + 48651 * l < 4392929 → (F.coeff i).coeff l = 0)
    (hG : ∀ i l : ℕ, 6924 * i + 48651 * l < 2032267 → (G.coeff i).coeff l = 0) :
    (Polynomial.X : Polynomial R) ^ 26518 ∣ Polynomial.resultant F G 24400 35200 := by
  have hf : ∀ i, (Polynomial.X : Polynomial R) ^ (hf72 i) ∣ F.coeff i := by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    unfold hf72 slopeValue at hl
    omega
  have hg : ∀ i, (Polynomial.X : Polynomial R) ^ (hg72 i) ∣ G.coeff i := by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    unfold hg72 slopeValue at hl
    omega
  unfold Polynomial.resultant
  apply determinant _ (fun i => hrow72 i.val) (hcol72 (m := 24400) (n := 35200))
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, hcol72, Fin.addCases_left, Set.mem_Icc]
      split_ifs with h
      · have hr := hrow72_le j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show hrow72 i.val - hf72 j.val ≤ hg72 (i.val - j.val) by omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, hcol72, Fin.addCases_right, Set.mem_Icc]
      split_ifs with h
      · have hr := hrow72_le (i.val - j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show hrow72 i.val - hg72 j.val ≤ hf72 (i.val - j.val) by omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add, hrow72_sum]
    simp only [hcol72, Fin.addCases_left, Fin.addCases_right, hf72_sum, hg72_sum]
    decide

private theorem resultant_order_2308_72 :
    Koala6971.HeightRay.DeterminantBound 2308 4392929 2032267 26518 :=
  fun F G hF hG => resultant_order_2308_72_gen F G hF hG
end Layer2308Hull72

/-! ### Fat equations at `A = 179,711` (`cap = 2308`, order `26,518 ≥ 21,437`) -/

section Layer2308Contact72
noncomputable section
open Polynomial Finset
open Low6969Prices (FatEquations Holds)
open K1 K1_13 K1_13_4_3 Low6969Fat
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight Necessary MixedOrder PairOrders CommonPair toGeneric
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines translate_map)
open Koala6971.HeightContact (weightAt OrderAtHeight mixedOrder_iff_coeff seed_motion mixedHasse_order)
open FrobeniusLocator ProximityPrize.Benchmark

private def Bounded72L (F : Polynomial (Polynomial Geom)) (b : ℕ) : Prop :=
  ∀ j, (F.coeff j).natDegree ≤ b + 48651 * j

private theorem bounded72L_mul {F G : Polynomial (Polynomial Geom)} {a b : ℕ}
    (hF : Bounded72L F a) (hG : Bounded72L G b) : Bounded72L (F * G) (a + b) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum, Nat.mul_add]
  omega

private theorem bounded72L_C (f : Polynomial Geom) {a : ℕ} (hf : f.natDegree ≤ a) :
    Bounded72L (Polynomial.C f) a := by
  intro j
  by_cases h : j = 0
  · simpa [h] using hf
  · simp [Polynomial.coeff_C, h]

private theorem bounded72L_prod {ι : Type*} (A : Finset ι)
    (f : ι → Polynomial (Polynomial Geom)) (b : ι → ℕ) (hf : ∀ i ∈ A, Bounded72L (f i) (b i)) :
    Bounded72L (∏ i ∈ A, f i) (∑ i ∈ A, b i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using bounded72L_C (1 : Polynomial Geom) (a := 0) (by simp)
  | insert i A hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact bounded72L_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem bounded72L_pow {f : Polynomial (Polynomial Geom)} {b : ℕ}
    (hf : Bounded72L f b) (n : ℕ) : Bounded72L (f ^ n) (b * n) := by
  induction n with
  | zero => simpa using bounded72L_C (1 : Polynomial Geom) (a := 0) (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact bounded72L_mul ih hf

private theorem line_degree_72L (Q : Row 3) (T U : Polynomial Geom) (t : ℕ)
    (hQ : RawCut t Q) (hT : T.natDegree ≤ 131071) (hU : U.natDegree ≤ 179713)
    (j : ℕ) : ((line Q T U).coeff j).natDegree ≤ t + 48651 * j := by
  let b (i : Fin 3) : ℕ := 131071 - i.val
  let F (i : Fin 3) : Polynomial (Polynomial Geom) :=
    Polynomial.C (K1_13.jet T i) + Polynomial.C (K1_13.jet U i) * Polynomial.X
  have hF (i : Fin 3) : Bounded72L (F i) (b i) := by
    intro k
    have ht : (K1_13.jet T i).natDegree ≤ b i :=
      (natDegree_hasseDeriv_le T i.val).trans (Nat.sub_le_sub_right hT _)
    have hu : (K1_13.jet U i).natDegree ≤ b i + 48651 := by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
      have hi := i.isLt
      change 179713 - i.val ≤ (131071 - i.val) + 48651
      omega
    change ((F i).coeff k).natDegree ≤ b i + 48651 * k
    rw [show F i = _ from rfl, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    by_cases h0 : k = 0
    · simpa [h0] using ht
    · by_cases h1 : k = 1
      · simpa [h1] using hu
      · simp [h0, h1]
  unfold line
  rw [MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro a ha
  have hterm := bounded72L_mul (bounded72L_C (Q.coeff a) le_rfl)
    (bounded72L_prod a.support (fun i => F i ^ a i) (fun i => b i * a i)
      (fun i _ => bounded72L_pow (hF i) (a i))) j
  exact hterm.trans (Nat.add_le_add_right (hQ a ha) _)

private theorem raw_locator_order_72L (w : I → K) (H res T : Polynomial Geom) (t k : ℕ) (Q : Row 3)
    (hT : T.natDegree ≤ 131071)
    (hhits : ∃ A : Finset I, 179711 ≤ A.card ∧
      ∀ i ∈ A, (H * T + res).eval (embed (node i)) = embed (w i))
    (hc : RawContact 5000 w H res Q) (hQ : RawCut t Q)
    (hcut : t + 48651 * k < 5000 * 179711) :
    LowerOrder (MvPolynomial.map inclX Q) (trajectory T) (k + 1) := by
  classical
  obtain ⟨B, hB, hhits⟩ := hhits
  obtain ⟨A, hAB, hA⟩ := Finset.exists_subset_card_eq hB
  let x (i : I) := embed (node i)
  have ho : OrderAt Q T (k + 1) := by
    apply order_of_locator_lines Q T (locator x A) (locator_monic x A).ne_zero
    intro V hV j hj
    let L := locator x A
    let U := L * V
    have hU : U.natDegree ≤ 179713 :=
      natDegree_mul_le.trans (by rw [locator_natDegree, hA]; omega)
    have hcontact (i : I) (hi : i ∈ A) (c : Geom) :
        (Polynomial.X - C (x i)) ^ 5000 ∣ (line Q T U).eval (C c) := by
      rw [eval_line]
      apply hc i
      have hL : L.eval (x i) = 0 := locator_eval_zero x A i hi
      have hU0 : U.eval (x i) = 0 := by simp [U, hL]
      have ht : (T + c • U).eval (x i) = T.eval (x i) := by simp [eval_smul, hU0]
      change (H * (T + c • U) + res).eval (x i) = _
      rw [eval_add, eval_mul, ht, ← eval_mul, ← eval_add]
      exact hhits i (hAB hi)
    have hx : Function.Injective x :=
      (RingHom.injective embed).comp IRSProfile.domain.injective
    apply K1_11.eq_zero_of_many_contacts A x hx 5000
    · exact fun i hi => coeff_contact _ _ _ (hcontact i hi) j
    · rw [hA]
      exact (line_degree_72L Q T U t hQ hT hU j).trans_lt (by omega)
  intro a
  rw [translate_map]
  intro ha
  exact ho a (MvPolynomial.support_map_subset _ _ ha)

private theorem source_order_72L {cap : ℕ} {w Γ s}
    (hw : ∀ γ ∈ Γ, ∃ T : Finset I, 179711 ≤ T.card ∧ ∀ i ∈ T, (s γ).eval (node i) = w i)
    (P : PoleData Γ s) (L : ResidueChart P)
    {box t F} (hF : Source w P L box t F) {γ} (hγ : γ ∈ Γ)
    (hh : P.H.natDegree ≤ cap) {d : ℕ} (hd : t + d ≤ 5000 * 179711) :
    OrderAtHeight cap (K1_13_4.toGeneric F) (inclConst (P.z γ)) (trajectory (extend (s γ))) d := by
  set z := inclConst (P.z γ)
  set y := trajectory (extend (s γ))
  apply mixedOrder_iff_coeff.mpr
  intro m hm
  let a : SeedVar →₀ ℕ := Finsupp.single none (m none)
  let b : SeedVar →₀ ℕ := m.some.optionElim 0
  have hab : a + b = m := by
    ext i; cases i <;> simp [a, b]
  have hdis : ∀ i, i ∉ a.support ∨ i ∉ b.support := by
    intro i; cases i <;> simp [a, b, Finsupp.mem_support_iff]
  have hlt : t + (3 * cap) * m none + 48651 * m.some.degree < 5000 * 179711 := by
    change (3 * cap) * m none + 48651 * m.some.degree < d at hm
    omega
  have hD := seed_motion w P L hh box t F hF (m none)
  let res := residueAt L.numerator L.denominator (P.z γ)
  obtain ⟨Q, hQ, hrestore⟩ := K1_13_4_3_2.proof w Γ s P L _ _ _ hD γ hγ
  obtain ⟨T, hT, hST⟩ := L.quotient γ hγ
  change extend (s γ) = P.H * T + res at hST
  obtain ⟨A, hA, hhits⟩ := hw γ hγ
  have hhit : ∃ B : Finset I, 179711 ≤ B.card ∧
      ∀ i ∈ B, (P.H * T + res).eval (embed (node i)) = embed (w i) := by
    refine ⟨A, hA, fun i hi => ?_⟩
    rw [← hST, extend, Polynomial.eval_map, Polynomial.eval₂_at_apply, hhits i hi]
  have hcontact := rawContact_of_restore 5000 w P.H res (P.z γ) (box.b + box.j) _ Q
    P.nodes hD.2.2.1 hrestore
  have ho_raw := raw_locator_order_72L w P.H res T _ m.some.degree Q hT hhit hcontact hQ hlt
  have ho : LowerOrder (atSeed z (K1_13_4.toGeneric (clearedSeed P.H (m none) F))) y (m.some.degree + 1) := by
    rw [show y = trajectory (P.H * T + res) by rw [← hST]]
    exact trueOrder_of_raw P.H res T (P.z γ) (box.b + box.j) (m.some.degree + 1) _ Q
      P.monic.ne_zero hrestore ho_raw
  have hc := coeff_eq_zero_of_lowerOrder ho m.some (Nat.lt_succ_self _)
  change (K1_13_4.translate y (atSeed z (K1_13_4.toGeneric (clearedSeed P.H (m none) F)))).coeff m.some = 0 at hc
  have hmap :
      K1_13_4.translate y (atSeed z (K1_13_4.toGeneric (clearedSeed P.H (m none) F))) =
        MvPolynomial.C (inclX (P.H ^ (3 * m none))) *
          K1_13_4.translate y (atSeed z (K1_13_4.toGeneric (mixedHasse a F))) := by
    simp [clearedSeed, K1_13_4.toGeneric, a, atSeed, K1_13_4.translate]
  rw [hmap, MvPolynomial.coeff_C_mul] at hc
  have hn : inclX (P.H ^ (3 * m none)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Geom) GenericX)).mpr (pow_ne_zero _ P.monic.ne_zero)
  have hcoef := (mul_eq_zero.mp hc).resolve_left hn
  rw [translate_atSeed, coeff_atSeed_zero, ← partial_eq_mixedHasse, K1_13_4.toGeneric, map_partial,
    translate_partial] at hcoef
  change (hasse a (K1_13_4.translate (atPoint z y) (K1_13_4.toGeneric F))).coeff b = 0 at hcoef
  rw [coeff_partial_eq_of_disjoint _ _ _ hdis, hab] at hcoef
  exact hcoef

private theorem filtered_order_72L {cap cut d : ℕ} {w Γ s}
    (hw : ∀ γ ∈ Γ, ∃ T : Finset I, 179711 ≤ T.card ∧ ∀ i ∈ T, (s γ).eval (node i) = w i)
    (P : PoleData Γ s) (L : ResidueChart P) (hh : P.H.natDegree ≤ cap)
    (bound : cut + d ≤ 5000 * 179711) (G : PhysicalRow)
    (hG : G ∈ Koala6971.HeightContact.filteredRows w P L cap cut) {γ} (hγ : γ ∈ Γ) :
    OrderAtHeight cap (K1_13_4.toGeneric G) (inclConst (P.z γ)) (trajectory (extend (s γ))) d := by
  let z := inclConst (P.z γ)
  let y := trajectory (extend (s γ))
  change G ∈ Submodule.span Geom _ at hG
  induction hG using Submodule.span_induction with
  | mem Q hQ =>
      obtain ⟨t, F, a, hF, ht, rfl⟩ := hQ
      apply mixedHasse_order
      apply source_order_72L hw P L hF.1 hγ hh
      change t + weightAt cap a ≤ cut at ht
      omega
  | zero =>
    exact mixedOrder_iff_coeff.mpr (fun _ _ => by simp [K1_13_4.toGeneric])
  | add Q R _ _ hQ hR =>
    exact mixedOrder_iff_coeff.mpr (fun a ha => by
      simp only [K1_13_4.toGeneric, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact (congrArg₂ (· + ·)
        (mixedOrder_iff_coeff.mp hQ a ha) (mixedOrder_iff_coeff.mp hR a ha)).trans (add_zero 0))
  | smul c Q _ hQ =>
    apply mixedOrder_iff_coeff.mpr
    intro a ha
    have hsmul : c • Q = MvPolynomial.C (Polynomial.C c) * Q := by
      rw [Algebra.smul_def]
      rfl
    rw [hsmul]
    simp only [K1_13_4.toGeneric, map_mul, MvPolynomial.map_C, K1_13_4.translate, MvPolynomial.eval₂Hom_C,
      MvPolynomial.coeff_C_mul]
    exact mul_eq_zero.mpr (Or.inr (mixedOrder_iff_coeff.mp hQ a ha))

private theorem at2308_72 {Γ : Finset K} {s : K → Polynomial K} {w : I → K} (P : PoleData Γ s)
    (hw : ∀ γ ∈ Γ, ∃ T : Finset I, 179711 ≤ T.card ∧ ∀ i ∈ T, (s γ).eval (node i) = w i)
    (hh : P.H.natDegree ≤ 2308) :
    Koala6971.LayerPairs.HasPair P 2308 4392929 2032267 := by
  obtain ⟨L⟩ := K1_13_4_1.proof Γ s P
  obtain ⟨f, ind, memb⟩ := Koala6971.TrimBank.firstLayer2308 w P L hh
  let i : Fin 1 := 0
  have src := memb i
  obtain ⟨G, hG, common⟩ := Koala6971.HeightFactors.select Koala6971.LayerPairs.cfg2308
    w Γ s P L (f i) (ind.ne_zero i) ⟨src.1.1, src.2⟩
    (Koala6971.TrimBank.secondLayer2308 w P L hh)
  exact ⟨K1_13_4.toGeneric (f i), K1_13_4.toGeneric G, common, fun γ hγ =>
    ⟨source_order_72L hw P L src.1 hγ hh (by decide),
     filtered_order_72L hw P L hh (by decide) G hG hγ⟩⟩

private theorem orderAt_mono {R : Row 3} {S : Polynomial Geom} {a b : ℕ}
    (hab : a ≤ b) (h : OrderAt R S b) : OrderAt R S a :=
  fun m hm => hab.trans (h m hm)

theorem fat_of_family_2308_72 {cap u del Γ} (M : P1.ModelAt cap u del)
    (F : P1.FamilyAt 179711 M Γ) (lo : 1 ≤ M.overhead) (hi : M.overhead ≤ 2308) :
    ∃ (book : Finset K) (E : Low6969Prices.FatEquations), book.card ≤ 59600 ∧
      ∀ γ ∈ Γ, γ ∉ book → Low6969Prices.Holds E (extend (F.scalar γ)) := by
  obtain ⟨pole, hpole⟩ := ModelExactPole6966.exists_pole M F lo (hi.trans (by decide))
  have hdeg : pole.H.natDegree ≤ 2308 := by rw [hpole]; omega
  have hhits : ∀ γ ∈ Γ, ∃ T : Finset I, 179711 ≤ T.card ∧
      ∀ i ∈ T, (F.scalar γ).eval (node i) = M.word i :=
    fun γ hγ => ⟨(F.mark γ hγ).bad.support, (F.mark γ hγ).bad.agreement, (F.mark γ hγ).scalar_hits⟩
  obtain ⟨book, E, hcard, hcover⟩ :=
    Koala6971.LayerFamilies.from_pair pole (by decide : 0 < 3 * 2308)
      (at2308_72 pole hhits hdeg) resultant_order_2308_72
  refine ⟨book, E, hcard, fun γ hγ hnb => ?_⟩
  rcases hcover γ hγ hnb with hc | ho
  · exact Or.inl hc
  · exact Or.inr (orderAt_mono (by decide : Low6969Fat.fatOrder ≤ 26518) ho)

end
end Layer2308Contact72

noncomputable section

open Polynomial Finset
open P3 (K I node)
open K1_13 (Geom Row Shape InBox shape atJet OrderAt extend embed OnFactor
  FatEligible chart ceilDiv mixed32)
open K1_13_7_1 (Chamber)
open K1_13_6 (GeoJets toGeneric separant Invariant markIdeal Pieces)
open K1_13_7 (LowerCaps ProperLowerPair RegularAt lowerPoint lowerPoint_injective)
open K1_13_7_2 (ProperMark ThreefoldSections ThreefoldPieces lowerFlow lifted_at_mark)
open Low6969Prices (SmallFactor FatEquations Holds resultantBox physicalDegree taylorLength
  fatPrice incidenceGap errors)
open Low6969FatCount (divisorBox divisorChart fatChart hypersurfacePrice singularPrice
  highCurvePrice isolatedPrice fat_price_sum buy_divisors residual_strata isolated_bound
  HighCurve IsolatedFat curveLength)
open Koala6972.Low2282Base (Messages2282 scaleDen scaleNum section_capacity_raw
  section_capacity_scaled pieces_curve_capacity_scaled pieces_surface_capacity
  scale_le_of_le scale_ceilDiv)
open scoped BigOperators Polynomial

/-! ### Singular stratum (`c1`) for `Messages2282` -/

section Singular
open K1_13_1 (topView topView_degree)
open K1_13_7_1 (topAt eval_topAt topAt_coeff topView_separant factorial_cast_ne_zero
  shape_chamber exists_chart TaylorChart GeoFits toGeneric_fits toGeneric_injective
  proper_generic evalGeneric_toGeneric SliceBound derivative_degree derivative_in_box)
open P0_9_7_1 (sparse_bound surface_sections derivativeBox derivative_box)

private theorem regular_derivative (f : Row 4) (S : Polynomial Geom)
    (htop : (shape f).t < K1.p) (hon : OnFactor f S) (hs : atJet (separant f) S = 0) :
    ∃ j, 0 < j ∧ j < (shape f).t ∧
      atJet ((separant^[j]) f) S = 0 ∧ atJet (separant ((separant^[j]) f)) S ≠ 0 := by
  classical
  let t := (shape f).t
  let P := topAt S f
  have hdeg : P.natDegree ≤ t := Polynomial.natDegree_map_le.trans_eq (topView_degree f)
  have hnz : (derivative^[t] P).coeff 0 ≠ 0 := by
    rw [coeff_iterate_derivative, Nat.zero_add, Nat.descFactorial_self, nsmul_eq_mul]
    change (t.factorial : Polynomial Geom) * P.coeff t ≠ 0
    rw [← map_natCast (Polynomial.C : Geom →+* Polynomial Geom)]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (factorial_cast_ne_zero htop))
      (by simpa only [P, t, topAt_coeff] using hon.2)
  have hc : derivative^[t] P = Polynomial.C ((derivative^[t] P).coeff 0) :=
    eq_C_of_natDegree_le_zero ((natDegree_iterate_derivative _ _).trans
      (by omega : P.natDegree - t ≤ 0))
  have he (k : ℕ) : atJet ((separant^[k]) f) S =
      (derivative^[k] P).eval (K1_13.jet S (3 : Fin 4)) := by
    rw [← eval_topAt]
    congr 1
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      change (topView (separant ((separant^[k]) f))).map (MvPolynomial.eval (K1_13.jet S)) = _
      rw [topView_separant, ← derivative_map]
      exact congrArg derivative ih
  have ht_nonzero : atJet ((separant^[t]) f) S ≠ 0 := by
    rw [he, hc, Polynomial.eval_C]
    exact hnz
  have hex : ∃ k, atJet ((separant^[k]) f) S ≠ 0 := ⟨t, ht_nonzero⟩
  let k := Nat.find hex
  have hk : atJet ((separant^[k]) f) S ≠ 0 := Nat.find_spec hex
  have hkt : k ≤ t := Nat.find_min' hex ht_nonzero
  have hk0 : k ≠ 0 := by
    intro h
    apply hk
    simpa only [h, Function.iterate_zero_apply] using hon.1
  have hk1 : k ≠ 1 := by
    intro h
    apply hk
    simpa only [h, Function.iterate_one] using hs
  have hprev : k - 1 + 1 = k := by omega
  refine ⟨k - 1, by omega, by omega, ?_, ?_⟩
  · exact not_ne_iff.mp (Nat.find_min hex (by omega : k - 1 < k))
  · have he' : (separant^[k]) f = separant ((separant^[k - 1]) f) := by
      conv_lhs => rw [← hprev]
      rw [Function.iterate_succ_apply']
    simpa only [he'] using hk

private theorem chart_le (p : Shape) (hp : Chamber p) (ht : 1 < p.t) (hb : p.b ≤ 60) :
    InBox (chart (K1_13.taylorLength + 4) (derivativeBox p))
      (chart (taylorLength + 4) p) := by
  obtain ⟨hjb, htj⟩ := hp
  have hB : 1 + 267352 * (p.b - 1 - 1) ≤ 1 + 266766 * (p.b - 1) := by omega
  have hJ : 267352 * (p.j - 3 - 3) + 133676 + 3 ≤
      266766 * (p.j - 3) + 133383 + 3 := by omega
  have hT : 267352 * (p.t - 1 - 1) + 133676 + 1 ≤
      266766 * (p.t - 1) + 133383 + 1 := by omega
  exact ⟨max_le_max hB hJ, hJ, min_le_min hT (Nat.div_le_div_right hJ)⟩

private theorem exists_derivative_chart (f : Row 4) (he : FatEligible (shape f))
    (ht : 1 < (shape f).t) {j : ℕ} (hj : 0 < j) :
    let g := (separant^[j]) f
    ∃ C : TaylorChart, C.Fits (chart (taylorLength + 4) (shape f).chamber) ∧
      ∀ S : Polynomial Geom, atJet g S = 0 → RegularAt g S → C.Recovers S := by
  dsimp only
  let p := (shape f).chamber
  let q := derivativeBox p
  have hp : Chamber p := shape_chamber f
  have htp : 1 < p.t := ht
  have hpb : p.b ≤ 60 := max_le he.1 (he.2.trans (by decide))
  have hq : Chamber q := by
    obtain ⟨hjb, htj⟩ := hp
    change p.j - 3 ≤ p.b - 1 ∧ 3 * (p.t - 1) ≤ p.j - 3
    omega
  have htq : 0 < q.t := by
    change 0 < p.t - 1
    omega
  obtain ⟨C, hC, hrecover⟩ := exists_chart ((separant^[j]) f) q (derivative_box f hj) hq htq
  have hbox := chart_le p hp htp hpb
  have widen {P : GeoJets} (hP : GeoFits P (chart (K1_13.taylorLength + 4) q)) :
      GeoFits P (chart (taylorLength + 4) p) :=
    ⟨hP.1.trans hbox.1, hP.2.1.trans hbox.2.1, hP.2.2.trans hbox.2.2⟩
  exact ⟨C, ⟨widen hC.1, fun i => widen (hC.2 i)⟩, hrecover⟩

private theorem derivative_proper {f : Row 4} (hf : SmallFactor f) (j : ℕ)
    (hj : 0 < j) (hg : (separant^[j]) f ≠ 0) : ¬ f ∣ (separant^[j]) f := by
  rintro ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    intro hz
    exact hg (by rw [hq, hz, mul_zero])
  have hd := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hf.1.ne_zero hq0
  have h := derivative_degree f j
  have ht : 0 < f.degreeOf 3 := hf.2.1
  change ((separant^[j]) f).degreeOf 3 ≤ f.degreeOf 3 - j at h
  rw [hq, hd] at h
  omega

private theorem singular_one_piece {w Γ s} (hm : Messages2282 w Γ s) (f : Row 4)
    (hf : SmallFactor f) (j : ℕ) (hj : 0 < j) (helig : FatEligible (shape f))
    (ht : 1 < (shape f).t)
    (hmarks : ∀ γ ∈ Γ, atJet f (extend (s γ)) = 0 ∧
      atJet ((separant^[j]) f) (extend (s γ)) = 0 ∧
      RegularAt ((separant^[j]) f) (extend (s γ))) :
    let p := (shape f).chamber
    let h := chart (taylorLength + 4) p
    Γ.card ≤ 4 * (mixed32 p p h h / 32) := by
  classical
  dsimp only
  by_cases hΓ : Γ.Nonempty
  · obtain ⟨γ, hγ⟩ := hΓ
    let g := (separant^[j]) f
    let p := (shape f).chamber
    let h := chart (taylorLength + 4) p
    let d := mixed32 p p h h / 32
    have hg0 : g ≠ 0 := by
      intro hz
      exact (hmarks γ hγ).2.2 (by simp [show (separant^[j]) f = 0 from hz, atJet])
    have hpf : InBox (shape f) p := ⟨le_max_left _ _, le_rfl, le_rfl⟩
    have hpg : InBox (shape g) p := by
      have hb := derivative_in_box f j
      exact ⟨hb.1.trans hpf.1, hb.2.1.trans hpf.2.1, hb.2.2.trans hpf.2.2⟩
    have hp := shape_chamber f
    obtain ⟨C, hC, hrecover⟩ := exists_derivative_chart f helig ht hj
    have hdegree : physicalDegree ≤ 133671 := by decide
    have hbound : SliceBound (toGeneric f) (toGeneric g) C d := by
      intro a b points hpts
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr (by
        rw [Nat.mul_comm]
        exact sparse_bound p h hp (K1_13_7_1.chart_chamber _ _) _ _ _ _
          (toGeneric_fits hpf) (toGeneric_fits hpg) (C.pullback_fits hC a)
          (C.pullback_fits hC b) points (fun y hy => (hpts y hy).1))
    obtain ⟨B, hcover, hsurfaces, hpos, hsum⟩ :=
      surface_sections (toGeneric f) (toGeneric g)
        (fun hz => hf.1.ne_zero (toGeneric_injective (hz.trans (map_zero _).symm)))
        (fun hz => hg0 (toGeneric_injective (hz.trans (map_zero _).symm)))
        (proper_generic f g hf.1 (derivative_proper hf j hj hg0))
        C d hbound Γ s hm.distinct (fun a ha => by
          obtain ⟨hf', hg', hr⟩ := hmarks a ha
          refine ⟨(hm.degree_le_70 ha).trans hdegree, ?_, ?_, hrecover _ hg' hr⟩
          · rw [evalGeneric_toGeneric, hf', map_zero]
          · rw [evalGeneric_toGeneric, hg', map_zero])
    exact (Finset.card_le_card hcover).trans
      ((pieces_surface_capacity B hm hsurfaces hpos).trans (Nat.mul_le_mul_left 4 hsum))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hΓ]

private theorem singular_bound_2282 {w Γ s} (hm : Messages2282 w Γ s) (f : Row 4)
    (hf : SmallFactor f) (helig : FatEligible (shape f))
    (hmarks : ∀ γ ∈ Γ, OnFactor f (extend (s γ)) ∧ ¬ RegularAt f (extend (s γ))) :
    Γ.card ≤ singularPrice (shape f) := by
  classical
  let t := (shape f).t
  have hcover (γ : K) (hγ : γ ∈ Γ) :
      ∃ j, 0 < j ∧ j < t ∧
        atJet ((separant^[j]) f) (extend (s γ)) = 0 ∧
        RegularAt ((separant^[j]) f) (extend (s γ)) :=
    regular_derivative f _ (hf.2.2.1.2.2.trans_lt (by decide : 16 < K1.p))
      (hmarks γ hγ).1 (Classical.not_not.mp (hmarks γ hγ).2)
  by_cases ht : 1 < t
  · let p := (shape f).chamber
    let h := chart (taylorLength + 4) p
    let m := mixed32 p p h h
    let part (j : Fin t) := Γ.filter fun γ =>
      0 < j.val ∧ atJet ((separant^[j.val]) f) (extend (s γ)) = 0 ∧
        RegularAt ((separant^[j.val]) f) (extend (s γ))
    have hall : Γ ⊆ Finset.univ.biUnion part := by
      intro γ hγ
      obtain ⟨j, hj, hjt, hz, hr⟩ := hcover γ hγ
      exact Finset.mem_biUnion.mpr ⟨⟨j, hjt⟩, Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨hγ, hj, hz, hr⟩⟩
    have hpart (j : Fin t) : (part j).card ≤ 4 * (m / 32) := by
      by_cases hj : 0 < j.val
      · have hsub : part j ⊆ Γ := Finset.filter_subset _ _
        apply singular_one_piece (hm.mono hsub) f hf j.val hj helig ht
        intro γ hγ
        have hp := Finset.mem_filter.mp hγ
        exact ⟨(hmarks γ hp.1).1.1, hp.2.2⟩
      · simp [part, hj]
    have hprice : 4 * t * (m / 32) ≤ ceilDiv (4 * t * m) 32 := by
      unfold ceilDiv
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left (4 * t) (Nat.div_mul_le_self m 32)).trans (by omega)
    have hchart : fatChart (shape f) = h := by
      unfold fatChart
      exact ite_eq_right (by omega : t ≠ 1)
    unfold singularPrice
    rw [ite_eq_left ht, hchart]
    change Γ.card ≤ ceilDiv (4 * t * m) 32 + t * (shape f).b ^ 2 + 1
    calc
      Γ.card ≤ (Finset.univ.biUnion part).card := Finset.card_le_card hall
      _ ≤ ∑ j : Fin t, (part j).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin t, 4 * (m / 32) := Finset.sum_le_sum fun j _ => hpart j
      _ = 4 * t * (m / 32) := by simp [Nat.mul_comm, Nat.mul_assoc]
      _ ≤ ceilDiv (4 * t * m) 32 := hprice
      _ ≤ _ := by omega
  · have hempty : Γ = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨γ, hγ⟩
      obtain ⟨j, hj, hjt, _, _⟩ := hcover γ hγ
      omega
    simp [hempty]

end Singular

/-! ### Divisor stratum (`c2`) for `Messages2282` -/

private theorem threefold_capacity_2282 {w Γ s d} (h : Messages2282 w Γ s)
    (hs : ThreefoldSections Γ s d) (hd : 0 < d) : Γ.card ≤ 8 * d := by
  classical
  have hsection (i : I) (hi : ∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i) :
      (Γ.filter (fun γ => (s γ).eval (node i) = w i)).card ≤ 4 * d := by
    obtain ⟨C, hC, hc, hpos, hdeg⟩ := hs (node i) (w i) hi
    have hH := h.mono (Finset.filter_subset (fun γ => (s γ).eval (node i) = w i) Γ)
    exact (Finset.card_le_card hC).trans ((pieces_surface_capacity C hH hc hpos).trans
      (Nat.mul_le_mul_left 4 hdeg))
  have := section_capacity_raw h (4 * d) hsection
  omega

private theorem threefold_pieces_capacity_2282 {w Γ s} (C : Pieces Γ) (h : Messages2282 w Γ s)
    (hc : ThreefoldPieces C s) (hd : ∀ i, 0 < C.degree i) : C.union.card ≤ 8 * C.total := by
  classical
  calc
    _ ≤ ∑ i, (C.piece i).card := Finset.card_biUnion_le
    _ ≤ ∑ i, 8 * C.degree i := Finset.sum_le_sum fun i _ =>
      threefold_capacity_2282 (h.mono (C.subset i)) (hc i) (hd i)
    _ = _ := by simp [Pieces.total, Finset.mul_sum]

private theorem proper_capacity_2282 {w Γ s} {x : Shape} (C : Pieces Γ) (h : Messages2282 w Γ s)
    (hc : C.curves s) (hb : 32 * C.total ≤ Low6969FatCount_2.curveMass32 x)
    (hn : 32 * C.n ≤ Low6969FatCount_2.componentMass32 x) :
    scaleDen * C.union.card ≤ scaleNum *
      (ceilDiv (82414 * Low6969FatCount_2.curveMass32 x) (32 * 46352) +
        ceilDiv (Low6969FatCount_2.componentMass32 x) 32) := by
  have hcap := pieces_curve_capacity_scaled C h hc
  have hceil1 : 82414 * Low6969FatCount_2.curveMass32 x ≤
      (32 * 46352) * ceilDiv (82414 * Low6969FatCount_2.curveMass32 x) (32 * 46352) := by
    unfold ceilDiv
    have hq := Nat.div_add_mod (82414 * Low6969FatCount_2.curveMass32 x + 32 * 46352 - 1) (32 * 46352)
    have hm := Nat.mod_lt (82414 * Low6969FatCount_2.curveMass32 x + 32 * 46352 - 1) (by decide : 0 < 32 * 46352)
    omega
  have hceil2 : Low6969FatCount_2.componentMass32 x ≤
      32 * ceilDiv (Low6969FatCount_2.componentMass32 x) 32 := by
    unfold ceilDiv
    have hq := Nat.div_add_mod (Low6969FatCount_2.componentMass32 x + 32 - 1) 32
    have hm := Nat.mod_lt (Low6969FatCount_2.componentMass32 x + 32 - 1) (by decide : 0 < 32)
    omega
  have h32 : 32 * (scaleDen * C.union.card) ≤
      32 * (scaleNum * (ceilDiv (82414 * Low6969FatCount_2.curveMass32 x) (32 * 46352) +
        ceilDiv (Low6969FatCount_2.componentMass32 x) 32)) := by
    dsimp only [scaleNum]
    calc
      32 * (scaleDen * C.union.card) ≤ 32 * (82433 * (82414 * C.total + 46352 * C.n)) :=
        Nat.mul_le_mul_left 32 hcap
      _ = 82433 * (82414 * (32 * C.total) + 46352 * (32 * C.n)) := by ring
      _ ≤ 82433 * (82414 * Low6969FatCount_2.curveMass32 x +
            46352 * Low6969FatCount_2.componentMass32 x) :=
        Nat.mul_le_mul_left 82433 (Nat.add_le_add (Nat.mul_le_mul_left 82414 hb)
          (Nat.mul_le_mul_left 46352 hn))
      _ ≤ 82433 * ((32 * 46352) * ceilDiv (82414 * Low6969FatCount_2.curveMass32 x) (32 * 46352) +
            46352 * (32 * ceilDiv (Low6969FatCount_2.componentMass32 x) 32)) :=
        Nat.mul_le_mul_left 82433 (Nat.add_le_add hceil1 (Nat.mul_le_mul_left 46352 hceil2))
      _ = 32 * (82433 * 46352 *
            (ceilDiv (82414 * Low6969FatCount_2.curveMass32 x) (32 * 46352) +
              ceilDiv (Low6969FatCount_2.componentMass32 x) 32)) := by ring
  exact Nat.le_of_mul_le_mul_left h32 (by decide : 0 < 32)

private theorem divisor_bound_2282 {w Γ s} (hm : Messages2282 w Γ s) (f : Row 4)
    (hf : SmallFactor f) (helig : FatEligible (shape f))
    (hon : ∀ γ ∈ Γ, OnFactor f (extend (s γ)) ∧ RegularAt f (extend (s γ)))
    (D : Row 3) (hD : D ≠ 0) (hbox : LowerCaps D divisorBox.b divisorBox.j)
    (hDmark : ∀ γ ∈ Γ, atJet D (extend (s γ)) = 0) :
    scaleDen * Γ.card ≤ scaleNum * hypersurfacePrice (shape f) := by
  classical
  have h1 : Low6969FatCount_2.c1 := Low6969FatCount_2_1.proof
  have h2 : Low6969FatCount_2.c2 := Low6969FatCount_2_2.proof
  have h3 : Low6969FatCount_2.c3 :=
    Low6969FatCount_2_3.of_children Low6969FatCount_2_3_1.proof Low6969FatCount_2_3_2.proof
      Low6969FatCount_2_3_3.proof
  obtain ⟨q, hq⟩ := Low6969FatCount_2.reduce f hf D hD hbox
  obtain ⟨T⟩ := Low6969FatCount_2.fat_taylor f hf.2.1
  obtain ⟨A, hA, hcoverA, hcurve, hcomp⟩ :=
    h1 Γ s f D q hf.2.1 hq T hm.distinct (fun γ hγ => hm.degree_le_70 hγ) hon
  obtain ⟨C, F, hC, hF, hposC, hposF, hcoverI, hdegC, hdegF⟩ :=
    h3 Γ s f hf helig T hm.distinct (fun γ hγ => hm.degree_le_70 hγ) hon
  have hcover : Γ ⊆ A.union ∪ (C.union ∪ F.union) := by
    intro γ hγ
    let S := extend (s γ)
    have hfS := (hon γ hγ).1
    have hrS := (hon γ hγ).2
    have hdS : S.natDegree ≤ physicalDegree :=
      Polynomial.natDegree_map_le.trans (hm.degree_le_70 hγ)
    obtain ⟨surface, hZ, hle⟩ := lifted_at_mark hfS hrS (hq.roots S (hDmark γ hγ))
    by_cases hE : toGeneric T.test ∈ surface
    · by_cases hflow : toGeneric (lowerFlow q) ∈ surface
      · have hfZ : toGeneric f ∈ surface := hZ.minimal.le (Ideal.subset_span (by simp))
        have hmem : toGeneric (Low6969FatPad.membershipTest f) ∈ surface :=
          (T.test_iff surface hZ.minimal.isPrime hfZ hZ.regular).mp hE
        have hI : Low6969FatCount_2.IntegratedMark f S :=
          h2 f hf surface hZ.minimal.isPrime (hq.simple surface hZ).1
            hfZ hZ.regular (hq.invariant surface hZ hflow) hmem S hle hrS hdS
        exact Finset.mem_union_right _ (hcoverI γ hγ hI)
      · exact Finset.mem_union_left _ (hcoverA γ hγ ⟨surface, hZ, hle, Or.inr hflow⟩)
    · exact Finset.mem_union_left _ (hcoverA γ hγ ⟨surface, hZ, hle, Or.inl hE⟩)
  have hAcard := proper_capacity_2282 A hm hA hcurve hcomp
  have hCcard := pieces_surface_capacity C hm hC hposC
  have hFcard := threefold_pieces_capacity_2282 F hm hF hposF
  have hsum := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hsumI := Finset.card_union_le C.union F.union
  let p := (shape f).chamber
  let h := divisorChart (shape f)
  have hreserveC : C.union.card ≤ 5 * physicalDegree * p.b * h.b := by
    have ht := Nat.mul_le_mul_left 2 hdegC
    simp only [← Nat.mul_assoc] at ht
    change 4 * C.total ≤ 2 * physicalDegree * p.b * h.b at ht
    refine hCcard.trans (ht.trans ?_)
    gcongr
    decide
  have hreserveF : F.union.card ≤ 20 * p.b * h.b ^ 2 := by
    have ht := Nat.mul_le_mul_left 8 hdegF
    simp only [← Nat.mul_assoc] at ht
    refine hFcard.trans (ht.trans ?_)
    gcongr
    decide
  have hCF : scaleDen * (C.union.card + F.union.card) ≤
      scaleNum * (20 * p.b * h.b ^ 2 + 5 * physicalDegree * p.b * h.b + 1) :=
    scale_le_of_le (by omega)
  change scaleDen * Γ.card ≤ scaleNum *
    (ceilDiv (82414 * Low6969FatCount_2.curveMass32 (shape f)) (32 * 46352) +
      ceilDiv (Low6969FatCount_2.componentMass32 (shape f)) 32 + 20 * p.b * h.b ^ 2 +
      5 * physicalDegree * p.b * h.b + 1)
  have hle : Γ.card ≤ A.union.card + (C.union.card + F.union.card) := by omega
  calc
    scaleDen * Γ.card ≤ scaleDen * (A.union.card + (C.union.card + F.union.card)) :=
      Nat.mul_le_mul_left _ hle
    _ = scaleDen * A.union.card + scaleDen * (C.union.card + F.union.card) := Nat.mul_add ..
    _ ≤ scaleNum * (ceilDiv (82414 * Low6969FatCount_2.curveMass32 (shape f)) (32 * 46352) +
          ceilDiv (Low6969FatCount_2.componentMass32 (shape f)) 32) +
        scaleNum * (20 * p.b * h.b ^ 2 + 5 * physicalDegree * p.b * h.b + 1) :=
      Nat.add_le_add hAcard hCF
    _ = _ := by ring

/-! ### High-curve stratum (`c3`) for `Messages2282` -/

section HighCurveStratum
open K1_13_7_5 (Jets JetPoint Supported ValueChart jetPoint jetPointIdeal
  constantCoeff supported_C jetPoint_injective chart_section eval_chart_section)
open K1_13_7_1 (shape_chamber chart_chamber)
open P0_9_7_3 (choose_linear_cut)

private theorem fat_chamber (p : Shape) : Chamber (fatChart p) := by
  unfold fatChart
  split
  · let j := 3 + taylorLength * (p.chamber.j - 2)
    refine ⟨le_max_right _ _, ?_⟩
    change 3 * min (taylorLength + 1) (j / 3) ≤ j
    have hj := min_le_right (taylorLength + 1) (j / 3)
    omega
  · exact chart_chamber _ _

private theorem fat_top (p : Shape) : 1 ≤ (fatChart p).t := by
  unfold fatChart
  split
  · change 1 ≤ min (taylorLength + 1) ((3 + taylorLength * (p.chamber.j - 2)) / 3)
    exact le_min (by omega) (by omega)
  · let L := taylorLength + 4
    change 1 ≤ min (2 * L * (p.chamber.t - 1) + L + 1)
      ((2 * L * (p.chamber.j - 3) + L + 3) / 3)
    exact le_min (by omega) (by omega)

private theorem choose_section_2282 {w Γ s} (hm : Messages2282 w Γ s) {H : Shape}
    (C : ValueChart H) (hC : ∀ γ ∈ Γ, C.recovers (s γ)) {r : PrimeSpectrum Jets}
    (hr : ∀ γ ∈ Γ, r.asIdeal ≤ jetPointIdeal (jetPoint (extend (s γ)))) :
    ∃ (F : Jets) (selected : Finset JetPoint), Supported H F ∧ F ∉ r.asIdeal ∧
      (∀ y ∈ selected, r.asIdeal ≤ jetPointIdeal y ∧ MvPolynomial.eval y F = 0) ∧
      scaleDen * Γ.card ≤ 82433 * (errors * selected.card + incidenceGap) := by
  classical
  let proper := (univ : Finset I).filter (fun i => ∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i)
  let hits (i : I) := Γ.filter (fun γ => (s γ).eval (node i) = w i)
  by_cases h : proper.Nonempty
  · obtain ⟨i, hi, hmax⟩ := proper.exists_max_image (fun i => (hits i).card) h
    let F : Jets := C.numerator i - MvPolynomial.C (constantCoeff (w i)) * C.denominator
    let toPoint (γ : K) := jetPoint (extend (s γ))
    let selected := (hits i).image toPoint
    have hcard : selected.card = (hits i).card := Finset.card_image_of_injOn (by
      intro a ha b hb hab
      exact hm.distinct (filter_subset _ _ ha) (filter_subset _ _ hb)
        (Polynomial.map_injective embed embed.injective (jetPoint_injective hab)))
    refine ⟨F, selected, chart_section C i (w i), ?_, ?_, ?_⟩
    · intro hF
      obtain ⟨γ, hγ, hne⟩ := (mem_filter.mp hi).2
      exact hne ((eval_chart_section (hC γ hγ) i (w i)).mp (RingHom.mem_ker.mp (hr γ hγ hF)))
    · intro y hy
      obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hy
      exact ⟨hr γ (mem_filter.mp hγ).1,
        (eval_chart_section (hC γ (mem_filter.mp hγ).1) i (w i)).mpr (mem_filter.mp hγ).2⟩
    · rw [hcard]
      exact section_capacity_scaled hm _ (fun j hj => hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩))
  · refine ⟨1, ∅, ?_, r.isPrime.one_notMem, by simp, ?_⟩
    · simpa only [map_one] using supported_C H 1
    · have h0 := section_capacity_scaled hm 0 (fun i hi =>
        (h ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩).elim)
      exact h0.trans (by decide : 82433 * (82414 * 0 + 46352) ≤
        82433 * (errors * (∅ : Finset JetPoint).card + incidenceGap))

private theorem high_curve_bound_2282 {w Γ s} (hm : Messages2282 w Γ s) (f : Row 4)
    (hf : SmallFactor f) (_helig : FatEligible (shape f))
    (hOn : ∀ γ ∈ Γ, OnFactor f (extend (s γ)) ∧ RegularAt f (extend (s γ)))
    (P Q : Row 3) (_hpq : ProperLowerPair P Q)
    (hbP : LowerCaps P resultantBox.b resultantBox.j)
    (hbQ : LowerCaps Q resultantBox.b resultantBox.j)
    (hHigh : ∀ γ ∈ Γ, HighCurve P Q (lowerPoint (extend (s γ)))) :
    scaleDen * Γ.card ≤ scaleNum * highCurvePrice (shape f) := by
  classical
  have hlift (γ : K) (hγ : γ ∈ Γ) :=
    Low6969FatCount_3.lift_curve f P Q (extend (s γ)) (hOn γ hγ).1 (hHigh γ hγ)
  choose lift hLift hPoint using hlift
  let R := Γ.attach.image (fun γ : {a // a ∈ Γ} => lift γ.val γ.property)
  let piece (r : PrimeSpectrum Jets) := Γ.filter (fun γ =>
    r.asIdeal ≤ jetPointIdeal (jetPoint (extend (s γ))))
  have hR (r : PrimeSpectrum Jets) (hr : r ∈ R) :
      Low6969FatCount_3.LiftedCurve f P Q r ∧
        ∃ γ ∈ Γ, r.asIdeal < jetPointIdeal (jetPoint (extend (s γ))) := by
    obtain ⟨γ, _, rfl⟩ := mem_image.mp hr
    exact ⟨hLift γ.val γ.property, γ.val, γ.property, hPoint γ.val γ.property⟩
  have hcover : Γ.card ≤ ∑ r ∈ R, (piece r).card := by
    refine (card_le_card (t := R.biUnion piece) ?_).trans card_biUnion_le
    intro γ hγ
    exact mem_biUnion.mpr ⟨lift γ hγ, mem_image.mpr ⟨Subtype.mk γ hγ, mem_attach _ _, rfl⟩,
      mem_filter.mpr ⟨hγ, (hPoint γ hγ).le⟩⟩
  obtain ⟨C, hC⟩ := Low6969FatCount_3.regular_chart f hf
  have hsections (r : PrimeSpectrum Jets) :
      ∃ (F : Jets) (selected : Finset JetPoint), Supported (fatChart (shape f)) F ∧ F ∉ r.asIdeal ∧
        (∀ y ∈ selected, r.asIdeal ≤ jetPointIdeal y ∧ MvPolynomial.eval y F = 0) ∧
        scaleDen * (piece r).card ≤ 82433 * (errors * selected.card + incidenceGap) :=
    choose_section_2282 (hm.mono (filter_subset _ _)) C
      (fun γ hγ => hC (s γ) (hm.degree_le_70 (mem_filter.mp hγ).1)
        (hOn γ (mem_filter.mp hγ).1).1 (hOn γ (mem_filter.mp hγ).1).2)
      (fun _ hγ => (mem_filter.mp hγ).2)
  choose cut selected hCut hProper hY hFee using hsections
  have hDegree := Low6969FatCount_3.sparse_sections f P Q hbP hbQ R (fun r hr => (hR r hr).1)
    (fatChart (shape f)) ⟨fat_chamber (shape f), fat_top (shape f)⟩
    cut selected (fun r _ => ⟨hCut r, hProper r, hY r⟩)
  have hlinear (r : PrimeSpectrum Jets) : ∃ (F : Jets) (singlePoint : Finset JetPoint),
      (r ∈ R → Supported (shape f).chamber F ∧ F ∉ r.asIdeal ∧
        ∀ y ∈ singlePoint, r.asIdeal ≤ jetPointIdeal y ∧ MvPolynomial.eval y F = 0) ∧
      (r ∈ R → singlePoint.card = 1) := by
    by_cases hr : r ∈ R
    · obtain ⟨γ, _, hpoint⟩ := (hR r hr).2
      obtain ⟨F, hF, hproper, hmem, hzero⟩ := choose_linear_cut hf.2.1 hpoint
      exact ⟨F, {jetPoint (extend (s γ))}, fun _ => ⟨hF, hproper, by simpa using And.intro hmem hzero⟩,
        fun _ => by simp⟩
    · exact ⟨0, ∅, fun h => (hr h).elim, fun h => (hr h).elim⟩
  choose linear singlePoint hLinear hOne using hlinear
  have hCount := Low6969FatCount_3.sparse_sections f P Q hbP hbQ R (fun r hr => (hR r hr).1)
    (shape f).chamber ⟨shape_chamber f, hf.2.1⟩ linear singlePoint hLinear
  rw [sum_congr rfl hOne, sum_const, smul_eq_mul, Nat.mul_one] at hCount
  have hsum : scaleDen * Γ.card ≤
      82433 * (errors * (∑ r ∈ R, (selected r).card) + incidenceGap * R.card) := calc
    scaleDen * Γ.card ≤ scaleDen * (∑ r ∈ R, (piece r).card) := Nat.mul_le_mul_left _ hcover
    _ = ∑ r ∈ R, scaleDen * (piece r).card := mul_sum ..
    _ ≤ ∑ r ∈ R, 82433 * (errors * (selected r).card + incidenceGap) := sum_le_sum fun r _ => hFee r
    _ = 82433 * ∑ r ∈ R, (errors * (selected r).card + incidenceGap) := (mul_sum ..).symm
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, Nat.mul_comm R.card]
  have hmul : (32 * curveLength) * (scaleDen * Γ.card) ≤
      82433 * (errors * mixed32 (shape f).chamber resultantBox resultantBox (fatChart (shape f)) +
        incidenceGap * mixed32 (shape f).chamber resultantBox resultantBox (shape f).chamber) := by
    calc
      (32 * curveLength) * (scaleDen * Γ.card)
          ≤ (32 * curveLength) * (82433 * (errors * (∑ r ∈ R, (selected r).card) + incidenceGap * R.card)) :=
        Nat.mul_le_mul_left _ hsum
      _ = 82433 * (errors * (32 * curveLength * ∑ r ∈ R, (selected r).card) +
            incidenceGap * (32 * curveLength * R.card)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 82433 (Nat.add_le_add (Nat.mul_le_mul_left _ hDegree)
          (Nat.mul_le_mul_left _ hCount))
  change scaleDen * Γ.card ≤ scaleNum * ceilDiv
    (errors * mixed32 (shape f).chamber resultantBox resultantBox (fatChart (shape f)) +
      incidenceGap * mixed32 (shape f).chamber resultantBox resultantBox (shape f).chamber)
    (32 * incidenceGap * curveLength)
  rw [Nat.mul_right_comm 32 incidenceGap curveLength]
  exact scale_ceilDiv (by decide : 0 < 32 * curveLength) hmul

end HighCurveStratum

/-! ### Complete fat-factor pricing theorem for `Messages2282` -/

theorem fat_price_2282 {w Γ s} (hmsg : Messages2282 w Γ s) (f : Row 4) (hf : SmallFactor f)
    (hon : ∀ γ ∈ Γ, OnFactor f (extend (s γ))) (helig : FatEligible (shape f))
    (E : FatEquations) (hE : ∀ γ ∈ Γ, Holds E (extend (s γ))) :
    scaleDen * Γ.card ≤ scaleNum * fatPrice (shape f) := by
  classical
  obtain ⟨D, P, Q, hD, hDb, hPb, hQb, hpq, hres⟩ := buy_divisors E
  obtain ⟨R, hRb, hstrata⟩ := residual_strata P Q hpq hPb hQb
  let S : K → Polynomial Geom := fun γ => extend (s γ)
  let singular := Γ.filter (fun γ => ¬ RegularAt f (S γ))
  let divisors := Γ.filter (fun γ => RegularAt f (S γ) ∧ atJet D (S γ) = 0)
  let curves := Γ.filter (fun γ => RegularAt f (S γ) ∧ HighCurve P Q (lowerPoint (S γ)))
  let isolated := Γ.filter (fun γ => IsolatedFat P Q R (lowerPoint (S γ)))
  have hsingular : scaleDen * singular.card ≤ scaleNum * singularPrice (shape f) :=
    scale_le_of_le (singular_bound_2282 (hmsg.mono (Finset.filter_subset _ _)) f hf helig
      (fun γ hγ => ⟨hon γ (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩))
  have hdivisors : scaleDen * divisors.card ≤ scaleNum * hypersurfacePrice (shape f) :=
    divisor_bound_2282 (hmsg.mono (Finset.filter_subset _ _)) f hf helig
      (fun γ hγ => ⟨hon γ (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2.1⟩)
      D hD hDb (fun _ hγ => (Finset.mem_filter.mp hγ).2.2)
  have hcurves : scaleDen * curves.card ≤ scaleNum * highCurvePrice (shape f) :=
    high_curve_bound_2282 (hmsg.mono (Finset.filter_subset _ _)) f hf helig
      (fun γ hγ => ⟨hon γ (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2.1⟩)
      P Q hpq hPb hQb (fun _ hγ => (Finset.mem_filter.mp hγ).2.2)
  have hisolated : scaleDen * isolated.card ≤ scaleNum * isolatedPrice := by
    apply scale_le_of_le
    let points := isolated.image (fun γ => lowerPoint (S γ))
    have hinj : Set.InjOn (fun γ => lowerPoint (S γ)) (isolated : Set K) := by
      intro a ha b hb hab
      exact hmsg.distinct (Finset.filter_subset _ _ ha) (Finset.filter_subset _ _ hb)
        (Polynomial.map_injective embed embed.injective (lowerPoint_injective hab))
    have hcard : points.card = isolated.card := Finset.card_image_of_injOn hinj
    rw [← hcard]
    apply isolated_bound P Q R hPb hQb hRb points
    intro y hy
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hγ).2
  have hcover : Γ ⊆ divisors ∪ singular ∪ curves ∪ isolated := by
    intro γ hγ
    by_cases hr : RegularAt f (S γ)
    · rcases hres (S γ) (hE γ hγ) with hd | ⟨hp, hq⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hr, hd⟩)))
      · rcases hstrata (S γ) hp hq with hc | hi
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hγ, hr, hc⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, hi⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, hr⟩)))
  have hcard : Γ.card ≤ divisors.card + singular.card + curves.card + isolated.card :=
    (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  rw [fat_price_sum]
  calc
    scaleDen * Γ.card ≤ scaleDen * (divisors.card + singular.card + curves.card + isolated.card) :=
      Nat.mul_le_mul_left _ hcard
    _ = scaleDen * divisors.card + scaleDen * singular.card + scaleDen * curves.card +
        scaleDen * isolated.card := by ring
    _ ≤ scaleNum * hypersurfacePrice (shape f) + scaleNum * singularPrice (shape f) +
        scaleNum * highCurvePrice (shape f) + scaleNum * isolatedPrice :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hdivisors hsingular) hcurves) hisolated
    _ = _ := by ring

end
end Koala6972.Low2282Fat
