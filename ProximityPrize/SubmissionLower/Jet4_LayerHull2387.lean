import ProximityPrize.SubmissionLower.Narrow6980
import ProximityPrize.SubmissionLower.Narrow6980Seed
import ProximityPrize.SubmissionLower.Seed6981Fee6789
import ProximityPrize.SubmissionLower.Seed6981Fee6820
import ProximityPrize.SubmissionLower.Seed6981Physical
import ProximityPrize.SubmissionLower.Jet4_Defs
import ProximityPrize.SubmissionLower.Seed6981Height
import ProximityPrize.SubmissionLower.Layer6971Tropical

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-!
# Contact at the reduced seed degree for heights through 2363

The first bank uses degree 16800. The second bank uses degree 28800.
The resultant order is 13372.
-/

namespace Koala6978.Jet4.Case2C

/-! ### Section 1: 6-Slope Tropical Resultant Hull (`3h = 7089`, `step = 48573`, order `13,370`) -/

section Hull2387
open Polynomial
open Koala6971.DiscreteResultant (slopeValue sum_trim determinant)
open scoped BigOperators

private def hf78 (i : ℕ) := slopeValue 7089 48573 3467428 i
private def hg78 (i : ℕ) := slopeValue 7089 48573 1326875 i
private def boosted : List ℕ := [0, 1, 2, 5, 12, 46, 553, 601, 649, 656, 663, 670, 677]
private def hrow78 (i : ℕ) := slopeValue 7089 48573 4794303 i + if i ∈ boosted then 1 else 0
private def validRow (k : ℕ) : Bool :=
  (List.range (k+1)).all fun i => Nat.ble (hrow78 k) (hf78 i + hg78 (k-i))
private theorem row_0 : validRow 0 = true := by decide +kernel
private theorem row_1 : validRow 1 = true := by decide +kernel
private theorem row_2 : validRow 2 = true := by decide +kernel
private theorem row_5 : validRow 5 = true := by decide +kernel
private theorem row_12 : validRow 12 = true := by decide +kernel
private theorem row_46 : validRow 46 = true := by decide +kernel
private theorem row_553 : validRow 553 = true := by decide +kernel
private theorem row_601 : validRow 601 = true := by decide +kernel
private theorem row_649 : validRow 649 = true := by decide +kernel
private theorem row_656 : validRow 656 = true := by decide +kernel
private theorem row_663 : validRow 663 = true := by decide +kernel
private theorem row_670 : validRow 670 = true := by decide +kernel
private theorem row_677 : validRow 677 = true := by decide +kernel

private theorem hrow78_le (i j : ℕ) : hrow78 (i+j) ≤ hf78 i + hg78 j := by
  by_cases h : i+j ∈ boosted
  · have v : validRow (i+j) = true := by
      simp only [boosted, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with e | e | e | e | e | e | e | e | e | e | e | e | e
      · rw [e]; exact row_0
      · rw [e]; exact row_1
      · rw [e]; exact row_2
      · rw [e]; exact row_5
      · rw [e]; exact row_12
      · rw [e]; exact row_46
      · rw [e]; exact row_553
      · rw [e]; exact row_601
      · rw [e]; exact row_649
      · rw [e]; exact row_656
      · rw [e]; exact row_663
      · rw [e]; exact row_670
      · rw [e]; exact row_677
    unfold validRow at v
    have q := List.all_eq_true.mp v i (List.mem_range.mpr (by omega))
    simpa only [Nat.ble_eq, Nat.add_sub_cancel_left] using q
  · unfold hrow78
    rw [if_neg h, Nat.add_zero]
    unfold hf78 hg78 slopeValue
    omega
private theorem hrow78_zero (i : ℕ) (hi : 678 ≤ i) : hrow78 i = 0 := by
  have hn : i ∉ boosted := by
    simp only [boosted, List.mem_cons, List.not_mem_nil, or_false]
    omega
  unfold hrow78
  rw [if_neg hn, Nat.add_zero]
  unfold slopeValue
  omega

private theorem hf78_sum : (∑ i : Fin 16800, hf78 i.val) = 17741 :=
  sum_trim _ _ 490 _ (by decide) (by intro i hi; unfold hf78 slopeValue; omega) (by decide)

private theorem hg78_sum : (∑ i : Fin 28800, hg78 i.val) = 2665 :=
  sum_trim _ _ 188 _ (by decide) (by intro i hi; unfold hg78 slopeValue; omega) (by decide)

private theorem hrow78_sum : (∑ i : Fin (16800 + 28800), hrow78 i.val) = 33779 :=
  sum_trim _ _ 678 _ (by decide) hrow78_zero (by decide +kernel)

private def hcol78 {m n : ℕ} (j : Fin (m + n)) : ℕ :=
  j.addCases (fun i : Fin m => hf78 i) (fun i : Fin n => hg78 i)

private theorem resultant_order_2387_gen {R : Type*} [CommRing R]
    (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 7089 * i + 48573 * l < 3467428 → (F.coeff i).coeff l = 0)
    (hG : ∀ i l : ℕ, 7089 * i + 48573 * l < 1326875 → (G.coeff i).coeff l = 0) :
    (Polynomial.X : Polynomial R) ^ 13372 ∣ Polynomial.resultant F G 16800 28800 := by
  have hf : ∀ i, (Polynomial.X : Polynomial R) ^ (hf78 i) ∣ F.coeff i := by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    unfold hf78 slopeValue at hl
    omega
  have hg : ∀ i, (Polynomial.X : Polynomial R) ^ (hg78 i) ∣ G.coeff i := by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    unfold hg78 slopeValue at hl
    omega
  unfold Polynomial.resultant
  apply determinant _ (fun i => hrow78 i.val) (hcol78 (m := 16800) (n := 28800))
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, hcol78, Fin.addCases_left, Set.mem_Icc]
      split_ifs with h
      · have hr := hrow78_le j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show hrow78 i.val - hf78 j.val ≤ hg78 (i.val - j.val) by omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, hcol78, Fin.addCases_right, Set.mem_Icc]
      split_ifs with h
      · have hr := hrow78_le (i.val - j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show hrow78 i.val - hg78 j.val ≤ hf78 (i.val - j.val) by omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add, hrow78_sum]
    simp only [hcol78, Fin.addCases_left, Fin.addCases_right, hf78_sum, hg78_sum]
    decide

end Hull2387

/-! ### Section 2: `Layer6971` Bank Ranks at `h ≤ 2,363` -/

section Banks2387
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
open Koala6971.TrimBank

private theorem firstLayer2387 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (hh : P.H.natDegree ≤ 2363) :
    NarrowFirst6980.HasRank27 w P L (Bank.first).box 894597572 1 := by
  let h := P.H.natDegree
  let loss := 895338645 + 3050 * h - 894597572
  have room : loss ≤ P0_9_4_1.rawBase .first + 2300 * h := by
    change 895338645 + 3050 * h - 894597572 ≤ 5497627 + 2300 * h
    omega
  let W : Window .first h := ⟨loss, 16800, by decide, room⟩
  have rwBase : P0_9_4_1.rawBase .first + 2300 * h - W.loss = 4756554 - 750 * h := by
    change 5497627 + 2300 * h - (895338645 + 3050 * h - 894597572) = _
    omega
  apply layer_physical18000 .first w P L W 3050 894597572 1 (by decide) (by decide) (by dsimp [W]; decide)
  · change 895338645 + 9089 * h - (895338645 + 3050 * h - 894597572) ≤ 894597572 + 6039 * h
    omega
  · change 1 + 262144 * ((16800 + 1) * 10697571688375) + h * Koala6971.LayerCard.cost (Bank.first).box 3050 16800 ≤
      (16800 + 1) * moment 6789 (P0_9_4_1.rawBase .first + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase, seedFee6789, affine6789]
    change h ≤ 2363 at hh
    omega

private theorem secondLayer2387 {Γ s} (w : I → K) (P : PoleData Γ s) (L : ResidueChart P)
    (hh : P.H.natDegree ≤ 2363) :
    Seed6981Fat.HasRank27 w P L (Bank.second).box 896738125 581867584485644015626 := by
  let h := P.H.natDegree
  let loss := 898315006 + 2490 * h - 896738125
  have room : loss ≤ P0_9_4_1.rawBase .second + 2300 * h := by
    change 898315006 + 2490 * h - 896738125 ≤ 4410787 + 2300 * h
    omega
  let W : Window .second h := ⟨loss, 28800, by decide, room⟩
  have rwBase : P0_9_4_1.rawBase .second + 2300 * h - W.loss = 2833906 - 190 * h := by
    change 4410787 + 2300 * h - (898315006 + 2490 * h - 896738125) = _
    omega
  apply layer_physical28800 .second w P L W 2490 896738125 581867584485644015626
    (by decide) (by decide) (by dsimp [W]; decide)
  · change 898315006 + 9120 * h - (898315006 + 2490 * h - 896738125) ≤ 896738125 + 6630 * h
    omega
  · change 581867584485644015626 + 262144 * ((28800 + 1) * 10697783317215) +
        h * Koala6971.LayerCard.cost (Bank.second).box 2490 28800 ≤
      (28800 + 1) * moment 6820 (P0_9_4_1.rawBase .second + 2300 * h - W.loss) 1 (131071 + h) 0
    rw [rwBase, seedFee6820, affine6820]
    change h ≤ 2363 at hh
    omega

private def cfg2387 : Koala6971.HeightFactors.Profile :=
  ⟨2363, 896738125, 581867584485644015626,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end
end Banks2387

/-! ### Section 3: Exact `step = 48573` Contact, Elimination, and Resultant Pipeline -/

section ContactElimRay78
noncomputable section
open Polynomial Finset
open K1 K1_13 K1_13_4_3 K1_13_4_5 Low6969Fat
open K1_13_4 hiding firstOrder secondOrder firstCut secondCut mixedWeight Necessary MixedOrder PairOrders CommonPair toGeneric
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines translate_map clear_denominators)
open P3_6_4 (moving_lower total_prod index_prod eval_prod_factor_ne_zero eval_cleared order_cleared resultant_taylor_formal)
open Koala6971.HeightContact (seed_motion)
open FrobeniusLocator ProximityPrize.Benchmark
open scoped BigOperators

private def weightAt78 (cap : ℕ) (a : SeedVar →₀ ℕ) : ℕ :=
  (3 * cap) * a none + 48573 * a.some.degree

private theorem weightAt78_add (cap : ℕ) (a b : SeedVar →₀ ℕ) :
    weightAt78 cap (a + b) = weightAt78 cap a + weightAt78 cap b := by
  have hd : (a + b).some.degree = a.some.degree + b.some.degree := by
    change ((a + b).some.sum fun _ n => n) = (a.some.sum fun _ n => n) + (b.some.sum fun _ n => n)
    have hs : (a + b).some = a.some + b.some := by ext i; rfl
    rw [hs, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  unfold weightAt78
  rw [Finsupp.add_apply, hd, Nat.mul_add, Nat.mul_add]
  omega

private theorem weightAt78_le_71 (cap : ℕ) (a : SeedVar →₀ ℕ) :
    weightAt78 cap a ≤ Koala6971.HeightContact.weightAt cap a := by
  change (3 * cap) * a none + 48573 * a.some.degree ≤ (3 * cap) * a none + 48651 * a.some.degree
  omega

private def OrderAtHeight78 (cap : ℕ) (F : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) (d : ℕ) : Prop :=
  ∀ a ∈ (K1_13_4.translate (atPoint z y) F).support, d ≤ weightAt78 cap a

private theorem orderAtHeight78_iff_coeff {cap d : ℕ} {F : GenericRow} {z : GenericX}
    {y : Fin 3 → GenericX} :
    OrderAtHeight78 cap F z y d ↔
      ∀ a, weightAt78 cap a < d → (K1_13_4.translate (atPoint z y) F).coeff a = 0 := by
  constructor
  · intro h a ha
    by_contra hne
    exact (Nat.not_lt_of_ge (h a (MvPolynomial.mem_support_iff.mpr hne))) ha
  · intro h a ha
    by_contra! hlt
    exact (MvPolynomial.mem_support_iff.mp ha) (h a hlt)

private theorem mixedHasse_order78 {cap d : ℕ} {F : PhysicalRow} {z : GenericX}
    {y : Fin 3 → GenericX} (a : SeedVar →₀ ℕ)
    (hF : OrderAtHeight78 cap (K1_13_4.toGeneric F) z y (d + weightAt78 cap a)) :
    OrderAtHeight78 cap (K1_13_4.toGeneric (mixedHasse a F)) z y d := by
  apply orderAtHeight78_iff_coeff.mpr
  intro b hb
  have hlt : weightAt78 cap (a + b) < d + weightAt78 cap a := by rw [weightAt78_add]; omega
  have hz := orderAtHeight78_iff_coeff.mp hF _ hlt
  rw [← partial_eq_mixedHasse, K1_13_4.toGeneric, map_partial, translate_partial]
  exact coeff_partial_eq_zero _ _ _ hz

private def Bounded78L (F : Polynomial (Polynomial Geom)) (b : ℕ) : Prop :=
  ∀ j, (F.coeff j).natDegree ≤ b + 48573 * j

private theorem bounded78L_mul {F G : Polynomial (Polynomial Geom)} {a b : ℕ}
    (hF : Bounded78L F a) (hG : Bounded78L G b) : Bounded78L (F * G) (a + b) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro ij hij
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
  rw [← hsum, Nat.mul_add]
  omega

private theorem bounded78L_C (f : Polynomial Geom) {a : ℕ} (hf : f.natDegree ≤ a) :
    Bounded78L (Polynomial.C f) a := by
  intro j
  by_cases h : j = 0
  · simpa [h] using hf
  · simp [Polynomial.coeff_C, h]

private theorem bounded78L_prod {ι : Type*} (A : Finset ι)
    (f : ι → Polynomial (Polynomial Geom)) (b : ι → ℕ) (hf : ∀ i ∈ A, Bounded78L (f i) (b i)) :
    Bounded78L (∏ i ∈ A, f i) (∑ i ∈ A, b i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using bounded78L_C (1 : Polynomial Geom) (a := 0) (by simp)
  | insert i A hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact bounded78L_mul (hf i (Finset.mem_insert_self _ _))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem bounded78L_pow {f : Polynomial (Polynomial Geom)} {b : ℕ}
    (hf : Bounded78L f b) (n : ℕ) : Bounded78L (f ^ n) (b * n) := by
  induction n with
  | zero => simpa using bounded78L_C (1 : Polynomial Geom) (a := 0) (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact bounded78L_mul ih hf

private theorem line_degree_78L (Q : Row 3) (T U : Polynomial Geom) (t : ℕ)
    (hQ : RawCut t Q) (hT : T.natDegree ≤ 131071) (hU : U.natDegree ≤ 179644)
    (j : ℕ) : ((line Q T U).coeff j).natDegree ≤ t + 48573 * j := by
  let b (i : Fin 3) : ℕ := 131071 - i.val
  let F (i : Fin 3) : Polynomial (Polynomial Geom) :=
    Polynomial.C (K1_13.jet T i) + Polynomial.C (K1_13.jet U i) * Polynomial.X
  have hF (i : Fin 3) : Bounded78L (F i) (b i) := by
    intro k
    have ht : (K1_13.jet T i).natDegree ≤ b i :=
      (natDegree_hasseDeriv_le T i.val).trans (Nat.sub_le_sub_right hT _)
    have hu : (K1_13.jet U i).natDegree ≤ b i + 48573 := by
      refine (natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
      have hi := i.isLt
      change 179644 - i.val ≤ (131071 - i.val) + 48573
      omega
    change ((F i).coeff k).natDegree ≤ b i + 48573 * k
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
  have hterm := bounded78L_mul (bounded78L_C (Q.coeff a) le_rfl)
    (bounded78L_prod a.support (fun i => F i ^ a i) (fun i => b i * a i)
      (fun i _ => bounded78L_pow (hF i) (a i))) j
  exact hterm.trans (Nat.add_le_add_right (hQ a ha) _)

private theorem raw_locator_order_78L (w : I → K) (H res T : Polynomial Geom) (t k : ℕ) (Q : Row 3)
    (hT : T.natDegree ≤ 131071)
    (hhits : ∃ A : Finset I, 179613 ≤ A.card ∧
      ∀ i ∈ A, (H * T + res).eval (embed (node i)) = embed (w i))
    (hc : RawContact 5000 w H res Q) (hQ : RawCut t Q)
    (hcut : t + 48573 * k < 5000 * 179613) :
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
    have hU : U.natDegree ≤ 179644 :=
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
      exact (line_degree_78L Q T U t hQ hT hU j).trans_lt (by omega)
  intro a
  rw [translate_map]
  intro ha
  exact ho a (MvPolynomial.support_map_subset _ _ ha)

private theorem source_order_78L {cap : ℕ} {w Γ s}
    (hw : ∀ γ ∈ Γ, ∃ T : Finset I, 179613 ≤ T.card ∧ ∀ i ∈ T, (s γ).eval (node i) = w i)
    (P : PoleData Γ s) (L : ResidueChart P)
    {box t F} (hF : Source w P L box t F) {γ} (hγ : γ ∈ Γ)
    (hh : P.H.natDegree ≤ cap) {d : ℕ} (hd : t + d ≤ 5000 * 179613) :
    OrderAtHeight78 cap (K1_13_4.toGeneric F) (inclConst (P.z γ)) (trajectory (extend (s γ))) d := by
  set z := inclConst (P.z γ)
  set y := trajectory (extend (s γ))
  apply orderAtHeight78_iff_coeff.mpr
  intro m hm
  let a : SeedVar →₀ ℕ := Finsupp.single none (m none)
  let b : SeedVar →₀ ℕ := m.some.optionElim 0
  have hab : a + b = m := by
    ext i; cases i <;> simp [a, b]
  have hdis : ∀ i, i ∉ a.support ∨ i ∉ b.support := by
    intro i; cases i <;> simp [a, b, Finsupp.mem_support_iff]
  have hlt : t + (3 * cap) * m none + 48573 * m.some.degree < 5000 * 179613 := by
    change (3 * cap) * m none + 48573 * m.some.degree < d at hm
    omega
  have hD := seed_motion w P L hh box t F hF (m none)
  let res := residueAt L.numerator L.denominator (P.z γ)
  obtain ⟨Q, hQ, hrestore⟩ := K1_13_4_3_2.proof w Γ s P L _ _ _ hD γ hγ
  obtain ⟨T, hT, hST⟩ := L.quotient γ hγ
  change extend (s γ) = P.H * T + res at hST
  obtain ⟨A, hA, hhits⟩ := hw γ hγ
  have hhit : ∃ B : Finset I, 179613 ≤ B.card ∧
      ∀ i ∈ B, (P.H * T + res).eval (embed (node i)) = embed (w i) := by
    refine ⟨A, hA, fun i hi => ?_⟩
    rw [← hST, extend, Polynomial.eval_map, Polynomial.eval₂_at_apply, hhits i hi]
  have hcontact := rawContact_of_restore 5000 w P.H res (P.z γ) (box.b + box.j) _ Q
    P.nodes hD.2.2.1 hrestore
  have ho_raw := raw_locator_order_78L w P.H res T _ m.some.degree Q hT hhit hcontact hQ hlt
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

private theorem filtered_order_78L {cap cut d : ℕ} {w Γ s}
    (hw : ∀ γ ∈ Γ, ∃ T : Finset I, 179613 ≤ T.card ∧ ∀ i ∈ T, (s γ).eval (node i) = w i)
    (P : PoleData Γ s) (L : ResidueChart P) (hh : P.H.natDegree ≤ cap)
    (bound : cut + d ≤ 5000 * 179613) (G : PhysicalRow)
    (hG : G ∈ Koala6971.HeightContact.filteredRows w P L cap cut) {γ} (hγ : γ ∈ Γ) :
    OrderAtHeight78 cap (K1_13_4.toGeneric G) (inclConst (P.z γ)) (trajectory (extend (s γ))) d := by
  let z := inclConst (P.z γ)
  let y := trajectory (extend (s γ))
  change G ∈ Submodule.span Geom _ at hG
  induction hG using Submodule.span_induction with
  | mem Q hQ =>
      obtain ⟨t, F, a, hF, ht, rfl⟩ := hQ
      apply mixedHasse_order78
      apply source_order_78L hw P L hF.1 hγ hh
      have hle := weightAt78_le_71 cap a
      change t + Koala6971.HeightContact.weightAt cap a ≤ cut at ht
      omega
  | zero =>
    exact orderAtHeight78_iff_coeff.mpr (fun _ _ => by simp [K1_13_4.toGeneric])
  | add Q R _ _ hQ hR =>
    exact orderAtHeight78_iff_coeff.mpr (fun a ha => by
      simp only [K1_13_4.toGeneric, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact (congrArg₂ (· + ·)
        (orderAtHeight78_iff_coeff.mp hQ a ha) (orderAtHeight78_iff_coeff.mp hR a ha)).trans (add_zero 0))
  | smul c Q _ hQ =>
    apply orderAtHeight78_iff_coeff.mpr
    intro a ha
    have hsmul : c • Q = MvPolynomial.C (Polynomial.C c) * Q := by
      rw [Algebra.smul_def]; rfl
    rw [hsmul]
    simp only [K1_13_4.toGeneric, map_mul, MvPolynomial.map_C, K1_13_4.translate, MvPolynomial.eval₂Hom_C,
      MvPolynomial.coeff_C_mul]
    exact mul_eq_zero.mpr (Or.inr (orderAtHeight78_iff_coeff.mp hQ a ha))

private theorem mixedWeight78_pos {cap : ℕ} (positive : 0 < 3 * cap) {a : SeedVar →₀ ℕ} (ha : a ≠ 0) :
    0 < weightAt78 cap a := by
  by_contra! h
  change (3 * cap) * a none + 48573 * a.some.degree ≤ 0 at h
  have hn : a none = 0 := by
    by_contra hn
    have := Nat.mul_pos positive (Nat.pos_of_ne_zero hn)
    omega
  have hd : a.some.degree = 0 := by omega
  have hs := (Finsupp.degree_eq_zero_iff _).mp hd
  apply ha
  ext i
  cases i with
  | none => simpa using hn
  | some i => simpa using DFunLike.congr_fun hs i

private theorem order78_cancel_coeff {cap : ℕ} (positive : 0 < 3 * cap) (A B : GenericRow) (d : ℕ)
    (hA : A.coeff 0 ≠ 0) (hAB : ∀ a, weightAt78 cap a < d → (A * B).coeff a = 0) :
    ∀ a, weightAt78 cap a < d → B.coeff a = 0 := by
  classical
  suffices h : ∀ n a, weightAt78 cap a = n → n < d → B.coeff a = 0 from fun a ha => h _ a rfl ha
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha hd
    have hab := hAB a (ha.symm ▸ hd)
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single_of_mem (0, a) (by simp)] at hab
    · exact (mul_eq_zero.mp hab).resolve_left hA
    · intro b hb hbne
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
      have hb₁ : b.1 ≠ 0 := by
        intro hz; apply hbne; exact Prod.ext hz (by simpa [hz] using hs)
      have hw := weightAt78_add cap b.1 b.2
      rw [hs, ha] at hw
      have hpos := mixedWeight78_pos positive hb₁
      rw [ih (weightAt78 cap b.2) (by omega) b.2 rfl (by omega), mul_zero]

private theorem translated_const78 (F : GenericRow) (z : GenericX) (y : Fin 3 → GenericX) :
    (K1_13_4.translate (atPoint z y) F).coeff 0 = MvPolynomial.eval (atPoint z y) F := by
  let e : GenericRow →+* GenericX := MvPolynomial.eval (fun _ => 0)
  have he : e.comp (K1_13_4.translate (atPoint z y)) = MvPolynomial.eval (atPoint z y) := by
    apply MvPolynomial.ringHom_ext
    · intro x; simp [e, K1_13_4.translate]
    · intro i; simp [e, K1_13_4.translate]
  rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero']
  exact DFunLike.congr_fun he F

private theorem mixedOrder78_cancel {cap : ℕ} (positive : 0 < 3 * cap) (A B : GenericRow)
    (z : GenericX) (y : Fin 3 → GenericX) (d : ℕ)
    (hA : MvPolynomial.eval (atPoint z y) A ≠ 0) (h : OrderAtHeight78 cap (A * B) z y d) :
    OrderAtHeight78 cap B z y d := by
  intro a ha
  by_contra! hlt
  refine (MvPolynomial.mem_support_iff.mp ha) (order78_cancel_coeff positive
    (K1_13_4.translate (atPoint z y) A) (K1_13_4.translate (atPoint z y) B) d ?_ ?_ a hlt)
  · rwa [translated_const78]
  · intro b hb
    rw [← map_mul]
    by_contra hne
    exact (Nat.not_lt_of_ge (h b (MvPolynomial.mem_support_iff.mpr hne))) hb

private theorem eliminate_common_78 {cap first second : ℕ} (positive : 0 < 3 * cap)
    (Γ : Finset K) (z : K → Geom) (S : K → Polynomial Geom) (hzinj : Function.Injective z)
    {F G : GenericRow} (D : Seed6981Fat.CommonPair F G)
    (hOrders : ∀ γ ∈ Γ,
      OrderAtHeight78 cap F (inclConst (z γ)) (trajectory (S γ)) first ∧
      OrderAtHeight78 cap G (inclConst (z γ)) (trajectory (S γ)) second) :
    ∃ (book : Finset K) (Q : Lower), book.card ≤ 59600 ∧ Q ≠ 0 ∧
      Q.totalDegree ≤ 682 ∧ lowerIndex Q ≤ 239 ∧
      ∀ γ ∈ Γ, γ ∉ book → MvPolynomial.eval (trajectory (S γ)) Q = 0 ∨
        (OrderAtHeight78 cap D.left (inclConst (z γ)) (trajectory (S γ)) first ∧
         OrderAtHeight78 cap D.right (inclConst (z γ)) (trajectory (S γ)) second) := by
  classical
  have fix_ne (f : GenericRow) (hf : f ∈ D.fixed) : f ≠ 0 := (D.fixed_kind f hf).1.ne_zero
  have mov_ne (f : GenericRow) (hf : f ∈ D.moving) : f ≠ 0 := (D.moving_kind f hf).1.ne_zero
  have mov_total : (∑ f ∈ D.moving, jetTotal f) ≤ 7 := by
    simpa only [jetTotal, MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne] using D.moving_total
  have mov_index : (∑ f ∈ D.moving, jetIndex f) ≤ 2 := by
    simpa only [jetIndex, MvPolynomial.weightedTotalDegree_prod _ _ _ mov_ne] using D.moving_index
  have mov_seed : (∑ f ∈ D.moving, seedDegree f) ≤ 45 := by
    simpa only [seedDegree, MvPolynomial.degreeOf_prod_eq _ _ mov_ne] using D.moving_seed
  have seed_le (f : GenericRow) (hf : f ∈ D.moving) : seedDegree f ≤ 45 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans mov_seed
  choose! q qn qt qi qe using (fun f hf => fixed_lower f (fix_ne f hf) (D.fixed_kind f hf).2.2)
  have exists_moving (f : GenericRow) (hf : f ∈ D.moving) :=
    moving_lower f (D.moving_kind f hf).1 (D.moving_kind f hf).2.1
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hf).trans (mov_total.trans (by decide)))
      (D.moving_kind f hf).2.2.1 (D.moving_kind f hf).2.2.2
  choose! r rn rt ri re using exists_moving
  let P : Lower := ∏ f ∈ D.fixed, q f
  let R : Lower := ∏ f ∈ D.moving, r f
  have Pn : P ≠ 0 := Finset.prod_ne_zero_iff.mpr qn
  have Rn : R ≠ 0 := Finset.prod_ne_zero_iff.mpr rn
  have Pt : P.totalDegree ≤ 52 := by
    change (∏ f ∈ D.fixed, q f).totalDegree ≤ 52
    rw [total_prod _ _ qn]
    calc _ = ∑ f ∈ D.fixed, jetTotal f := Finset.sum_congr rfl qt
      _ ≤ _ := by simpa only [jetTotal, MvPolynomial.weightedTotalDegree_prod _ _ _ fix_ne] using D.fixed_total
  have Pi : lowerIndex P ≤ 14 := by
    change lowerIndex (∏ f ∈ D.fixed, q f) ≤ 14
    rw [index_prod _ _ qn]
    calc _ = ∑ f ∈ D.fixed, jetIndex f := Finset.sum_congr rfl qi
      _ ≤ _ := by simpa only [jetIndex, MvPolynomial.weightedTotalDegree_prod _ _ _ fix_ne] using D.fixed_index
  have Rt : R.totalDegree ≤ 2 * 45 * 7 := by
    change (∏ f ∈ D.moving, r f).totalDegree ≤ 2 * 45 * 7
    rw [total_prod _ _ rn]
    calc _ ≤ ∑ f ∈ D.moving, (2 * 45) * jetTotal f :=
          Finset.sum_le_sum fun f hf => (rt f hf).trans
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_le f hf)))
      _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ mov_total
  have Ri : lowerIndex R ≤ (2 * 2 + 1) * 45 := by
    change lowerIndex (∏ f ∈ D.moving, r f) ≤ (2 * 2 + 1) * 45
    rw [index_prod _ _ rn]
    calc _ ≤ ∑ f ∈ D.moving, ((2 * 45) * jetIndex f + seedDegree f) := by
          apply Finset.sum_le_sum; intro f hf
          refine (ri f hf).trans ?_
          rw [Nat.add_mul, one_mul, Nat.mul_right_comm 2]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (seed_le f hf))) _
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have hh := Nat.mul_le_mul_left (2 * 45) mov_index
          omega
  let book := seedBook Γ z D.pure
  have hbook : book.card ≤ 59600 :=
    (count_seed_roots Γ z hzinj D.pure D.pure_ne).trans D.pure_degree
  refine ⟨book, P * R, hbook, mul_ne_zero Pn Rn, ?_, ?_, ?_⟩
  · simp only [← MvPolynomial.weightedTotalDegree_one] at Pt Rt ⊢
    rw [MvPolynomial.weightedTotalDegree_mul _ _ _ Pn Rn]
    exact (Nat.add_le_add Pt Rt).trans (show 52 + 2 * 45 * 7 ≤ 682 by decide)
  · simp only [lowerIndex_eq_weighted] at Pi Ri ⊢
    rw [MvPolynomial.weightedTotalDegree_mul _ _ _ Pn Rn]
    exact (Nat.add_le_add Pi Ri).trans (show 14 + (2 * 2 + 1) * 45 ≤ 239 by decide)
  · intro γ hγ hnot
    let a := inclConst (z γ)
    let y := trajectory (S γ)
    change MvPolynomial.eval y (P * R) = 0 ∨ _
    by_cases hn : MvPolynomial.eval y (P * R) = 0
    · exact Or.inl hn
    rw [map_mul] at hn
    have hfixed (f : GenericRow) (hf : f ∈ D.fixed) : MvPolynomial.eval (atPoint a y) f ≠ 0 := by
      rw [qe f hf]; exact eval_prod_factor_ne_zero (left_ne_zero_of_mul hn) hf
    have hmoving (f : GenericRow) (hf : f ∈ D.moving) : MvPolynomial.eval (atPoint a y) f ≠ 0 := by
      intro h0; exact (eval_prod_factor_ne_zero (right_ne_zero_of_mul hn) hf) (re f hf _ _ h0)
    have hp : D.pure.eval a ≠ 0 := fun he => hnot (mem_seedBook.mpr ⟨hγ, he⟩)
    let A := pureSeed D.pure * (∏ f ∈ D.fixed, f ^ D.exponent f) * (∏ f ∈ D.moving, f ^ D.exponent f)
    have hA : MvPolynomial.eval (atPoint a y) A ≠ 0 := by
      simp only [A, map_mul, map_prod, map_pow, pure_eval]
      exact mul_ne_zero (mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr
        fun f hf => pow_ne_zero _ (hfixed f hf))) (Finset.prod_ne_zero_iff.mpr
        fun f hf => pow_ne_zero _ (hmoving f hf))
    refine Or.inr ⟨mixedOrder78_cancel positive A D.left a y _ hA ?_,
      mixedOrder78_cancel positive A D.right a y _ hA ?_⟩
    · simpa only [A, ← D.left_eq] using (hOrders γ hγ).1
    · simpa only [A, ← D.right_eq] using (hOrders γ hγ).2

private def ray78 (v : Fin 3 → GenericX) : Lower →+* Polynomial GenericX :=
  MvPolynomial.eval₂Hom C (fun i => C (v i) * Polynomial.X)

private theorem ray78_monomial (v : Fin 3 → GenericX) (a : Fin 3 →₀ ℕ) (c : GenericX) :
    ray78 v (MvPolynomial.monomial a c) =
      monomial a.degree (MvPolynomial.eval v (MvPolynomial.monomial a c)) := by
  rw [← C_mul_X_pow_eq_monomial]
  simp only [ray78, MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval_monomial, mul_pow, Finsupp.prod]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply, ← mul_assoc]
  simp only [map_mul, map_prod, map_pow]

private theorem ray78_coeff (v : Fin 3 → GenericX) (Q : Lower) (j : ℕ) :
    (ray78 v Q).coeff j = MvPolynomial.eval v (MvPolynomial.homogeneousComponent j Q) := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [ray78_monomial, coeff_monomial,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial c rfl)]
    by_cases h : a.degree = j
    · simp [h]
    · simp [Ne.symm h]
  | add Q R hQ hR =>
    rw [map_add, coeff_add, hQ, hR, map_add, map_add]

private theorem line_translation78 (F : GenericRow) (z : GenericX) (y v : Fin 3 → GenericX) :
    ((asSeedPoly F).map ((ray78 v).comp (K1_13_4.translate y))).comp (Polynomial.X + C (C z)) =
      (asSeedPoly (K1_13_4.translate (atPoint z y) F)).map (ray78 v) := by
  let e := (MvPolynomial.optionEquivLeft GenericX (Fin 3)).toRingHom
  let left := (compRingHom (Polynomial.X + C (C z))).comp
    ((mapRingHom ((ray78 v).comp (K1_13_4.translate y))).comp e)
  let right := (mapRingHom (ray78 v)).comp (e.comp (K1_13_4.translate (atPoint z y)))
  have he : left = right := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [left, right, e, K1_13_4.translate, ray78]
    · intro i; cases i <;> simp [left, right, e, K1_13_4.translate, ray78, atPoint]
  exact DFunLike.congr_fun he F

private theorem line_order78 (cap : ℕ) (F : GenericRow) (z : GenericX) (y v : Fin 3 → GenericX)
    (d : ℕ) (hF : OrderAtHeight78 cap F z y d) :
    ∀ i j, (3 * cap) * i + 48573 * j < d →
      ((((asSeedPoly F).map ((ray78 v).comp (K1_13_4.translate y))).taylor (C z)).coeff i).coeff j = 0 := by
  intro i j h
  change ((((asSeedPoly F).map ((ray78 v).comp (K1_13_4.translate y))).comp
    (Polynomial.X + C (C z))).coeff i).coeff j = 0
  rw [line_translation78, coeff_map, ray78_coeff]
  suffices hc : MvPolynomial.homogeneousComponent j
      ((asSeedPoly (K1_13_4.translate (atPoint z y) F)).coeff i) = 0 by
    rw [hc, map_zero]
  apply MvPolynomial.homogeneousComponent_eq_zero'
  intro a ha hj
  have hmem : a.optionElim i ∈ (K1_13_4.translate (atPoint z y) F).support := by
    rw [← MvPolynomial.mem_support_coeff_optionEquivLeft]; exact ha
  have hb := hF _ hmem
  have hweight : weightAt78 cap (a.optionElim i) = (3 * cap) * i + 48573 * j := by
    change (3 * cap) * a.optionElim i none + 48573 * (a.optionElim i).some.degree = _
    rw [Finsupp.optionElim_apply_none, Finsupp.some_optionElim, hj]
  rw [hweight] at hb
  exact (Nat.not_lt_of_ge hb) h

private theorem order_of_rays78 (Q : Lower) (y : Fin 3 → GenericX) (d : ℕ)
    (h : ∀ v, Polynomial.X ^ d ∣ ray78 v (K1_13_4.translate y Q)) :
    LowerOrder Q y d := by
  let _ : Infinite GenericX := Infinite.of_injective inclConst inclConst.injective
  intro a ha
  change d ≤ a.degree
  by_contra! ha'
  have hm : MvPolynomial.homogeneousComponent a.degree (K1_13_4.translate y Q) = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_zero, ← ray78_coeff]
    exact (X_pow_dvd_iff (n := d) (f := ray78 v (K1_13_4.translate y Q))).mp (h v) a.degree ha'
  have hc := congrArg (fun P : Lower => P.coeff a) hm
  simp [MvPolynomial.coeff_homogeneousComponent] at hc
  exact (MvPolynomial.mem_support_iff.mp ha) hc

private theorem order78_pad {cap d : ℕ} {F : GenericRow} {z : GenericX} {y : Fin 3 → GenericX}
    (a : Polynomial Geom) (h : OrderAtHeight78 cap F z y d) :
    OrderAtHeight78 cap (pad F a) z y d := by
  classical
  intro m hm
  rw [pad, map_mul] at hm
  obtain ⟨u, hu, v, _, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  exact (h u hu).trans (by rw [weightAt78_add]; exact Nat.le_add_right _ _)

private theorem orderAt_mono78 {R : Row 3} {S : Polynomial Geom} {a b : ℕ}
    (hab : a ≤ b) (h : OrderAt R S b) : OrderAt R S a :=
  fun m hm => hab.trans (h m hm)

/-- Tropical resultant hull for two reduced seed banks at `A = 179,613`, `h ≤ 2,363`. -/
theorem layer_equations_2387 {w : K1.I → K1.K} {Γ : Finset K1.K} {s : K1.K → Polynomial K1.K}
    (hits : ∀ γ ∈ Γ, ∃ T : Finset K1.I, 179613 ≤ T.card ∧ ∀ i ∈ T, (s γ).eval (K1.node i) = w i)
    (P : PoleData Γ s) (hh : P.H.natDegree ≤ 2363) :
    Narrow6980.Equations P 13372 := by
  obtain ⟨L⟩ := K1_13_4_1.proof Γ s P
  obtain ⟨f, ind, memb⟩ := firstLayer2387 w P L hh
  let i : Fin 1 := 0
  have src := memb i
  obtain ⟨G, hG, ⟨D⟩⟩ := Koala6971.HeightFactors.select cfg2387
    w Γ s P L (f i) (ind.ne_zero i) ⟨src.1.1, src.2.trans (by decide)⟩ (secondLayer2387 w P L hh)
  have hOrders : ∀ γ ∈ Γ,
      OrderAtHeight78 2363 (K1_13_4.toGeneric (f i)) (inclConst (P.z γ)) (trajectory (extend (s γ))) 3467428 ∧
      OrderAtHeight78 2363 (K1_13_4.toGeneric G) (inclConst (P.z γ)) (trajectory (extend (s γ))) 1326875 :=
    fun γ hγ =>
      ⟨source_order_78L hits P L src.1 hγ hh (by decide),
       filtered_order_78L hits P L hh (by decide) G hG hγ⟩
  obtain ⟨book, Q, hcard, hQ, htQ, hiQ, hcover⟩ :=
    eliminate_common_78 (by decide : 0 < 3 * 2363) Γ P.z (fun γ => extend (s γ)) P.injective D hOrders
  have hleft : seedDegree D.left ≤ 16800 := by
    have hf := K1_13_4_4.toGeneric_ne_zero (ind.ne_zero i)
    have hdeg : seedDegree (K1_13_4.toGeneric (f i)) ≤ 16800 := by
      rw [Seed6981FatSlots.seedDegree_toGeneric]
      exact src.2
    rw [D.left_eq] at hdeg hf
    unfold seedDegree at hdeg ⊢
    rw [MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul hf) D.left_ne] at hdeg
    omega
  obtain ⟨J⟩ := Low6969Fat.padded80 D.left_ne D.right_ne D.proper hleft D.left_caps D.right_caps
  let R := seedResultant80 (pad D.left J.a) (pad D.right J.b)
  obtain ⟨_, Q', _, suppQ, mapQ⟩ := clear_denominators Q
  obtain ⟨_, R', _, suppR, mapR⟩ := clear_denominators R
  have neQ : Q' ≠ 0 := by
    intro h
    rw [h, MvPolynomial.support_zero, eq_comm, MvPolynomial.support_eq_empty] at suppQ
    exact hQ suppQ
  have neR : R' ≠ 0 := by
    intro h
    rw [h, MvPolynomial.support_zero, eq_comm, MvPolynomial.support_eq_empty] at suppR
    exact J.nonzero suppR
  have totalQ : Q'.totalDegree ≤ 682 := by
    simpa only [MvPolynomial.totalDegree, suppQ] using htQ
  have indexQ : indexDegree Q' ≤ 239 := by
    simpa only [K1_13.indexDegree, lowerIndex, suppQ] using hiQ
  have totalR : R'.totalDegree ≤ 310099200 := by
    have htR : R.totalDegree ≤ 310099200 := J.total
    simpa only [MvPolynomial.totalDegree, suppR] using htR
  have indexR : indexDegree R' ≤ 104880000 := by
    have hiR : lowerIndex R ≤ 104880000 := J.index
    simpa only [K1_13.indexDegree, lowerIndex, suppR] using hiR
  refine ⟨book, ⟨Q', R', neQ, neR, totalQ, indexQ, totalR, indexR⟩, hcard, ?_⟩
  intro γ hγ hb
  rcases hcover γ hγ hb with he | ho
  · exact Or.inl (eval_cleared mapQ _ he)
  · refine Or.inr (orderAt_mono78 (by decide : 13372 ≤ 13372) (order_cleared mapR _ ?_))
    apply order_of_rays78
    intro v
    have hline :
        resultant ((asSeedPoly (pad D.left J.a)).map ((ray78 v).comp (K1_13_4.translate (trajectory (extend (s γ))))))
          ((asSeedPoly (pad D.right J.b)).map ((ray78 v).comp (K1_13_4.translate (trajectory (extend (s γ))))))
          16800 28800 =
        ray78 v (K1_13_4.translate (trajectory (extend (s γ))) R) := by
      unfold R seedResultant80
      rw [resultant_map_map, RingHom.comp_apply]
    rw [← hline, ← resultant_taylor_formal _ _ (C (inclConst (P.z γ)))
      (natDegree_map_le.trans J.degree_left.le) (natDegree_map_le.trans J.degree_right.le)]
    exact resultant_order_2387_gen _ _
      (line_order78 2363 (pad D.left J.a) (inclConst (P.z γ)) (trajectory (extend (s γ))) v _
        (order78_pad J.a ho.1))
      (line_order78 2363 (pad D.right J.b) (inclConst (P.z γ)) (trajectory (extend (s γ))) v _
        (order78_pad J.b ho.2))

end
end ContactElimRay78

end Koala6978.Jet4.Case2C
