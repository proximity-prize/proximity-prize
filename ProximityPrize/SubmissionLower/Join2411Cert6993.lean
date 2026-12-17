import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof
import ProximityPrize.SubmissionLower.CompactFinish

/-!
Kernel-verified 69.94 (`radius = 518/1643`, `A = 179,497`, `H = 34,221`) protocol wiring
and Window 1 (`1..2411`) contact/resultant/ticket certificates.

Provenance & Attributions:
- Section 1 (`Koala6993.Protocol` & `Koala6993.Closing`) adapts `Protocol92` and `Closing92`
  to `6994`, `518/1643`, `A = 179,497`, `H = 34,221`, `listCap = 133,299,014,792,423`
  (verified in `ScalarList6993.log`, commit `cfc8a0d6`, incorporating director `Dir77.lean`
  `e018694f`).
- Sections 2 and 3 (`Koala6993.Det99_2411` and `Koala6993.BankTaxChecks2411`) adapt
  `Det99`, `Bank99`, `Numbers99`, `Tax99`, and `Checks99_0..5` from `gunjoh001`'s
  Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49` (commit
  `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6) to `A = 179,497`, `h ≤ 2411`
  (`3*h = 7233`, `g = 48437`, `5032*A = 903,274,192`), proving all 6 Sylvester resultant
  orders `K99 = [13768, 20138, 20851, 21207, 21411, 21562]`, all 6 `main99` acceptance
  and `Tax99` size/plain/maxB/stop inequalities (using exact ray weight `48437`), and all
  44 `Checks99_1..5` `Ticket99` certificates.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option linter.constructorNameAsVariable false

/-! ## Section 1: `Koala6993.Protocol` and `Koala6993.Closing` (`69.94`, `518/1643`) -/

namespace Koala6993.Protocol

open Code CoreDefinitions LinearCode ToyProblem FrobeniusLocator ProximityPrize.Benchmark
open Sol1.OneCount Sol1.FiniteRowProjection
open scoped NNReal

noncomputable section

abbrev A : ℕ := 179497
abbrev I := P1.I
abbrev K := P1.K
abbrev Words := P1.Words
def queryRadius : ℝ≥0 := claimedRadius 518 1643
def radius : ℝ := queryRadius
abbrev countBudget : ℕ := 274980728111395087
abbrev scalarListCap : ℕ := 133338308613388
abbrev markCap : ℕ := 274847389802781699

theorem threshold {s : ℕ} (h : (Fintype.card I : ℝ) * (1 - radius) ≤ s) : A ≤ s := by
  rw [IRSProfile.card_index] at h
  have strict : (179496 : ℝ) < 262144 * (1 - radius) := by
    norm_num [radius, queryRadius, claimedRadius]
  exact (show 179496 < s by exact_mod_cast strict.trans_le h)

theorem first_cell : ⌊queryRadius * 262144⌋₊ = 82647 := by
  rw [Nat.floor_eq_iff zero_le]
  norm_num [queryRadius, claimedRadius]
  rw [le_div_iff₀ (by positivity)]
  norm_num

private theorem of_cross_power {x : ℝ≥0} {a d : ℕ} (hd : 0 < d)
    (h : x ^ d * 2 ^ a ≤ 1) : x ≤ (2 : ℝ≥0) ^ (-(a : ℝ) / d) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  apply (NNReal.rpow_le_rpow_iff hd').mp
  rw [← NNReal.rpow_mul, div_mul_cancel₀ _ hd'.ne', NNReal.rpow_natCast,
    NNReal.rpow_neg, NNReal.rpow_natCast, ← one_div]
  exact (le_div_iff₀ (by positivity)).mpr h

theorem query_score : (1 - queryRadius) ^ IRSProfile.repetitions ≤ claimedError 6994 := by
  let x : ℝ≥0 := (1 - queryRadius) ^ 128
  have small : queryRadius ≤ 1 := by
    unfold queryRadius claimedRadius
    exact (div_le_one (by positivity)).mpr (by norm_num)
  have diff : 1 - queryRadius = (1125 : ℝ≥0) / 1643 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub small]
    norm_num [queryRadius, claimedRadius]
  let coupon : ℕ := (1125 ^ 128 * 2 ^ 69 * 1000000000000 + 1643 ^ 128 - 1) / 1643 ^ 128
  have upper : x * 2 ^ 69 ≤ (coupon : ℝ≥0) / 1000000000000 := by
    dsimp only [x]
    rw [diff, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (1125 : ℕ) ^ 128 * 2 ^ 69 * 1000000000000 ≤ coupon * 1643 ^ 128 by decide +kernel)
  change x ≤ (2 : ℝ≥0) ^ (-((6994 : ℝ) / 100))
  rw [← neg_div]
  apply of_cross_power (a := 6994) (d := 100) (by decide)
  calc
    x ^ 100 * 2 ^ 6994 = (x * 2 ^ 69) ^ 100 * 2 ^ 94 := by
      rw [mul_pow, mul_assoc, ← pow_mul (2 : ℝ≥0), ← pow_add]
    _ ≤ ((coupon : ℝ≥0) / 1000000000000) ^ 100 * 2 ^ 94 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left' upper _) (by positivity)
    _ ≤ 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
      exact_mod_cast (show coupon ^ 100 * 2 ^ 94 ≤ 1000000000000 ^ 100 by decide +kernel)

private theorem close_agreement_ge (f w : I → A16) (hd : (δᵣ(w, f) : ℝ) ≤ radius) :
    A ≤ agreementCard f w := by
  classical
  have hpos : 0 < Fintype.card I := by rw [IRSProfile.card_index]; decide
  have hposR : (0 : ℝ) < Fintype.card I := by exact_mod_cast hpos
  have hradius : radius = 1 - ((Fintype.card I : ℝ) * (1 - radius)) / Fintype.card I := by
    rw [mul_comm, mul_div_cancel_right₀ _ hposR.ne']
    ring
  have hagree := (Code.relHammingDist_le_one_sub_div_iff hpos).mp
    (show (δᵣ(w, f) : ℝ) ≤ 1 - ((Fintype.card I : ℝ) * (1 - radius)) / Fintype.card I by
      rwa [← hradius])
  have hcard : Code.agree f w ≤ agreementCard f w := by
    unfold Code.agree agreementCard
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  exact (threshold hagree).trans hcard

def nativeBadSlopes (U : Sol1.C64.NativePair) : Finset K := by
  classical
  exact Finset.univ.filter fun γ => IsMCA (AffineLineGenerator K) IRSProfile.code γ U radius

theorem bad_mark {u : Words} {γ : K}
    (hγ : IsMCA (AffineLineGenerator K) IRSProfile.baseCode γ u radius) :
    Nonempty (P1.BadMarkAt A u γ) := by
  let : NeZero P1.k := ⟨by decide⟩
  obtain ⟨S, hS, ⟨P, hP, he⟩, hn⟩ :=
    Principal.isMCA_implies_badSlope P1.node u P1.k A radius (fun _ h => threshold h) γ hγ
  exact ⟨⟨S, P, hS, hP, he, hn⟩⟩

def MarkBound (cap : ℕ) : Prop :=
  ∀ (u : Words) (Γ : Finset K), (∀ γ ∈ Γ, Nonempty (P1.BadMarkAt A u γ)) → Γ.card ≤ cap

private theorem native_cap {cap : ℕ} (room : cap + 1 ≤ Fintype.card K)
    (bound : MarkBound cap) (U : Sol1.C64.NativePair) : (nativeBadSlopes U).card ≤ cap := by
  classical
  apply Sol1.C64.restricted_interleaved_card_le IRSProfile.baseCode (⊤ : ModuleCode I K K)
    radius cap room (fun u _ Γ hΓ => bound u Γ (fun γ hγ => bad_mark (hΓ γ hγ)))
    U (by simp) (nativeBadSlopes U)
  intro γ hγ
  change γ ∈ Finset.univ.filter (fun z => IsMCA (AffineLineGenerator K) IRSProfile.code z U radius) at hγ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
  rw [Sol1.C64.native_code_eq] at hγ
  exact hγ

private theorem mca_bound {cap : ℕ} (room : cap + 1 ≤ Fintype.card K)
    (bound : MarkBound cap) :
    mcaError (AffineLineGenerator K) IRSProfile.code radius ≤
      (cap : ENNReal) / (Fintype.card K : ENNReal) := by
  classical
  refine iSup_le fun U => ?_
  rw [SampleableType.prEvent_uniformSample_eq_ofReal]
  change ENNReal.ofReal (((nativeBadSlopes U).card : ℝ) / Fintype.card K) ≤ _
  calc
    _ ≤ ENNReal.ofReal ((cap : ℝ) / Fintype.card K) := by
      apply ENNReal.ofReal_le_ofReal
      exact div_le_div_of_nonneg_right (by exact_mod_cast native_cap room bound U) (by positivity)
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

theorem claim_of_list_and_marks {lCap mCap : ℕ}
    (budget : mCap + lCap ≤ countBudget)
    (hList : CJ0.ScalarList A lCap) (hMarks : MarkBound mCap) :
    ProtocolClaim 6994 518 1643 := by
  have scalarRoom : mCap + 1 ≤ Fintype.card K := by
    rw [Sol1.C64.native_field_card]
    have h : mCap ≤ countBudget := by omega
    exact (Nat.add_le_add_right h 1).trans (by decide +kernel)
  have listRoom : (lCap + 1) ^ 2 ≤ Fintype.card K := by
    rw [Sol1.C64.native_field_card]
    have h : lCap ≤ countBudget := by omega
    exact (pow_le_pow_left' (Nat.add_le_add_right h 1) 2).trans (by decide +kernel)
  have fieldBudget : (mCap + lCap) * 2 ^ 128 ≤ Fintype.card K := by
    rw [Sol1.C64.native_field_card]
    exact (Nat.mul_le_mul_right _ budget).trans (by decide +kernel)
  have hNat := ENat.toNat_le_of_le_natCast (CJ0.squared_lambda_le hList listRoom radius close_agreement_ge)
  have hL : ((Code.Lambda (squaredCode : Set (I → A16)) radius).toNat : ENNReal) /
      (Fintype.card K : ENNReal) ≤ (lCap : ENNReal) / Fintype.card K :=
    ENNReal.div_le_div_right (by exact_mod_cast hNat) _
  have hreal : ((mCap + lCap : ℕ) : ℝ) / Fintype.card K ≤ (1 : ℝ) / 2 ^ 128 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    norm_num only [one_mul]
    exact_mod_cast fieldBudget
  have hENN : ((mCap + lCap : ℕ) : ENNReal) / Fintype.card K ≤ (1 : ENNReal) / 2 ^ 128 := by
    have h := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos (by positivity)] at h
    simpa using h
  refine ⟨?_, ?_, query_score⟩
  · constructor <;> norm_num [claimedRadius, IRSProfile.minRelativeDistance]
  · change ToyProblem.certifiedGammaError IRSProfile.code queryRadius ≤ reductionTarget
    rw [← ENNReal.coe_le_coe, ToyProblem.coe_certifiedGammaError]
    calc
      _ ≤ (mCap : ENNReal) / Fintype.card K + (lCap : ENNReal) / Fintype.card K :=
        add_le_add (mca_bound scalarRoom hMarks) hL
      _ = ((mCap + lCap : ℕ) : ENNReal) / Fintype.card K := by
        rw [← ENNReal.add_div, Nat.cast_add]
      _ ≤ (1 : ENNReal) / 2 ^ 128 := hENN
      _ = (reductionTarget : ENNReal) := by norm_num [reductionTarget, ProximityGap.prizeThreshold]

end

abbrev heightCap : ℕ := (262144 - A) + 1 - (A - 131072) - 2
abbrev rankFee : ℕ := A - 131072 + 2130706433 * heightCap
abbrev fullAnchorFee : ℕ := 2130706433 * heightCap + 2 * heightCap + 262144 + 2

def anchorReserve (w : ℕ) : ℕ :=
  2130706433 * ((heightCap - w) / 2) + heightCap + 262144 + 1

def windowBudget (mCap opening : ℕ) : ℕ :=
  mCap - rankFee - anchorReserve opening

theorem budgets_6993 :
    heightCap = 34221 ∧
    markCap + scalarListCap = countBudget ∧
    scalarListCap + fullAnchorFee + rankFee ≤ markCap ∧
    274662973133441317 ≤ windowBudget markCap 1 ∧
    274455221688439961 ≤ windowBudget markCap 2659 ∧
    272000000000000000 ≤ windowBudget markCap 3058 := by
  decide

#print axioms query_score
#print axioms claim_of_list_and_marks
#print axioms budgets_6993

end Koala6993.Protocol

/-! ## Section 2: `Koala6993.Det99_2411` (All 6 Sylvester Resultant Orders at `h = 2411, A = 179,506`) -/

namespace Koala6993.Det99_2411
open Polynomial
open scoped BigOperators
open Koala6971.DiscreteResultant (slopeValue volumePrefix sum_trim determinant)

private theorem slopeValue_bound (c i : ℕ) :
    c ≤ 7233 * i + 48437 * slopeValue 7233 48437 c i := by
  unfold slopeValue
  omega

private theorem rowHeight_le (d1 d2 i j : ℕ) :
    slopeValue 7233 48437 (d1 + d2) (i + j) ≤
      slopeValue 7233 48437 d1 i + slopeValue 7233 48437 d2 j := by
  have hl := slopeValue_bound d1 i
  have hr := slopeValue_bound d2 j
  unfold slopeValue
  omega

private theorem slopeValue_zero_of_le {c k i : ℕ} (h0 : c ≤ 7233 * k) (hi : k ≤ i) :
    slopeValue 7233 48437 c i = 0 := by
  have hmul : 7233 * k ≤ 7233 * i := Nat.mul_le_mul_left 7233 hi
  unfold slopeValue
  omega

private def colHeight {m n : ℕ} (f g : ℕ → ℕ) (j : Fin (m + n)) : ℕ :=
  j.addCases (fun i : Fin m => f i.val) (fun i : Fin n => g i.val)

private theorem resultant_order_2411_gen {R : Type*} [CommRing R]
    {d1 d2 K kL kR : ℕ}
    (hkL : kL ≤ 10690) (hkR : kR ≤ 15205)
    (h0L : d1 ≤ 7233 * kL) (h0R : d2 ≤ 7233 * kR)
    (hsum : volumePrefix (slopeValue 7233 48437 d1) kL +
            volumePrefix (slopeValue 7233 48437 d2) kR + K ≤
            volumePrefix (slopeValue 7233 48437 (d1 + d2)) (kL + kR))
    (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 7233 * i + 48437 * l < d1 → (F.coeff i).coeff l = 0)
    (hG : ∀ i l : ℕ, 7233 * i + 48437 * l < d2 → (G.coeff i).coeff l = 0) :
    (Polynomial.X : Polynomial R) ^ K ∣ Polynomial.resultant F G 10690 15205 := by
  let leftH := slopeValue 7233 48437 d1
  let rightH := slopeValue 7233 48437 d2
  let rowH := slopeValue 7233 48437 (d1 + d2)
  have hf : ∀ i, (Polynomial.X : Polynomial R) ^ (leftH i) ∣ F.coeff i := by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hF
    dsimp only [leftH] at hl
    unfold slopeValue at hl
    omega
  have hg : ∀ i, (Polynomial.X : Polynomial R) ^ (rightH i) ∣ G.coeff i := by
    intro i
    apply Polynomial.X_pow_dvd_iff.mpr
    intro l hl
    apply hG
    dsimp only [rightH] at hl
    unfold slopeValue at hl
    omega
  have hLsum : (∑ i : Fin 10690, leftH i.val) = volumePrefix leftH kL :=
    sum_trim leftH 10690 kL _ hkL (fun i hi => slopeValue_zero_of_le h0L hi) rfl
  have hRsum : (∑ i : Fin 15205, rightH i.val) = volumePrefix rightH kR :=
    sum_trim rightH 15205 kR _ hkR (fun i hi => slopeValue_zero_of_le h0R hi) rfl
  have hRowsum : (∑ i : Fin (10690 + 15205), rowH i.val) = volumePrefix rowH (kL + kR) :=
    sum_trim rowH (10690 + 15205) (kL + kR) _ (by omega)
      (fun i hi => slopeValue_zero_of_le (by omega) hi) rfl
  unfold Polynomial.resultant
  apply determinant _ (fun i => rowH i.val) (colHeight (m := 10690) (n := 15205) leftH rightH)
  · intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, colHeight, Fin.addCases_left, Set.mem_Icc]
      split_ifs with h
      · have hr := rowHeight_le d1 d2 j.val (i.val - j.val)
        rw [show j.val + (i.val - j.val) = i.val by omega] at hr
        exact (pow_dvd_pow _ (show rowH i.val - leftH j.val ≤ rightH (i.val - j.val) by dsimp only [rowH, leftH, rightH]; omega)).trans (hg _)
      · exact dvd_zero _
    | right j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, colHeight, Fin.addCases_right, Set.mem_Icc]
      split_ifs with h
      · have hr := rowHeight_le d1 d2 (i.val - j.val) j.val
        rw [Nat.sub_add_cancel h.1] at hr
        exact (pow_dvd_pow _ (show rowH i.val - rightH j.val ≤ leftH (i.val - j.val) by dsimp only [rowH, leftH, rightH]; omega)).trans (hf _)
      · exact dvd_zero _
  · rw [Fin.sum_univ_add, hRowsum]
    simp only [colHeight, Fin.addCases_left, Fin.addCases_right, hLsum, hRsum]
    exact hsum

theorem resultant_order_2411_0 {R : Type*} [CommRing R] (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 7233 * i + 48437 * l < 3174538 → (F.coeff i).coeff l = 0)
    (hG : ∀ i l : ℕ, 7233 * i + 48437 * l < 1526121 → (G.coeff i).coeff l = 0) :
    (Polynomial.X : Polynomial R) ^ 13768 ∣ Polynomial.resultant F G 10690 15205 :=
  resultant_order_2411_gen (kL := 439) (kR := 211)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) F G hF hG

theorem resultant_order_2411_1 {R : Type*} [CommRing R] (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 7233 * i + 48437 * l < 3174538 → (F.coeff i).coeff l = 0)
    (hG : ∀ i l : ℕ, 7233 * i + 48437 * l < 2229275 → (G.coeff i).coeff l = 0) :
    (Polynomial.X : Polynomial R) ^ 20138 ∣ Polynomial.resultant F G 10690 15205 :=
  resultant_order_2411_gen (kL := 439) (kR := 309)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) F G hF hG

theorem resultant_order_2411_2 {R : Type*} [CommRing R] (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 7233 * i + 48437 * l < 3174538 → (F.coeff i).coeff l = 0)
    (hG : ∀ i l : ℕ, 7233 * i + 48437 * l < 2308037 → (G.coeff i).coeff l = 0) :
    (Polynomial.X : Polynomial R) ^ 20851 ∣ Polynomial.resultant F G 10690 15205 :=
  resultant_order_2411_gen (kL := 439) (kR := 320)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) F G hF hG

theorem resultant_order_2411_3 {R : Type*} [CommRing R] (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 7233 * i + 48437 * l < 3174538 → (F.coeff i).coeff l = 0)
    (hG : ∀ i l : ℕ, 7233 * i + 48437 * l < 2347417 → (G.coeff i).coeff l = 0) :
    (Polynomial.X : Polynomial R) ^ 21207 ∣ Polynomial.resultant F G 10690 15205 :=
  resultant_order_2411_gen (kL := 439) (kR := 325)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) F G hF hG

theorem resultant_order_2411_4 {R : Type*} [CommRing R] (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 7233 * i + 48437 * l < 3174538 → (F.coeff i).coeff l = 0)
    (hG : ∀ i l : ℕ, 7233 * i + 48437 * l < 2369894 → (G.coeff i).coeff l = 0) :
    (Polynomial.X : Polynomial R) ^ 21411 ∣ Polynomial.resultant F G 10690 15205 :=
  resultant_order_2411_gen (kL := 439) (kR := 328)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) F G hF hG

theorem resultant_order_2411_5 {R : Type*} [CommRing R] (F G : Polynomial (Polynomial R))
    (hF : ∀ i l : ℕ, 7233 * i + 48437 * l < 3174538 → (F.coeff i).coeff l = 0)
    (hG : ∀ i l : ℕ, 7233 * i + 48437 * l < 2386798 → (G.coeff i).coeff l = 0) :
    (Polynomial.X : Polynomial R) ^ 21562 ∣ Polynomial.resultant F G 10690 15205 :=
  resultant_order_2411_gen (kL := 439) (kR := 330)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) F G hF hG

#print axioms resultant_order_2411_0
#print axioms resultant_order_2411_5

end Koala6993.Det99_2411

/-! ## Section 3: `Koala6993.BankTaxChecks2411` (`Bank99` + `Tax99` + All 44 `Checks99` Tickets at `h = 2411`) -/

namespace Koala6993.BankTaxChecks2411
open scoped BigOperators

def K99 (i : ℕ) : ℕ :=
  if i = 1 then 20138 else if i = 2 then 20851 else if i = 3 then 21207
  else if i = 4 then 21411 else if i = 5 then 21562 else 13768

def largeMax99 (i : ℕ) : ℕ :=
  if i = 1 then 224592145 else if i = 2 then 236542495 else if i = 3 then 243322825
  else if i = 4 then 247657495 else if i = 5 then 250601065 else 176132545

def largeIdx99 (i : ℕ) : ℕ :=
  if i = 1 then 97129670 else if i = 2 then 99066530 else if i = 3 then 100338220
  else if i = 4 then 100977640 else if i = 5 then 101534260 else 59558500

def req99 (i : ℕ) : ℕ :=
  if i = 1 then 21444000000000000 else if i = 2 then 20200000000000000
  else if i = 3 then 19578000000000000 else if i = 4 then 19223000000000000
  else if i = 5 then 18956000000000000 else 32550000000000000

def rhs99_2411 (i : ℕ) : ℕ :=
  if i = 1 then 2229275 else if i = 2 then 2308037 else if i = 3 then 2347417
  else if i = 4 then 2369894 else if i = 5 then 2386798 else 1526121

def cut99_2411 (i : ℕ) : ℕ := 903274192 - rhs99_2411 i

def fixedB99 (i : ℕ) : ℕ :=
  if i = 1 then 102 else if i = 2 then 108 else if i = 3 then 111
  else if i = 4 then 113 else if i = 5 then 115 else 67

def fixedJ99 (i : ℕ) : ℕ :=
  if i = 1 then 28 else if i = 2 then 30 else if i = 3 then 31
  else if i = 4 then 32 else if i = 5 then 32 else 18

def maxU99 : ℕ → ℕ → ℕ
  | 0, 1 => 13 | 0, 2 => 11 | 0, 3 => 9 | 0, 4 => 7 | 0, 5 => 4
  | 1, 1 => 29 | 1, 2 => 28 | 1, 3 => 27 | 1, 4 => 26 | 1, 5 => 24 | 1, 6 => 23
  | 1, 7 => 21 | 1, 8 => 18 | 1, 9 => 16 | 1, 10 => 13 | 1, 11 => 10 | 1, 12 => 7
  | 1, 13 => 4 | 1, 14 => 1
  | 2, 1 => 32 | 2, 2 => 31 | 2, 3 => 30 | 2, 4 => 28 | 2, 5 => 27 | 2, 6 => 26
  | 2, 7 => 24 | 2, 8 => 22 | 2, 9 => 19 | 2, 10 => 17 | 2, 11 => 14 | 2, 12 => 11
  | 2, 13 => 8 | 2, 14 => 5 | 2, 15 => 3
  | 3, 1 => 33 | 3, 2 => 32 | 3, 3 => 31 | 3, 4 => 30 | 3, 5 => 29 | 3, 6 => 27
  | 3, 7 => 25 | 3, 8 => 24 | 3, 9 => 21 | 3, 10 => 19 | 3, 11 => 16 | 3, 12 => 13
  | 3, 13 => 11 | 3, 14 => 8 | 3, 15 => 5 | 3, 16 => 3
  | 4, 1 => 34 | 4, 2 => 33 | 4, 3 => 32 | 4, 4 => 31 | 4, 5 => 29 | 4, 6 => 28
  | 4, 7 => 26 | 4, 8 => 25 | 4, 9 => 22 | 4, 10 => 20 | 4, 11 => 17 | 4, 12 => 15
  | 4, 13 => 12 | 4, 14 => 9 | 4, 15 => 7 | 4, 16 => 4 | 4, 17 => 2
  | 5, 1 => 35 | 5, 2 => 34 | 5, 3 => 33 | 5, 4 => 31 | 5, 5 => 30 | 5, 6 => 29
  | 5, 7 => 27 | 5, 8 => 25 | 5, 9 => 23 | 5, 10 => 21 | 5, 11 => 18 | 5, 12 => 16
  | 5, 13 => 13 | 5, 14 => 10 | 5, 15 => 8 | 5, 16 => 5 | 5, 17 => 3
  | _, _ => 0

def jointSlots99 (a d u : ℕ) : ℕ := (15206 - u) * (5671 - d) * (1151 - a) ^ 2
def mixedCost99 (b j u n : ℕ) : ℕ := jointSlots99 (n * j / 2) (min 4520 (n * b)) (n * u)

private def sumLoop (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => sumLoop f n (acc + f n)

private theorem sumLoop_eq (f : ℕ → ℕ) (n acc : ℕ) :
    sumLoop f n acc = acc + ∑ k ∈ Finset.range n, f k := by
  induction n generalizing acc with
  | zero => simp [sumLoop]
  | succ n ih =>
    rw [sumLoop, ih, Finset.sum_range_succ]
    omega

def fast99 (b j u : ℕ) : ℕ := sumLoop (fun k => mixedCost99 b j u (1 + k)) 1150 0

theorem fast99_eq_sum (b j u : ℕ) :
    fast99 b j u = ∑ k ∈ Finset.range 1150, mixedCost99 b j u (1 + k) := by
  unfold fast99
  rw [sumLoop_eq, Nat.zero_add]

abbrev Accepted2411 (cut charge : ℕ) : Prop :=
  893904219 ≤ cut ∧ cut ≤ 904081950 ∧
  7233 * charge + 1 + 262144 * (15206 * 10861479166272) + 2411 * 633415345784184101 ≤
    15206 * ((cut - 893904219 + 2300 * 2411) * 7512946471 + 11226084124875 +
      (131071 + 2411) * 21445461275685)

theorem firstLayer_arith_2411 (h : ℕ) (hh : h ≤ 2411) :
    1 + 262144 * (10691 * 10861223999654) + h * 452959190847473177 ≤
      10691 * ((900099654 - 889841018 + 2282 * h) * 7471877640 +
        11163118756200 + (131071 + h) * 21213217036380) := by
  omega

theorem main_accepted_2411 (i : Fin 6) : Accepted2411 (cut99_2411 i.val) (req99 i.val) := by
  fin_cases i <;> decide +kernel

theorem cut99_le_0 (i : Fin 6) : cut99_2411 i.val ≤ cut99_2411 0 := by
  fin_cases i <;> decide

theorem tax99_sizes_2411 (i : Fin 6) :
    48437 * (15206 * 21445461275685) < (7233 * req99 i.val + 1) * (fixedB99 i.val + 1) ∧
    48437 * (15206 * 6053692758425) < (7233 * req99 i.val + 1) * (fixedJ99 i.val + 1) := by
  fin_cases i <;> decide +kernel

theorem tax99_plain_2411 :
    7233 * (15206 * 21445461275685) < (7233 * req99 0 + 1) * 11 ∧
    7233 * (15206 * 6053692758425) < (7233 * req99 0 + 1) * 3 ∧
    7233 * 868523771349092665 < (7233 * req99 0 + 1) * 27 := by
  decide +kernel

theorem tax99_maxB_2411 (i : Fin 6) :
    7233 * (15206 * 21445461275685) < (7233 * req99 i.val + 1) * 18 ∧
    7233 * 868523771349092665 < (7233 * req99 i.val + 1) * 46 := by
  fin_cases i <;> decide +kernel

theorem stop99_2411_0 : ∀ b : Fin 17, fast99 b.val 2 (maxU99 0 (b.val + 1) + 1) ≤ req99 0 := by decide +kernel
theorem stop99_2411_1 : ∀ b : Fin 17, fast99 b.val 2 (maxU99 1 (b.val + 1) + 1) ≤ req99 1 := by decide +kernel
theorem stop99_2411_2 : ∀ b : Fin 17, fast99 b.val 2 (maxU99 2 (b.val + 1) + 1) ≤ req99 2 := by decide +kernel
theorem stop99_2411_3 : ∀ b : Fin 17, fast99 b.val 2 (maxU99 3 (b.val + 1) + 1) ≤ req99 3 := by decide +kernel
theorem stop99_2411_4 : ∀ b : Fin 17, fast99 b.val 2 (maxU99 4 (b.val + 1) + 1) ≤ req99 4 := by decide +kernel
theorem stop99_2411_5 : ∀ b : Fin 17, fast99 b.val 2 (maxU99 5 (b.val + 1) + 1) ≤ req99 5 := by decide +kernel

abbrev conditions99_2411 (a u i r n c t : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ 5 ∧ 0 < r ∧ K99 i ≤ r * n ∧
  176132545 + (6820 * u + a * 15205) * n ≤ largeMax99 i ∧
  59558500 + (2300 * u + 2 * 15205) * n ≤ largeIdx99 i ∧
  Accepted2411 t c ∧ t + 48437 * (r - 1) < 903274192 ∧
  fast99 (a - 1) 2 u ≤ c ∧
  fast99 (a - 1) 4 (u + 1) ≤ req99 i ∧
  fast99 (a - 1) 3 (u + 1 + (88 - fixedJ99 i) / 3) ≤ req99 i

def Ticket99_2411 (a u : ℕ) : Prop :=
  ∃ i r n c t, conditions99_2411 a u i r n c t ∧
    ∀ B : ℕ, 1 ≤ B → B ≤ 17 → fixedB99 i + 2 * (B - a) * (maxU99 i B - u) ≤ 342

private theorem ticket_of_check {a u i r n c t : ℕ}
    (hc : conditions99_2411 a u i r n c t)
    (hB : ∀ k : Fin 17, fixedB99 i + 2 * (k.val + 1 - a) * (maxU99 i (k.val + 1) - u) ≤ 342) :
    Ticket99_2411 a u := by
  refine ⟨i, r, n, c, t, hc, fun B h1 h17 => ?_⟩
  have hk := hB ⟨B - 1, by omega⟩
  dsimp only at hk
  rwa [show B - 1 + 1 = B by omega] at hk

private abbrev maxT (r : ℕ) : ℕ := 903274191 - 48437 * (r - 1)

-- All 44 Checks99_1..5 tickets verified at h = 2411, A = 179,506
theorem ticket_1_1  : Ticket99_2411 1 1  := ticket_of_check (i:=1) (r:=18) (n:=1119) (c:=42944261489245750) (t:=maxT 18) (by decide +kernel) (by decide +kernel)
theorem ticket_1_2  : Ticket99_2411 1 2  := ticket_of_check (i:=1) (r:=19) (n:=1060) (c:=42114832198847350) (t:=maxT 19) (by decide +kernel) (by decide +kernel)
theorem ticket_1_3  : Ticket99_2411 1 3  := ticket_of_check (i:=1) (r:=20) (n:=1007) (c:=41285402908448950) (t:=maxT 20) (by decide +kernel) (by decide +kernel)
theorem ticket_1_4  : Ticket99_2411 1 4  := ticket_of_check (i:=1) (r:=22) (n:=916)  (c:=40455973618050550) (t:=maxT 22) (by decide +kernel) (by decide +kernel)
theorem ticket_1_5  : Ticket99_2411 1 5  := ticket_of_check (i:=1) (r:=23) (n:=876)  (c:=39626544327652150) (t:=maxT 23) (by decide +kernel) (by decide +kernel)
theorem ticket_1_6  : Ticket99_2411 1 6  := ticket_of_check (i:=1) (r:=24) (n:=840)  (c:=38797115037253750) (t:=maxT 24) (by decide +kernel) (by decide +kernel)
theorem ticket_2_1  : Ticket99_2411 2 1  := ticket_of_check (i:=1) (r:=21) (n:=959)  (c:=40787599127007670) (t:=maxT 21) (by decide +kernel) (by decide +kernel)
theorem ticket_2_2  : Ticket99_2411 2 2  := ticket_of_check (i:=1) (r:=22) (n:=916)  (c:=40025507084633590) (t:=maxT 22) (by decide +kernel) (by decide +kernel)
theorem ticket_2_3  : Ticket99_2411 2 3  := ticket_of_check (i:=1) (r:=23) (n:=876)  (c:=39263415042259510) (t:=maxT 23) (by decide +kernel) (by decide +kernel)
theorem ticket_2_4  : Ticket99_2411 2 4  := ticket_of_check (i:=1) (r:=24) (n:=840)  (c:=38501322999885430) (t:=maxT 24) (by decide +kernel) (by decide +kernel)
theorem ticket_3_1  : Ticket99_2411 3 1  := ticket_of_check (i:=1) (r:=24) (n:=840)  (c:=38630936764769590) (t:=maxT 24) (by decide +kernel) (by decide +kernel)

theorem ticket_1_7  : Ticket99_2411 1 7  := ticket_of_check (i:=2) (r:=25) (n:=835)  (c:=37967685746855350) (t:=maxT 25) (by decide +kernel) (by decide +kernel)
theorem ticket_1_8  : Ticket99_2411 1 8  := ticket_of_check (i:=2) (r:=26) (n:=802)  (c:=37138256456456950) (t:=maxT 26) (by decide +kernel) (by decide +kernel)
theorem ticket_1_9  : Ticket99_2411 1 9  := ticket_of_check (i:=2) (r:=27) (n:=773)  (c:=36308827166058550) (t:=maxT 27) (by decide +kernel) (by decide +kernel)
theorem ticket_2_5  : Ticket99_2411 2 5  := ticket_of_check (i:=2) (r:=25) (n:=835)  (c:=37739230957511350) (t:=maxT 25) (by decide +kernel) (by decide +kernel)
theorem ticket_2_6  : Ticket99_2411 2 6  := ticket_of_check (i:=2) (r:=26) (n:=802)  (c:=36977138915137270) (t:=maxT 26) (by decide +kernel) (by decide +kernel)
theorem ticket_2_7  : Ticket99_2411 2 7  := ticket_of_check (i:=2) (r:=27) (n:=773)  (c:=36215046872763190) (t:=maxT 27) (by decide +kernel) (by decide +kernel)
theorem ticket_3_2  : Ticket99_2411 3 2  := ticket_of_check (i:=2) (r:=25) (n:=835)  (c:=37936181970419830) (t:=maxT 25) (by decide +kernel) (by decide +kernel)
theorem ticket_3_3  : Ticket99_2411 3 3  := ticket_of_check (i:=2) (r:=26) (n:=802)  (c:=37241427176070070) (t:=maxT 26) (by decide +kernel) (by decide +kernel)
theorem ticket_3_4  : Ticket99_2411 3 4  := ticket_of_check (i:=2) (r:=27) (n:=773)  (c:=36546672381720310) (t:=maxT 27) (by decide +kernel) (by decide +kernel)
theorem ticket_3_5  : Ticket99_2411 3 5  := ticket_of_check (i:=2) (r:=28) (n:=745)  (c:=35851917587370550) (t:=maxT 28) (by decide +kernel) (by decide +kernel)
theorem ticket_4_1  : Ticket99_2411 4 1  := ticket_of_check (i:=2) (r:=27) (n:=773)  (c:=36474274402531510) (t:=maxT 27) (by decide +kernel) (by decide +kernel)
theorem ticket_4_2  : Ticket99_2411 4 2  := ticket_of_check (i:=2) (r:=28) (n:=745)  (c:=35846856856206070) (t:=maxT 28) (by decide +kernel) (by decide +kernel)

theorem ticket_1_10 : Ticket99_2411 1 10 := ticket_of_check (i:=3) (r:=28) (n:=758)  (c:=35479397875660150) (t:=maxT 28) (by decide +kernel) (by decide +kernel)
theorem ticket_1_11 : Ticket99_2411 1 11 := ticket_of_check (i:=3) (r:=29) (n:=732)  (c:=34649968585261750) (t:=maxT 29) (by decide +kernel) (by decide +kernel)
theorem ticket_2_8  : Ticket99_2411 2 8  := ticket_of_check (i:=3) (r:=28) (n:=758)  (c:=35452954830389110) (t:=maxT 28) (by decide +kernel) (by decide +kernel)
theorem ticket_2_9  : Ticket99_2411 2 9  := ticket_of_check (i:=3) (r:=29) (n:=732)  (c:=34690862788015030) (t:=maxT 29) (by decide +kernel) (by decide +kernel)
theorem ticket_3_6  : Ticket99_2411 3 6  := ticket_of_check (i:=3) (r:=29) (n:=732)  (c:=35157162793020790) (t:=maxT 29) (by decide +kernel) (by decide +kernel)
theorem ticket_4_3  : Ticket99_2411 4 3  := ticket_of_check (i:=3) (r:=28) (n:=758)  (c:=35219439309880630) (t:=maxT 28) (by decide +kernel) (by decide +kernel)
theorem ticket_4_4  : Ticket99_2411 4 4  := ticket_of_check (i:=3) (r:=29) (n:=732)  (c:=34592021763555190) (t:=maxT 29) (by decide +kernel) (by decide +kernel)
theorem ticket_5_1  : Ticket99_2411 5 1  := ticket_of_check (i:=3) (r:=30) (n:=707)  (c:=34317612950184566) (t:=maxT 30) (by decide +kernel) (by decide +kernel)

theorem ticket_1_12 : Ticket99_2411 1 12 := ticket_of_check (i:=4) (r:=30) (n:=714)  (c:=33820539294863350) (t:=maxT 30) (by decide +kernel) (by decide +kernel)
theorem ticket_2_10 : Ticket99_2411 2 10 := ticket_of_check (i:=4) (r:=30) (n:=714)  (c:=33928770745640950) (t:=maxT 30) (by decide +kernel) (by decide +kernel)
theorem ticket_3_7  : Ticket99_2411 3 7  := ticket_of_check (i:=4) (r:=29) (n:=739)  (c:=34462407998671030) (t:=maxT 29) (by decide +kernel) (by decide +kernel)
theorem ticket_3_8  : Ticket99_2411 3 8  := ticket_of_check (i:=4) (r:=30) (n:=714)  (c:=33767653204321270) (t:=maxT 30) (by decide +kernel) (by decide +kernel)
theorem ticket_4_5  : Ticket99_2411 4 5  := ticket_of_check (i:=4) (r:=30) (n:=714)  (c:=33964604217229750) (t:=maxT 30) (by decide +kernel) (by decide +kernel)
theorem ticket_5_2  : Ticket99_2411 5 2  := ticket_of_check (i:=4) (r:=30) (n:=714)  (c:=33757532578250502) (t:=maxT 30) (by decide +kernel) (by decide +kernel)

theorem ticket_1_13 : Ticket99_2411 1 13 := ticket_of_check (i:=5) (r:=31) (n:=696)  (c:=32991110004464950) (t:=maxT 31) (by decide +kernel) (by decide +kernel)
theorem ticket_2_11 : Ticket99_2411 2 11 := ticket_of_check (i:=5) (r:=31) (n:=696)  (c:=33166678703266870) (t:=maxT 31) (by decide +kernel) (by decide +kernel)
theorem ticket_3_9  : Ticket99_2411 3 9  := ticket_of_check (i:=5) (r:=31) (n:=696)  (c:=33072898409971510) (t:=maxT 31) (by decide +kernel) (by decide +kernel)
theorem ticket_4_6  : Ticket99_2411 4 6  := ticket_of_check (i:=5) (r:=31) (n:=696)  (c:=33337186670904310) (t:=maxT 31) (by decide +kernel) (by decide +kernel)
theorem ticket_4_7  : Ticket99_2411 4 7  := ticket_of_check (i:=5) (r:=32) (n:=674)  (c:=32709769124578870) (t:=maxT 32) (by decide +kernel) (by decide +kernel)
theorem ticket_5_3  : Ticket99_2411 5 3  := ticket_of_check (i:=5) (r:=31) (n:=696)  (c:=33197452206316438) (t:=maxT 31) (by decide +kernel) (by decide +kernel)
theorem ticket_5_4  : Ticket99_2411 5 4  := ticket_of_check (i:=5) (r:=32) (n:=674)  (c:=32637371834382374) (t:=maxT 32) (by decide +kernel) (by decide +kernel)

theorem all_primary_tickets_2411 (b u : ℕ) (hb : 1 ≤ b) (hb5 : b ≤ 5)
    (hu : 1 ≤ u) (humax : u ≤ maxU99 0 b) : Ticket99_2411 b u := by
  interval_cases b
  · change u ≤ 13 at humax
    interval_cases u
    · exact ticket_1_1
    · exact ticket_1_2
    · exact ticket_1_3
    · exact ticket_1_4
    · exact ticket_1_5
    · exact ticket_1_6
    · exact ticket_1_7
    · exact ticket_1_8
    · exact ticket_1_9
    · exact ticket_1_10
    · exact ticket_1_11
    · exact ticket_1_12
    · exact ticket_1_13
  · change u ≤ 11 at humax
    interval_cases u
    · exact ticket_2_1
    · exact ticket_2_2
    · exact ticket_2_3
    · exact ticket_2_4
    · exact ticket_2_5
    · exact ticket_2_6
    · exact ticket_2_7
    · exact ticket_2_8
    · exact ticket_2_9
    · exact ticket_2_10
    · exact ticket_2_11
  · change u ≤ 9 at humax
    interval_cases u
    · exact ticket_3_1
    · exact ticket_3_2
    · exact ticket_3_3
    · exact ticket_3_4
    · exact ticket_3_5
    · exact ticket_3_6
    · exact ticket_3_7
    · exact ticket_3_8
    · exact ticket_3_9
  · change u ≤ 7 at humax
    interval_cases u
    · exact ticket_4_1
    · exact ticket_4_2
    · exact ticket_4_3
    · exact ticket_4_4
    · exact ticket_4_5
    · exact ticket_4_6
    · exact ticket_4_7
  · change u ≤ 4 at humax
    interval_cases u
    · exact ticket_5_1
    · exact ticket_5_2
    · exact ticket_5_3
    · exact ticket_5_4

#print axioms main_accepted_2411
#print axioms tax99_sizes_2411
#print axioms all_primary_tickets_2411

end Koala6993.BankTaxChecks2411
