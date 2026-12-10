import ProximityPrize.SubmissionBinaryLower.LargeGapCover6410_Core
import ProximityPrize.SubmissionBinaryLower.ScalarEquation
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410LargeGapScalar

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6402DimensionBudget B6402ResidualGap B6402LocalMoments BinaryWeightedMultiplicity
open B6407HybridP64 (linePow eval_linePow)
open B6410HybridP64 (arklibBoundPowQ)
open B6401FactorBound (cLiftZ evalZContact_cLiftZ G_val)
open B6410LargeGap
open P64Caps.Weighted
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem charge_gap_s (W : ℕ) (k : I → ℕ) (S : Finset I) :
    (W : ℤ) - (wY - 1 : ℕ) - (∑ i ∈ S, charge (k i)) = G_val W k S := by
  have hsum : (∑ i ∈ S, charge (k i)) =
      (((S.filter fun i => k i = 1).card + 3 * (S.filter fun i => k i = 2).card +
        5 * (S.filter fun i => 3 ≤ k i).card : ℕ) : ℤ) -
      ((S.filter fun i => k i = 0).card : ℤ) := by
    have term (i : I) : charge (k i) = (if k i = 1 then (1 : ℤ) else 0) + (if k i = 2 then 3 else 0) +
        (if 3 ≤ k i then 5 else 0) - (if k i = 0 then 1 else 0) := by
      unfold charge; split_ifs <;> omega
    simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  unfold G_val
  omega

private theorem arklibBoundPowQ_one_ge {deg height : ℕ} (hdeg : 1 ≤ deg) :
    ((1048576 * deg : ℕ) : ℚ) ≤ arklibBoundPowQ 1 deg height := by
  unfold arklibBoundPowQ B6407HybridP64.arklibBoundPowQ
  have h1 : (0 : ℚ) ≤ 2 * (deg : ℚ) - 1 := by
    have : (1 : ℚ) ≤ (deg : ℚ) := by exact_mod_cast hdeg
    linarith
  have h2 : (0 : ℚ) ≤ (height : ℚ) := by positivity
  have h3 : (0 : ℚ) ≤ ((N - wY : ℕ) : ℚ) / ((B6407HybridP64.A - wY : ℕ) : ℚ) := by positivity
  have h4 : (0 : ℚ) ≤ 1 + (2 * (wY : ℚ) - 1) * (2 * (deg : ℚ) - 1) + 2 * ((deg - (2 * wY + 1) : ℕ) : ℚ) := by
    have hw : (0 : ℚ) ≤ 2 * (wY : ℚ) - 1 := by norm_num [wY]
    have hrem : (0 : ℚ) ≤ 2 * ((deg - (2 * wY + 1) : ℕ) : ℚ) := by positivity
    nlinarith
  have hterm1 : (0 : ℚ) ≤ (2 * (deg : ℚ) - 1) * (height : ℚ) := mul_nonneg h1 h2
  have hterm2 : (0 : ℚ) ≤ (((N - wY : ℕ) : ℚ) / ((B6407HybridP64.A - wY : ℕ) : ℚ)) *
      ((1 : ℚ) * (deg : ℚ) + (height : ℚ) *
        (1 + (2 * (wY : ℚ) - 1) * (2 * (deg : ℚ) - 1) + 2 * ((deg - (2 * wY + 1) : ℕ) : ℚ))) := by
    apply mul_nonneg h3
    have hd0 : (0 : ℚ) ≤ (deg : ℚ) := by positivity
    nlinarith
  have htail : ((1048576 * deg : ℕ) : ℚ) = (1 : ℚ) * ((N - wY - 1 : ℕ) : ℚ) * (deg : ℚ) := by
    have hval : N - wY - 1 = 1048576 := by decide
    rw [hval]; push_cast; ring
  linarith

private theorem endpoint_budget_s {p : Plan} {H : ℕ} {d : Dual}
    (valid : Endpoint p 1 H d) (k : I → ℕ) (small : ∀ i, k i ≤ 3)
    (S : Finset I) (forced : ∀ i, k i = 3 → i ∈ S)
    (ncap : (Finset.univ.filter fun i => k i = 3).card ≤ 13553)
    (many : 1482108 ≤ S.card)
    (chargeCap : (∑ i ∈ S, charge (k i)) ≤ (p.upper : ℤ) - 1048574 - p.gap) :
    (∑ i, cost p 1 H (k i)) < capacity p 1 H := by
  let c := d.ceiling
  let s : ℤ := d.saving
  let l : ℤ := d.slope
  let a : ℤ := d.third
  have one (i : I) :
      12 * cost p 1 H (k i) ≤
        c + (if i ∈ S then -s + l * charge (k i) else 0) + (if k i = 3 then a else 0) := by
    by_cases hi : i ∈ S
    · have h := valid.2.1 ⟨k i, by have := small i; omega⟩
      simp only [hi, ite_true] at ⊢
      dsimp only at h
      linarith only [h]
    · have h₃ : k i ≠ 3 := fun e => hi (forced i e)
      have h := valid.1 ⟨k i, by have := small i; omega⟩
      simpa [c, hi, h₃] using h
  have fitSum : (∑ i : I, if i ∈ S then -s + l * charge (k i) else 0) =
      (S.card : ℤ) * (-s) + l * (∑ i ∈ S, charge (k i)) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have thirdSum : (∑ i : I, if k i = 3 then a else 0) =
      ((Finset.univ.filter fun i => k i = 3).card : ℤ) * a := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset I)) => one i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, fitSum, thirdSum] at sum
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, BinaryIRSProfile.card_index] at sum
  have fs : (1482108 : ℤ) ≤ S.card := by exact_mod_cast many
  have nc : ((Finset.univ.filter fun i => k i = 3).card : ℤ) ≤ 13553 := by exact_mod_cast ncap
  have e := valid.2.2
  change (2097152 : ℤ) * c - 1482108 * s + l * ((p.upper : ℤ) - 1048574 - p.gap) + 13553 * a <
    12 * capacity p 1 H at e
  change 12 * (∑ i, cost p 1 H (k i)) ≤ (2097152 : ℤ) * c + ((S.card : ℤ) * (-s) +
    l * (∑ i ∈ S, charge (k i))) + ((Finset.univ.filter fun i => k i = 3).card : ℤ) * a at sum
  nlinarith only [sum, e, mul_le_mul_of_nonneg_right fs (show 0 ≤ s by positivity),
    mul_le_mul_of_nonneg_left chargeCap (show 0 ≤ l by positivity),
    mul_le_mul_of_nonneg_right nc (show 0 ≤ a by positivity)]

private theorem height_budget_s {p : Plan} {H : ℕ} (height : H ≤ 194 * 1)
    (k : I → ℕ)
    (lo : (∑ i, cost p 1 0 (k i)) < capacity p 1 0)
    (hi : (∑ i, cost p 1 (194 * 1) (k i)) < capacity p 1 (194 * 1)) :
    (∑ i, cost p 1 H (k i)) < capacity p 1 H := by
  have capEq : (194 : ℤ) * capacity p 1 H = (194 - (H : ℤ)) * capacity p 1 0 +
      (H : ℤ) * capacity p 1 (194 * 1) := by unfold capacity; push_cast; ring
  have costEq (i : I) : (194 : ℤ) * cost p 1 H (k i) =
      (194 - (H : ℤ)) * cost p 1 0 (k i) + (H : ℤ) * cost p 1 (194 * 1) (k i) := by
    unfold cost; dsimp only; push_cast; ring
  have sumEq := Finset.sum_congr (s₁ := (Finset.univ : Finset I)) rfl (fun i _ => costEq i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at sumEq
  by_contra! h
  have impossible := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℤ) ≤ 194)
  rw [sumEq, capEq] at impossible
  have a : 0 ≤ 194 - (H : ℤ) := by omega
  have b : 0 ≤ (H : ℤ) := by positivity
  rcases (show 0 < 194 - (H : ℤ) ∨ 0 < (H : ℤ) by omega) with z | z
  · exact not_lt_of_ge impossible (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left lo z) (mul_le_mul_of_nonneg_left hi.le b))
  · exact not_lt_of_ge impossible (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left lo.le a) (mul_lt_mul_of_pos_left hi z))

theorem scalar_of_ticket {u : I → K} {F₀ : ContactPoly K}
    (p : Plan) (l h : Dual) (checked : Ticket p 1 199999000000000000 l h)
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : wYZ 1 f.F ≤ 192)
    (low : p.lower ≤ f.WF) (high : f.WF ≤ p.upper)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 13553)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1482108 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, (p.gap : ℤ) ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 200_000_000_000 := by
  obtain ⟨dm, ps, time, gcap, lcap, load, ep0, ep1, price⟩ := checked
  by_cases empty : S.Nonempty
  · obtain ⟨P₀, hP₀⟩ := empty
    let H := mixed 1 f.F
    let T := p.time * 1
    have hh : H ≤ 194 * 1 := height_of_seed (Or.inl rfl) f.F f.slope seed
    have ht : H ≤ T := hh.trans time
    have kcap i : f.k i ≤ 3 :=
      BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
    have chargeCap : (∑ i ∈ Az P₀, charge (f.k i)) ≤ (p.upper : ℤ) - 1048574 - p.gap := by
      have g := gap P₀ hP₀
      rw [← charge_gap_s] at g
      norm_num [wY] at g
      omega
    have el := endpoint_budget_s ep0 f.k kcap (Az P₀) (forced P₀ hP₀) ncap (many P₀ hP₀) chargeCap
    have eh := endpoint_budget_s ep1 f.k kcap (Az P₀) (forced P₀ hP₀) ncap (many P₀ hP₀) chargeCap
    have mid := height_budget_s hh f.k el eh
    have gc : 1 * (p.weight / (wY - 1)) ≤ T - H + 1 := by omega
    have lc i : 1 * (p.s + 2 * mult p.m p.tilt (f.k i)) ≤ T - H + 1 := by
      have y : mult p.m p.tilt (f.k i) ≤ p.m + 2 * p.tilt := by
        unfold mult
        have t := Nat.mul_le_mul_right p.tilt (Nat.sub_le 3 (min (f.k i) 3))
        omega
      omega
    have eq (i : I) : cost p 1 H (f.k i) =
        localSize (mult p.m p.tilt (f.k i)) p.s 1 T -
          localSize (mult p.m p.tilt (f.k i) - f.k i) (p.s - 1) 1 (T - H) := by
      unfold cost localSize
      simp only [fmR_eq, fmL_eq, Nat.cast_sub ht]
      rfl
    have ce : capacity p 1 H = sourceSize wY p.weight p.s 1 T -
        sourceSize wY (p.weight - p.lower) (p.s - 1) 1 (T - H) := by
      unfold capacity sourceSize
      simp only [fmE_eq, fmG_eq, Nat.cast_sub ht]
      rfl
    rw [ce] at mid
    simp only [eq] at mid
    have cf := BinaryHighFactor6410.source_mono (d := p.s - 1) (q := 1) (T := T - H)
      (by decide : 1 < wY) (Nat.sub_le_sub_left low p.weight)
      ((Nat.mul_le_mul_left 1 (Nat.div_le_div_right (Nat.sub_le p.weight p.lower))).trans gc)
    have budget : _ < sourceSize wY p.weight p.s 1 T -
        sourceSize wY (p.weight - f.WF) (p.s - 1) 1 (T - H) :=
      mid.trans_le (sub_le_sub_left cf _)
    let offset : ℤ := (f.WF : ℤ) - (wY - 1 : ℕ)
    have load' : (p.weight : ℤ) < (2 * (p.m : ℤ) + 3 * p.tilt) * 1482108 - p.tilt * (offset - p.gap) := by
      have e : offset - p.gap ≤ (p.upper : ℤ) - 1048574 - p.gap := by unfold offset; norm_num [wY]; omega
      exact load.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left e (by positivity)) _)
    let Gmax : ℤ := offset + 2097152
    obtain ⟨G, proper, gW, gT, _, each⟩ :=
      resultant_for_slot (by decide : 1 < wY) ps ht dm BinaryIRSProfile.domain
        (linePow u (fun _ => 0) 1) (B6407HybridP64.linePow_natDegree_le u (fun _ => 0) 1) f.k f.fc f.F f.eq
        f.fw rfl f.slope f.invariant f.irreducible f.lifted f.ord f.exactOrd
        gc lc budget offset (p.gap : ℤ) Gmax load'
    let R := resultant f.F G 1 p.s
    have wt₀ := weightedSupportDegree_resultant_le f.F G wY f.WF p.weight 1 p.s f.fw.le gW
      (by simpa using f.lower)
    have wt : weightedSupportDegree R wY ≤ p.weight + p.s * (p.upper - 1048574) := by
      have b : p.weight + p.s * (f.WF - (wY - 1)) ≤ p.weight + p.s * (p.upper - 1048574) := by
        rw [show wY - 1 = 1048574 by decide]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left p.s (Nat.sub_le_sub_right high 1048574)) p.weight
      have wt₁ : weightedSupportDegree R wY ≤ p.weight + p.s * (f.WF - (wY - 1)) := by
        simpa only [R, Nat.one_mul] using wt₀
      exact wt₁.trans b
    have degree : R.natDegree ≤ p.degree := by
      have c := coeffWeight_le_of_ne R wY R.natDegree
        (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr proper)
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 1048575)).mpr
      rw [Nat.mul_comm R.natDegree]
      exact (Nat.le_add_left _ _).trans (c.trans wt)
    have hcap j a : ((R.coeff j).coeff a).natDegree ≤ p.price 1 := by
      by_cases zero : (R.coeff j).coeff a = 0
      · simp [zero]
      have r := B6402RegularSystem.resultant_weight f.F G 1 H T p.s le_rfl gT a j
        ((R.coeff j).coeff a).natDegree
        (by change ((R.coeff j).coeff a).coeff ((R.coeff j).coeff a).natDegree ≠ 0
            rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr zero)
      simp only [zero_mul, zero_add, one_mul] at r
      have upper' := Nat.mul_le_mul_left p.s hh
      unfold Plan.price
      dsimp [T] at r
      omega
    have hpriceH : p.price 1 ≤ 199999000000000000 := by
      exact_mod_cast (le_max_left (p.price 1 : ℚ) _).trans price
    have hroom : (∅ : Finset K).card + p.price 1 < Fintype.card K := by
      rw [Finset.card_empty, zero_add, BF64.card_ext3]
      exact hpriceH.trans_lt (by norm_num)
    have hdeg_le : p.degree ≤ 200_000_000_000 := by
      rcases Nat.eq_zero_or_pos p.degree with h0 | hpos
      · omega
      · have h1 : 1048576 * p.degree ≤ 199999000000000000 := by
          exact_mod_cast (arklibBoundPowQ_one_ge (height := p.price 1) hpos).trans
            ((le_max_right (p.price 1 : ℚ) _).trans price)
        omega
    have van (z : K) (_ : z ∉ (∅ : Finset K)) (P : K[X]) (hP : P ∈ S) :
        BCHKSSubstitutionVanish.triEval R z P = 0 := by
      have e : p.gap ≤ offset - ∑ i ∈ Az P, charge (f.k i) :=
        (charge_gap_s f.WF f.k (Az P)).symm ▸ gap P hP
      have upper' : offset - ∑ i ∈ Az P, charge (f.k i) ≤ Gmax := by
        have c := (BinaryHighFactor6410.charge_window f.k (Az P)).2
        unfold Gmax; norm_num [N] at c; omega
      have hvanF : evalContact (evalZContact f.F z) P = 0 := by
        rw [lift, evalZContact_cLiftZ]; exact onF P hP
      exact (each z P (Az P) (deg P hP) (many P hP)
        (fun i hi => by rw [eval_linePow]; simpa using agree P hP i hi)
        hvanF e upper').1
    exact (B6402ScalarEquation.count R proper (p.price 1) hcap ∅ hroom S van).trans (degree.trans hdeg_le)
  · rw [Finset.not_nonempty_iff_eq_empty.mp empty, Finset.card_empty]
    exact Nat.zero_le _

end ProximityPrize.SubmissionBinaryLower.B6410LargeGapScalar
