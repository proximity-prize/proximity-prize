import ProximityPrize.SubmissionBinaryLower.LowTangentNative6407
import ProximityPrize.SubmissionBinaryLower.TangentGenericSupply6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedProfile6407
import ProximityPrize.SubmissionBinaryLower.NativeDenominatorProtocol6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceLowRepresentative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6418LowTangentThird

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders B6402HardFactor B6402MixedDegree B6407Table4Common
open B6407NativeLabelAssembly B6407TangentInterpolation B6407LowTangent B6407Prefix
open B6401ListAndMCA (evalZBiPoly)
open B6407GradedTailBox (InBox Box box_pow exists_interpolant_with_tail_boxes)
open B6407GradedTailSource (Columns poly polyLinear poly_injective poly_degree poly_solve_degrees shifted_seed_cap)
open B6407GradedTailInterpolation (OrdRows ord_row_count order_from_rows)
open B6407OffPlaneTangent (initial initial_coeff initial_degree)
open B6407MixedTotal (three)
open B6407HybridP64 (A linePow eval_linePow)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

abbrev multiplicity : ℕ := 26600
abbrev thirdBoost : ℕ := 9576
abbrev baseSpatial : ℕ := 39404867599
abbrev ordinate : ℕ := 37579
abbrev priceWeight : ℕ := 39644267599
abbrev priceGap : ℕ := 115510499
abbrev seed (q : ℕ) : ℕ := 740000000 * q
abbrev coeffCap (q : ℕ) : ℕ := 45 * q

noncomputable def zeroSites {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter (fun i => f.k i = 0)

def TangentThirdCeiling {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  6 * (zeroSites f).card + 2 * (three f).card ≤ 52105

private theorem affine_sum (n : ℕ) (A0 B0 C0 D0 : ℤ) :
    6 * (∑ j ∈ Finset.range n, (A0 - B0 * j) * (C0 - D0 * j)) =
      6 * n * A0 * C0 - 3 * n * (n - 1) * (A0 * D0 + B0 * C0) + n * (n - 1) * (2 * n - 1) * B0 * D0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem sum6 (n A0 B0 C0 D0 : ℕ) (hB : ∀ j < n, B0 * j ≤ A0) (hD : ∀ j < n, D0 * j ≤ C0) :
    6 * ((∑ j ∈ Finset.range n, (A0 - B0 * j) * (C0 - D0 * j) : ℕ) : ℤ) =
      6 * n * A0 * C0 - 3 * n * (n - 1) * (A0 * D0 + B0 * C0) + n * (n - 1) * (2 * n - 1) * B0 * D0 := by
  have eq : ((∑ j ∈ Finset.range n, (A0 - B0 * j) * (C0 - D0 * j) : ℕ) : ℤ) =
      ∑ j ∈ Finset.range n, ((A0 : ℤ) - B0 * j) * ((C0 : ℤ) - D0 * j) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have jn := Finset.mem_range.mp hj
    rw [Nat.cast_mul, Nat.cast_sub (hB j jn), Nat.cast_sub (hD j jn), Nat.cast_mul, Nat.cast_mul]
  rw [eq, affine_sum]

private def colsBase (q : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (ordinate + 1), (baseSpatial - 1048575 * j + 1) * (seed q - q * j + 1)

private def colsSlope (q : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (ordinate + 1), (seed q - q * j + 1)

private theorem price_colsBase (q : ℕ) (hq : q = 1 ∨ q = 2) :
    (colsBase q : ℤ) =
      if q = 1 then 547906150915903607761000 else 1095812301091380965704750 := by
  unfold colsBase
  have h := sum6 (ordinate + 1) (baseSpatial + 1) 1048575 (seed q + 1) q
    (by intro j hj; change j < 37580 at hj; change 1048575 * j ≤ 39404867600; omega)
    (by intro j hj; have e := Nat.mul_le_mul_left q (show j ≤ 740000000 by change j < 37580 at hj; omega)
        ; simpa [seed, mul_comm] using e.trans (Nat.le_add_right _ 1))
  have eq (j : ℕ) (hj : j ∈ Finset.range (ordinate + 1)) :
      (baseSpatial + 1 - 1048575 * j) * (seed q + 1 - q * j) =
        (baseSpatial - 1048575 * j + 1) * (seed q - q * j + 1) := by
    have je := Finset.mem_range.mp hj
    have t : q * j ≤ seed q := by
      simpa [seed, mul_comm] using Nat.mul_le_mul_left q (show j ≤ 740000000 by change j < 37580 at je; omega)
    have w : 1048575 * j ≤ baseSpatial := by change j < 37580 at je; change 1048575 * j ≤ 39404867599; omega
    have a : baseSpatial + 1 - 1048575 * j = baseSpatial - 1048575 * j + 1 := by omega
    have b : seed q + 1 - q * j = seed q - q * j + 1 := by omega
    rw [a, b]
  rw [Finset.sum_congr rfl eq] at h
  generalize (↑(∑ j ∈ Finset.range (ordinate + 1), (baseSpatial - 1048575 * j + 1) * (seed q - q * j + 1)) : ℤ) = v at h ⊢
  rcases hq with rfl | rfl <;> norm_num [seed, baseSpatial, ordinate] at h ⊢ <;> omega

private theorem price_colsSlope (q : ℕ) (hq : q = 1 ∨ q = 2) :
    (colsSlope q : ℤ) =
      if q = 1 then 27808493928170 else 55616987818760 := by
  unfold colsSlope
  have h := sum6 (ordinate + 1) 1 0 (seed q + 1) q
    (by intro _ _; omega)
    (by intro j hj; have e := Nat.mul_le_mul_left q (show j ≤ 740000000 by change j < 37580 at hj; omega)
        ; simpa [seed, mul_comm] using e.trans (Nat.le_add_right _ 1))
  have eq (j : ℕ) (hj : j ∈ Finset.range (ordinate + 1)) :
      (1 - 0 * j) * (seed q + 1 - q * j) = seed q - q * j + 1 := by
    have je := Finset.mem_range.mp hj
    have t : q * j ≤ seed q := by
      simpa [seed, mul_comm] using Nat.mul_le_mul_left q (show j ≤ 740000000 by change j < 37580 at je; omega)
    simp only [zero_mul, Nat.sub_zero, one_mul]
    omega
  rw [Finset.sum_congr rfl eq] at h
  generalize (↑(∑ j ∈ Finset.range (ordinate + 1), (seed q - q * j + 1)) : ℤ) = v at h ⊢
  rcases hq with rfl | rfl <;> norm_num [seed, ordinate] at h ⊢ <;> omega

private theorem cols_split (q c₃ : ℕ) :
    Fintype.card (Columns wY q (baseSpatial + thirdBoost * c₃) (seed q) ordinate) =
      colsBase q + thirdBoost * c₃ * colsSlope q := by
  unfold Columns
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => (baseSpatial + thirdBoost * c₃ - wY * j + 1) * (seed q - q * j + 1)) (ordinate + 1)]
  have eq (j : ℕ) (hj : j ∈ Finset.range (ordinate + 1)) :
      (baseSpatial + thirdBoost * c₃ - wY * j + 1) * (seed q - q * j + 1) =
        (baseSpatial - 1048575 * j + 1) * (seed q - q * j + 1) +
        thirdBoost * c₃ * (seed q - q * j + 1) := by
    have je := Finset.mem_range.mp hj
    have hw : 1048575 * j ≤ baseSpatial := by change j < 37580 at je; change 1048575 * j ≤ 39404867599; omega
    have hsub : baseSpatial + thirdBoost * c₃ - 1048575 * j + 1 =
        (baseSpatial - 1048575 * j + 1) + thirdBoost * c₃ := by omega
    change (baseSpatial + thirdBoost * c₃ - 1048575 * j + 1) * (seed q - q * j + 1) = _
    rw [hsub, add_mul]
  rw [Finset.sum_congr rfl eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

private theorem price_ordinary_m (q : ℕ) (hq : q = 1 ∨ q = 2) :
    (ordinaryCost multiplicity q (seed q) : ℤ) =
      if q = 1 then 261803905504464400 else 523607810655135500 := by
  unfold ordinaryCost
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (multiplicity - j) * (seed q - q * j + 1)) multiplicity]
  have qcap (j : ℕ) (hj : j < multiplicity) : q * j ≤ seed q := by
    simpa [seed, mul_comm] using Nat.mul_le_mul_left q (show j ≤ 740000000 by change j < 26600 at hj; omega)
  have h := sum6 multiplicity multiplicity 1 (seed q + 1) q
    (by intro j hj; simpa using hj.le) (by intro j hj; exact (qcap j hj).trans (Nat.le_add_right _ 1))
  simp only [one_mul] at h
  have eq (j : ℕ) (hj : j ∈ Finset.range multiplicity) :
      (multiplicity - j) * (seed q + 1 - q * j) = (multiplicity - j) * (seed q - q * j + 1) := by
    have e := qcap j (Finset.mem_range.mp hj)
    have b : seed q + 1 - q * j = seed q - q * j + 1 := by omega
    rw [b]
  rw [Finset.sum_congr rfl eq] at h
  generalize (↑(∑ j ∈ Finset.range multiplicity, (multiplicity - j) * (seed q - q * j + 1)) : ℤ) = v at h ⊢
  rcases hq with rfl | rfl <;> norm_num [seed, multiplicity] at h ⊢ <;> omega

private theorem price_ordinary_m3 (q : ℕ) (hq : q = 1 ∨ q = 2) :
    (ordinaryCost (multiplicity + thirdBoost) q (seed q) : ℤ) =
      if q = 1 then 484225596287898976 else 968451191921428376 := by
  unfold ordinaryCost
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (multiplicity + thirdBoost - j) * (seed q - q * j + 1)) (multiplicity + thirdBoost)]
  have qcap (j : ℕ) (hj : j < multiplicity + thirdBoost) : q * j ≤ seed q := by
    simpa [seed, mul_comm] using Nat.mul_le_mul_left q (show j ≤ 740000000 by change j < 36176 at hj; omega)
  have h := sum6 (multiplicity + thirdBoost) (multiplicity + thirdBoost) 1 (seed q + 1) q
    (by intro j hj; simpa using hj.le) (by intro j hj; exact (qcap j hj).trans (Nat.le_add_right _ 1))
  simp only [one_mul] at h
  have eq (j : ℕ) (hj : j ∈ Finset.range (multiplicity + thirdBoost)) :
      (multiplicity + thirdBoost - j) * (seed q + 1 - q * j) = (multiplicity + thirdBoost - j) * (seed q - q * j + 1) := by
    have e := qcap j (Finset.mem_range.mp hj)
    have b : seed q + 1 - q * j = seed q - q * j + 1 := by omega
    rw [b]
  rw [Finset.sum_congr rfl eq] at h
  generalize (↑(∑ j ∈ Finset.range (multiplicity + thirdBoost), (multiplicity + thirdBoost - j) * (seed q - q * j + 1)) : ℤ) = v at h ⊢
  rcases hq with rfl | rfl <;> norm_num [seed, multiplicity, thirdBoost] at h ⊢ <;> omega

private theorem price_marked (q : ℕ) (hq : q = 1 ∨ q = 2) :
    (markedCost multiplicity (seed q) : ℤ) =
      if q = 1 then 261807042353793300 else 523614084353793300 := by
  unfold markedCost
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (j + 1) * (seed q + 1)) multiplicity,
    ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_range_id]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rcases hq with rfl | rfl <;> norm_num [seed, multiplicity]

private theorem price_gain_1 (q : ℕ) (hq : q = 1 ∨ q = 2) :
    (multiplierGain multiplicity 1 (seed q) (coeffCap q) : ℤ) =
      if q = 1 then 130863306641765250 else 261726613106640500 := by
  let term (k : ℕ) := if 1 * (multiplicity - k) ≤ k then
    (k - 1 * (multiplicity - k) + 1) * (seed q - coeffCap q * (multiplicity - k) + 1) else 0
  change (↑(∑ k : Fin multiplicity, term k.val) : ℤ) = _
  rw [Fin.sum_univ_eq_sum_range term multiplicity]
  have split : (∑ k ∈ Finset.range multiplicity, term k) =
    (∑ k ∈ Finset.range 13300, term k) + ∑ j ∈ Finset.range 13300, term (13300 + j) :=
    Finset.sum_range_add term 13300 13300
  rw [split]
  have low : (∑ k ∈ Finset.range 13300, term k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have h := Finset.mem_range.mp hk
    unfold term
    rw [if_neg (by change ¬1 * (26600 - k) ≤ k; omega)]
  rw [low, zero_add, Nat.cast_sum]
  have sumRewrite :
      (∑ j ∈ Finset.range 13300,
        (↑(if 1 * (multiplicity - (13300 + j)) ≤ 13300 + j then
          (13300 + j - 1 * (multiplicity - (13300 + j)) + 1) * (seed q - coeffCap q * (multiplicity - (13300 + j)) + 1)
           else 0) : ℤ)) =
      ∑ j ∈ Finset.range 13300, (1 - (-2 : ℤ) * j) *
        (((seed q : ℤ) + 1 - (coeffCap q : ℤ) * 13300) - (-(coeffCap q : ℤ)) * j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have bound := Finset.mem_range.mp hj
    have e : 1 * (multiplicity - (13300 + j)) ≤ 13300 + j := by change 1 * (26600 - (13300 + j)) ≤ 13300 + j; omega
    have v : 13300 + j - 1 * (multiplicity - (13300 + j)) + 1 = 1 + 2 * j := by
      change 13300 + j - 1 * (26600 - (13300 + j)) + 1 = _; omega
    have cap : coeffCap q * (multiplicity - (13300 + j)) ≤ seed q := by
      have b := Nat.mul_le_mul_left q (show 45 * (multiplicity - (13300 + j)) ≤ 740000000 by
        change 45 * (26600 - (13300 + j)) ≤ 740000000; omega)
      rw [← Nat.mul_assoc, mul_comm q 45, mul_comm q 740000000] at b
      exact b
    have width : multiplicity - (13300 + j) = 13300 - j := by change 26600 - (13300 + j) = _; omega
    have hc : (↑(seed q - coeffCap q * (multiplicity - (13300 + j)) + 1) : ℤ) =
        ((seed q : ℤ) + 1 - (coeffCap q : ℤ) * 13300) - (-(coeffCap q : ℤ)) * j := by
      rw [Nat.cast_add, Nat.cast_sub cap, width]
      simp only [Nat.cast_mul, Nat.cast_sub (show j ≤ 13300 by omega), Nat.cast_one]
      ring
    rw [if_pos e, v, Nat.cast_mul, hc]
    push_cast
    ring
  simp only [term]
  rw [sumRewrite]
  have e := affine_sum 13300 1 (-2) ((seed q : ℤ) + 1 - (coeffCap q : ℤ) * 13300) (-(coeffCap q : ℤ))
  generalize (∑ j ∈ Finset.range 13300, (1 - (-2 : ℤ) * j) *
    (((seed q : ℤ) + 1 - (coeffCap q : ℤ) * 13300) - (-(coeffCap q : ℤ)) * j)) = v at e ⊢
  rcases hq with rfl | rfl <;> norm_num [seed, coeffCap] at e ⊢ <;> omega

private theorem mixed_price_surplus (q c₀ c₃ : ℕ) (hq : q = 1 ∨ q = 2)
    (size : c₀ + c₃ ≤ 2097152) (charge : 52106 ≤ 6 * c₀ + 2 * c₃) :
    (2097152 - (c₀ + c₃)) * ordinaryCost multiplicity q (seed q) +
      c₃ * ordinaryCost (multiplicity + thirdBoost) q (seed q) +
      c₀ * markedCost multiplicity (seed q) <
    colsBase q + thirdBoost * c₃ * colsSlope q +
      c₀ * multiplierGain multiplicity 1 (seed q) (coeffCap q) := by
  apply (Int.ofNat_lt).mp
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub size, Nat.cast_ofNat]
  rw [price_ordinary_m q hq, price_ordinary_m3 q hq, price_marked q hq,
    price_colsBase q hq, price_colsSlope q hq, price_gain_1 q hq]
  have ch : (52106 : ℤ) ≤ 6 * (c₀ : ℤ) + 2 * c₃ := by exact_mod_cast charge
  have zx : 0 ≤ (c₀ : ℤ) := by positivity
  have zy : 0 ≤ (c₃ : ℤ) := by positivity
  rcases hq with rfl | rfl <;> norm_num [thirdBoost] <;> linarith only [ch, zx, zy]

private def witnessLT3 (q : ℕ) : B6407IntFarkas.CapWitness :=
  ⟨true, 543, 10148940612, 250, 235, 432576, 6747290907, 10149091843 * q, 0, 0⟩

private theorem p64_priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 13300 ordinate priceWeight priceGap q (seed q)
      (4999999900000000000 * q) (witnessLT3 q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

private theorem reserved_room (q : ℕ) :
    4999999900000000000 * q ≤ 5000000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q := by
  unfold escapeReserve denominatorReserve
  omega

private theorem filtered_sum {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (g : ι → ℕ) : (∑ i : {i // p i}, g i.val) = ∑ i : ι, if p i then g i else 0 := by
  let e := Equiv.sumCompl p
  have h := Fintype.sum_equiv e (fun s => Sum.elim (fun i : {i // p i} => g i.val)
    (fun _ : {i // ¬p i} => 0) s) (fun i => if p i then g i else 0) (by
      intro s
      cases s with
      | inl i => simp [e, Equiv.sumCompl_apply_inl, i.property]
      | inr i => simp [e, Equiv.sumCompl_apply_inr, i.property])
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero] using h

private theorem count_split {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (g : ι → ℕ) :
    (∑ i : {i // ¬p i}, g i.val) + (∑ i : {i // p i}, g i.val) = ∑ i, g i := by
  rw [filtered_sum, filtered_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : p i <;> simp [h]

private noncomputable def initialLM (m : ℕ) : BiPoly (Polynomial K) →ₗ[K] Polynomial K[X] where
  toFun := fun p => initial p m
  map_add' a b := by simp only [initial, coeff_add, map_add, Finset.sum_add_distrib]
  map_smul' a b := by simp only [initial, Polynomial.coeff_smul, smul_monomial, Finset.smul_sum, RingHom.id_apply]

private theorem jet_box {w q W T d : ℕ} (v : Columns w q W T d → K)
    (x : K) (y : K[X]) (hy : y.natDegree ≤ q) (hseed : q * d ≤ T) (k : ℕ) :
    InBox (initial (P64LineOrder.lineShift (poly v) x y) k) k T := by
  refine ⟨initial_degree _ _, ?_⟩
  intro j
  rw [initial_coeff]
  split_ifs
  · exact (shifted_seed_cap v x y hy hseed j (k - j)).trans (Nat.sub_le _ _)
  · simp

private theorem boxed_ext {D H : ℕ} {P Q : Polynomial K[X]}
    (p : InBox P D H) (q : InBox Q D H)
    (same : ∀ j : Fin (D + 1), ∀ a : Fin (H + 1), (P.coeff j.val).coeff a.val = (Q.coeff j.val).coeff a.val) :
    P = Q := by
  apply Polynomial.ext
  intro j
  by_cases high : D < j
  · rw [coeff_eq_zero_of_natDegree_lt (p.1.trans_lt high), coeff_eq_zero_of_natDegree_lt (q.1.trans_lt high)]
  apply Polynomial.ext
  intro a
  by_cases h : H < a
  · rw [coeff_eq_zero_of_natDegree_lt ((p.2 j).trans_lt h), coeff_eq_zero_of_natDegree_lt ((q.2 j).trans_lt h)]
  exact same ⟨j, by omega⟩ ⟨a, by omega⟩

private theorem interpolate_boosted {J : Type*} [Fintype J] [DecidableEq J]
    {w q W T d m b3 H : ℕ}
    (x : J → K) (y : J → K[X]) (hy : ∀ i, (y i).natDegree ≤ q)
    (E T3 : Finset J) (hdisj : Disjoint E T3) (tangent : J → Polynomial K[X])
    (nonzero : ∀ i ∈ E, tangent i ≠ 0) (bounded : ∀ i ∈ E, InBox (tangent i) 1 H)
    (span : w * d ≤ W) (hseed : q * d ≤ T) (height : H * m ≤ T)
    (fee : (Fintype.card J - (E.card + T3.card)) * ordinaryCost m q T +
        T3.card * ordinaryCost (m + b3) q T +
        E.card * markedCost m T <
      Fintype.card (Columns w q W T d) + E.card * multiplierGain m 1 T H) :
    ∃ G : BiPoly (Polynomial K), G ≠ 0 ∧ G.natDegree ≤ d ∧
      (∀ j i, ((G.coeff j).coeff i).natDegree ≤ T) ∧
      (∀ z (P : K[X]), P.natDegree ≤ w → (BCHKSSubstitutionVanish.triEval G z P).natDegree ≤ W) ∧
      P64Caps.Weighted.weightedSupportDegree G w ≤ W ∧
      (∀ i ∉ E, P64LineOrder.OrdGE G (x i) (y i) (m + if i ∈ T3 then b3 else 0)) ∧
      (∀ i ∈ E, P64LineOrder.OrdGE G (x i) (y i) (m - m / 2)) ∧
      ∀ i ∈ E, ∀ k < m, (tangent i) ^ (m - k) ∣ initial (P64LineOrder.lineShift G (x i) (y i)) k := by
  classical
  let C₀ := Columns w q W T d
  let good := {i : J // i ∉ E}
  let ordOf (i : good) : ℕ := m + if i.val ∈ T3 then b3 else 0
  let active (k : Fin m) := 1 * (m - k.val) ≤ k.val
  let low := {k : Fin m // ¬active k}
  let high := {k : Fin m // active k}
  let Lidx := Σ _i : E, high
  let R₀ := OrdRows ordOf q T
  let R₁ := Σ ik : (Σ _i : E, low), Box ik.2.val.val T
  let shifted (i : J) : (C₀ → K) →ₗ[K] BiPoly (Polynomial K) :=
    (P64C6Flat.lineShiftLM (x i) (y i)).comp (polyLinear w q W T d)
  let O : (C₀ → K) →ₗ[K] ((R₀ ⊕ R₁) → K) :=
    { toFun := fun v row => match row with
        | .inl ⟨i, j, k, a⟩ => (((shifted i.val v).coeff j.val).coeff k.val).coeff a.val
        | .inr ⟨ik, j, a⟩ => ((initial (shifted ik.1.val v) ik.2.val.val).coeff j.val).coeff a.val
      map_add' := fun u v => by
        funext row
        rcases row with ⟨i, j, k, a⟩ | ⟨ik, j, a⟩
        · simp only [map_add, coeff_add, Pi.add_apply]
        · simp only [map_add, initial, coeff_add, Finset.sum_add_distrib, Pi.add_apply]
      map_smul' := fun b v => by
        funext row
        rcases row with ⟨i, j, k, a⟩ | ⟨ik, j, a⟩
        · simp only [map_smul, Polynomial.coeff_smul, Pi.smul_apply, RingHom.id_apply]
        · change (((initialLM ik.2.val.val) (shifted ik.1.val (b • v))).coeff j.val).coeff a.val =
            b • (((initialLM ik.2.val.val) (shifted ik.1.val v)).coeff j.val).coeff a.val
          simp only [map_smul, Polynomial.coeff_smul, RingHom.id_apply] }
  let k (j : Lidx) := j.2.val.val
  let d₁ (j : Lidx) := 1 * (m - k j)
  let h₁ (j : Lidx) := H * (m - k j)
  let D (j : Lidx) := k j - d₁ j
  let ZH (j : Lidx) := T - h₁ j
  let jet (j : Lidx) := (initialLM (k j)).comp (shifted j.1.val)
  let tail (j : Lidx) := (tangent j.1.val) ^ (m - k j)
  have dx (j : Lidx) : D j + d₁ j = k j := Nat.sub_add_cancel j.2.property
  have hx (j : Lidx) : ZH j + h₁ j = T :=
    Nat.sub_add_cancel ((Nat.mul_le_mul_left H (Nat.sub_le _ _)).trans height)
  have hcap (j : Lidx) : InBox (tail j) (d₁ j) (h₁ j) := by
    simpa only [tail, d₁, h₁, mul_comm] using box_pow (bounded j.1.val j.1.property) (m - k j)
  have jcap (j : Lidx) (v : C₀ → K) : InBox (jet j v) (D j + d₁ j) (ZH j + h₁ j) := by
    rw [dx, hx]
    exact jet_box v (x j.1.val) (y j.1.val) (hy j.1.val) hseed (k j)
  have card₀ : Fintype.card R₀ =
      (Fintype.card J - (E.card + T3.card)) * ordinaryCost m q T +
        T3.card * ordinaryCost (m + b3) q T := by
    rw [ord_row_count]
    have hsum : (∑ i : good, ∑ j ∈ Finset.range (ordOf i), (ordOf i - j) * (T - q * j + 1)) =
        ∑ i : J, if i ∉ E then (if i ∈ T3 then ordinaryCost (m + b3) q T else ordinaryCost m q T) else 0 := by
      rw [← filtered_sum (fun i : J => i ∉ E) (fun i => if i ∈ T3 then ordinaryCost (m + b3) q T else ordinaryCost m q T)]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [ordOf]
      by_cases hi3 : i.val ∈ T3
      · simp only [hi3, ite_true, ordinaryCost]
        exact (Fin.sum_univ_eq_sum_range (fun j => (m + b3 - j) * (T - q * j + 1)) (m + b3)).symm
      · simp only [hi3, ite_false, add_zero, ordinaryCost]
        exact (Fin.sum_univ_eq_sum_range (fun j => (m - j) * (T - q * j + 1)) m).symm
    rw [hsum]
    have hsplit : (∑ i : J, if i ∉ E then (if i ∈ T3 then ordinaryCost (m + b3) q T else ordinaryCost m q T) else 0) =
        (∑ i ∈ (Finset.univ \ (E ∪ T3)), ordinaryCost m q T) + (∑ i ∈ T3, ordinaryCost (m + b3) q T) := by
      have hterm (i : J) :
          (if i ∉ E then (if i ∈ T3 then ordinaryCost (m + b3) q T else ordinaryCost m q T) else 0) =
            (if i ∈ (Finset.univ \ (E ∪ T3)) then ordinaryCost m q T else 0) +
            (if i ∈ T3 then ordinaryCost (m + b3) q T else 0) := by
        by_cases hiE : i ∈ E
        · have hi3 : i ∉ T3 := fun h => Finset.disjoint_left.mp hdisj hiE h
          simp [hiE, hi3]
        · by_cases hi3 : i ∈ T3
          · simp [hiE, hi3]
          · simp [hiE, hi3]
      simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsplit, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_union_of_disjoint hdisj]
  have card₁ : Fintype.card R₁ = E.card * ∑ j : low, (j.val.val + 1) * (T + 1) := by
    simp only [R₁, Fintype.card_sigma, Fintype.sum_sigma, Fintype.card_prod, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  have cost : (∑ j : Lidx, (D j + d₁ j + 1) * (ZH j + h₁ j + 1)) =
      E.card * ∑ j : high, (j.val.val + 1) * (T + 1) := by
    simp only [dx, hx, k, Lidx, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, smul_eq_mul]
  have gain : (∑ j : Lidx, (D j + 1) * (ZH j + 1)) = E.card * multiplierGain m 1 T H := by
    simp only [D, ZH, d₁, h₁, k, Lidx, Fintype.sum_sigma, multiplierGain,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    congr 1
    exact filtered_sum active (fun j : Fin m => (j.val - 1 * (m - j.val) + 1) * (T - H * (m - j.val) + 1))
  have total : E.card * (∑ j : low, (j.val.val + 1) * (T + 1)) +
      E.card * (∑ j : high, (j.val.val + 1) * (T + 1)) = E.card * markedCost m T := by
    rw [← Nat.mul_add, count_split active (fun j : Fin m => (j.val + 1) * (T + 1))]
    rfl
  have sc : Fintype.card (R₀ ⊕ R₁) + (∑ j : Lidx, (D j + d₁ j + 1) * (ZH j + h₁ j + 1)) <
      Fintype.card C₀ + (∑ j : Lidx, (D j + 1) * (ZH j + 1)) := by
    rw [Fintype.card_sum, card₀, card₁, cost, gain, Nat.add_assoc, total]
    exact fee
  obtain ⟨u, un, oo, jj⟩ := exists_interpolant_with_tail_boxes O jet tail D ZH d₁ h₁
    (fun j => pow_ne_zero _ (nonzero _ j.1.property)) hcap jcap sc
  have low_zero (i : J) (hi : i ∈ E) (l : ℕ) (lm : l < m) (ac : ¬active ⟨l, lm⟩) :
      initial (P64LineOrder.lineShift (poly u) (x i) (y i)) l = 0 := by
    let t : Fin m := ⟨l, lm⟩
    apply boxed_ext (jet_box u (x i) (y i) (hy i) hseed l) (by constructor <;> simp)
    intro j b
    have row := congrFun oo (.inr ⟨⟨⟨i, hi⟩, ⟨t, ac⟩⟩, j, b⟩)
    change ((initial (P64LineOrder.lineShift (poly u) (x i) (y i)) l).coeff j.val).coeff b.val = 0 at row
    simpa only [coeff_zero] using row
  have zero : poly (0 : C₀ → K) = 0 := (polyLinear w q W T d).map_zero
  refine ⟨poly u, fun h => un (poly_injective w q W T d (h.trans zero.symm)), poly_degree u,
    (poly_solve_degrees u span).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro z P pd
    exact BCHKSSubstitutionVanish.triEval_natDegree_le_of_weighted_X_cap _ z P w W pd
      (poly_solve_degrees u span).2
  · unfold P64Caps.Weighted.weightedSupportDegree
    apply Finset.sup_le
    intro j hj
    have hne : (poly u).coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    exact (poly_solve_degrees u span).2 j ((poly u).coeff j).natDegree
      (by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hne)
  · intro i ni a j aj
    apply Polynomial.ext
    intro b
    rw [coeff_zero]
    by_cases big : T - q * j < b
    · exact coeff_eq_zero_of_natDegree_lt ((shifted_seed_cap u (x i) (y i) (hy i) hseed j a).trans_lt big)
    · have jl : j < ordOf ⟨i, ni⟩ := by dsimp [ordOf]; omega
      have al : a < ordOf ⟨i, ni⟩ - j := by dsimp [ordOf]; omega
      have bl : b < T - q * j + 1 := by omega
      let jdx : R₀ := ⟨⟨i, ni⟩, ⟨j, jl⟩, ⟨a, al⟩, ⟨b, bl⟩⟩
      exact congrFun oo (.inl jdx)
  · intro i hi a j small
    have hact : ¬active ⟨a + j, small.trans_le (Nat.sub_le _ _)⟩ :=
      inactive_below_marked_order m 1 (a + j) small
    have z := low_zero i hi (a + j) (small.trans_le (Nat.sub_le _ _)) hact
    have e := congrArg (fun p : Polynomial K[X] => p.coeff j) z
    rw [initial_coeff, if_pos (by omega : j ≤ a + j), show a + j - j = a by omega, coeff_zero] at e
    exact e
  · intro i hi l lm
    let t : Fin m := ⟨l, lm⟩
    by_cases ac : active t
    · exact jj (⟨⟨i, hi⟩, ⟨t, ac⟩⟩ : Lidx)
    · rw [low_zero i hi l lm ac]
      exact dvd_zero _

private theorem zero_site_tangent_nonzero {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (i : I) (hz : f.k i = 0) :
    B6407LowTangent.siteTangent f i ≠ 0 ∧ SiteOrder f i := by
  have hcut : cutoff f i = 0 := by simp [cutoff, hz]
  refine ⟨?_, ?_⟩
  · intro h
    have centre : (linePow u₀ u₁ q i).eval z = d.D.y i := by rw [eval_linePow, d.received]
    have hf0 : evalZBiPoly (f.F.coeff 0) z = d.D.f0 := by
      rw [KerD45Data.f0, d.contact]; simp only [evalZContact, evalZBiPoly, coeff_map, Polynomial.coe_mapRingHom]
    have hf1 : evalZBiPoly (f.F.coeff 1) z = d.D.f1 := by
      rw [KerD45Data.f1, d.contact]; simp only [evalZContact, evalZBiPoly, coeff_map, Polynomial.coe_mapRingHom]
    have hshape : d.D.F = (C d.D.f0 + C d.D.f1 * X : ContactPoly K) := by
      have ds : d.D.F.natDegree ≤ 1 := by
        rw [d.contact]; unfold evalZContact; exact natDegree_map_le.trans f.slope.le
      apply Polynomial.ext; intro j
      rcases j with _ | ⟨j⟩; · simp [KerD45Data.f0, KerD45Data.f1]
      rcases j with _ | ⟨j⟩; · simp [KerD45Data.f0, KerD45Data.f1, coeff_mul_X]
      rw [coeff_eq_zero_of_natDegree_lt (ds.trans_lt (by omega))]; simp [coeff_mul_X]
    have e := tangentAt_specialize f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) z 0
    rw [centre, hf0, hf1] at e
    have hspec : (B6407LowTangent.siteTangent f i).map (evalRingHom z) = 0 := by rw [h, Polynomial.map_zero]
    unfold B6407LowTangent.siteTangent at hspec
    rw [hcut, e] at hspec
    have hc0 : ((shiftBi (BinaryIRSProfile.domain i) (d.D.y i) d.D.f0).coeff 0).coeff 0 = 0 := by
      have := congrArg (fun p : K[X] => p.coeff 0) hspec
      simp only [coeff_add, coeff_X_mul_zero, add_zero, initial_coeff, le_refl, ite_true, Nat.sub_self, coeff_zero] at this
      exact this
    have hc1 : ((shiftBi (BinaryIRSProfile.domain i) (d.D.y i) d.D.f1).coeff 0).coeff 0 = 0 := by
      have := congrArg (fun p : K[X] => p.coeff 1) hspec
      simp only [coeff_add, coeff_X_mul, initial_coeff, (by decide : ¬(1 : ℕ) ≤ 0), ite_false, zero_add,
        le_refl, ite_true, Nat.sub_self, coeff_zero] at this
      exact this
    apply zero_native_no_raw_root d.D i (d.orders ▸ hz) hshape (d.exactOrder i)
    constructor
    · rw [← coeff_zero_eq_eval_zero, coeff_map, Polynomial.coe_evalRingHom, ← coeff_zero_eq_eval_zero]
      exact hc0
    · rw [← coeff_zero_eq_eval_zero, coeff_map, Polynomial.coe_evalRingHom, ← coeff_zero_eq_eval_zero]
      exact hc1
  · intro _ _ _ _ ja
    rw [hcut] at ja
    omega

private theorem all_three_fits {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) :
    three f ⊆ Az := by
  intro i hi
  rw [← d.fitSet]
  exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)

private theorem capture_boosted {x : I ↪ K} {y : I → K[X]}
    (G : BiPoly (Polynomial K)) (z : K) (P : K[X]) (m b3 W : ℕ) (fit E T3 : Finset I)
    (hT3 : T3 ⊆ fit) (hdisj : Disjoint E T3) (g : I → Polynomial K[X])
    (agree : ∀ i ∈ fit, P.eval (x i) = (y i).eval z)
    (ord : ∀ i ∉ E, P64LineOrder.OrdGE G (x i) (y i) (m + if i ∈ T3 then b3 else 0))
    (jets : ∀ i ∈ E, ∀ k < m, (g i) ^ (m - k) ∣ initial (P64LineOrder.lineShift G (x i) (y i)) k)
    (tan : ∀ i ∈ E, i ∈ fit → ((g i).map (evalRingHom z)).eval ((taylor (x i) P).coeff 1) = 0)
    (degree : (BCHKSSubstitutionVanish.triEval G z P).natDegree ≤ W)
    (load : W < m * fit.card + b3 * T3.card) :
    BCHKSSubstitutionVanish.triEval G z P = 0 := by
  classical
  by_contra ne
  let mult (i : I) : ℕ := m + if i ∈ T3 then b3 else 0
  have div (i : I) (hi : i ∈ fit) : ((X : K[X]) - C (x i)) ^ (mult i) ∣ BCHKSSubstitutionVanish.triEval G z P := by
    by_cases mark : i ∈ E
    · have hi3 : i ∉ T3 := fun h => Finset.disjoint_left.mp hdisj mark h
      simp only [mult, hi3, ite_false, add_zero]
      exact tangent_fit_root G (x i) z (y i) P (g i) m (agree i hi) (tan i mark hi) (jets i mark)
    · exact (le_rootMultiplicity_iff ne).mp
        (P64LineOrder.le_rootMultiplicity_triEval G (x i) z (y i) P (mult i) (ord i mark) (agree i hi) ne)
  have cap := (B6407Table4Common.sum_ord_le_natDegree_of_dvd fit x x.injective
    (BCHKSSubstitutionVanish.triEval G z P) ne mult div).trans degree
  have hsum : (∑ i ∈ fit, mult i) = m * fit.card + b3 * T3.card := by
    simp only [mult, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT3]
    ring
  rw [hsum] at cap
  exact Nat.not_le_of_lt load cap

theorem payment_of_large_charge {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (hq : q = 1 ∨ q = 2) (window : ResidualWindow f) (hn3 : (three f).card ≤ 25000)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    {z₀ : K} {P₀ : K[X]} {Az₀ : Finset I} (d₀ : NativeAt f z₀ P₀ Az₀)
    (many : ¬TangentThirdCeiling f) :
    FamilyPayment u₀ u₁ q S P Az
      (5000000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q) := by
  classical
  have hbig : 52106 ≤ 6 * (zeroSites f).card + 2 * (three f).card := by
    unfold TangentThirdCeiling at many; omega
  let c₀ := min (zeroSites f).card 8685
  have hc₀ : c₀ ≤ (zeroSites f).card := min_le_left _ _
  have hc₀_cap : c₀ ≤ 8685 := min_le_right _ _
  have hch : 52106 ≤ 6 * c₀ + 2 * (three f).card := by dsimp [c₀]; omega
  obtain ⟨zeros, hzsub, hzcard⟩ := Finset.exists_subset_card_eq hc₀
  let T3 := three f
  have zj (i : I) (h : i ∈ zeros) : f.k i = 0 := (Finset.mem_filter.mp (hzsub h)).2
  have tj (i : I) (h : i ∈ T3) : f.k i = 3 := (Finset.mem_filter.mp h).2
  have dj : Disjoint zeros T3 := Finset.disjoint_left.mpr (fun i hz ht =>
    (by decide : (0 : ℕ) ≠ 3) ((zj i hz).symm.trans (tj i ht)))
  have hEtotal : zeros.card + T3.card ≤ 2097152 := by
    rw [← Finset.card_union_of_disjoint dj]
    exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
  let W := baseSpatial + thirdBoost * T3.card
  have hfee :
      (Fintype.card I - (zeros.card + T3.card)) * ordinaryCost multiplicity q (seed q) +
        T3.card * ordinaryCost (multiplicity + thirdBoost) q (seed q) +
        zeros.card * markedCost multiplicity (seed q) <
      Fintype.card (Columns wY q W (seed q) ordinate) +
        zeros.card * multiplierGain multiplicity 1 (seed q) (coeffCap q) := by
    rw [BinaryLargeGap.index_card, cols_split q T3.card]
    exact mixed_price_surplus q zeros.card T3.card hq hEtotal (by rw [hzcard]; exact hch)
  let y := linePow u₀ u₁ q
  have prop (i : I) (hi : i ∈ zeros) : B6407LowTangent.siteTangent f i ≠ 0 ∧ SiteOrder f i :=
    zero_site_tangent_nonzero d₀ i (zj i hi)
  have box (i : I) (hi : i ∈ zeros) : InBox (B6407LowTangent.siteTangent f i) 1 (coeffCap q) := by
    have hcut : cutoff f i = 0 := by simp [cutoff, zj i hi]
    unfold B6407LowTangent.siteTangent
    rw [hcut]
    exact B6407LowTangent.tangentAt_box f.F _ _ q _ 0
      (window.height.le.trans (Nat.mul_le_mul_right q (by decide)))
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q i)
  have hspan : wY * ordinate ≤ W := (by decide : wY * ordinate ≤ baseSpatial).trans (Nat.le_add_right _ _)
  obtain ⟨G, gn, gd, sz, sp, gwt, ord, mord, jets⟩ := interpolate_boosted
    (w := wY) (q := q) (W := W) (T := seed q) (d := ordinate)
    (m := multiplicity) (b3 := thirdBoost) (H := coeffCap q)
    BinaryIRSProfile.domain y (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    zeros T3 dj (B6407LowTangent.siteTangent f) (fun i hi => (prop i hi).1) box
    hspan (by simpa [seed, mul_comm] using Nat.mul_le_mul_left q (by decide : ordinate ≤ 740000000)) (by unfold coeffCap seed multiplicity; rw [mul_right_comm]; exact Nat.mul_le_mul_right q (by decide)) hfee
  have hW_le : W ≤ priceWeight := Nat.add_le_add_left (Nat.mul_le_mul_left thirdBoost hn3) baseSpatial
  have gwt_cap : P64Caps.Weighted.weightedSupportDegree G wY ≤ priceWeight := gwt.trans hW_le
  have root (z : K) (hz : z ∈ S) : BCHKSSubstitutionVanish.triEval G z (P z) = 0 := by
    obtain ⟨b⟩ := native z hz
    have pd : (P z).natDegree ≤ wY := b.message ▸ b.D.hPdeg
    have pa : A ≤ (Az z).card := b.fitSet ▸ b.D.hAz_card
    have hT3sub : T3 ⊆ Az z := all_three_fits b
    have fits (i : I) (hi : i ∈ Az z) : (P z).eval (BinaryIRSProfile.domain i) = (y i).eval z := by
      rw [show (y i).eval z = u₀ i + z ^ q * u₁ i from eval_linePow .., ← b.message, ← b.received]
      apply (b.fullFits i).mp
      rwa [b.fitSet]
    have hload : W < multiplicity * (Az z).card + thirdBoost * T3.card := by
      have hA : baseSpatial < multiplicity * A := by decide
      have hmul : multiplicity * A ≤ multiplicity * (Az z).card := Nat.mul_le_mul_left _ pa
      dsimp only [W]
      omega
    exact capture_boosted G z (P z) multiplicity thirdBoost W (Az z) zeros T3 hT3sub dj
      (B6407LowTangent.siteTangent f) fits ord jets (fun i hi hit => tangent_roots b i (prop i hi).2 hit)
      (sp z (P z) pd) hload
  have deficit (z : K) (hz : z ∈ S) :
      (P64Caps.Weighted.weightedSupportDegree G wY : ℤ) -
        (∑ i ∈ Az z, (P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (13300 : ℤ) * ((Az z).card - 1481386) ≤ priceGap := by
    obtain ⟨b⟩ := native z hz
    have hT3sub : T3 ⊆ Az z := all_three_fits b
    have lo_each (i : I) (_ : i ∈ Az z) :
        (26600 : ℤ) + (if i ∈ T3 then (9576 : ℤ) else 0) - (if i ∈ zeros then (13300 : ℤ) else 0) ≤
          (P64LineOrder.lineOrd G (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ) := by
      by_cases hiz : i ∈ zeros
      · have hi3 : i ∉ T3 := fun h => Finset.disjoint_left.mp dj hiz h
        have hord := (P64LineOrder.ordGE_iff gn (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
          (multiplicity - multiplicity / 2)).mp (mord i hiz)
        have hval : multiplicity - multiplicity / 2 = 13300 := by decide
        rw [hval] at hord
        simp only [hiz, hi3, ite_true, ite_false, add_zero]
        change (13300 : ℤ) ≤ _
        exact_mod_cast hord
      · have hord := (P64LineOrder.ordGE_iff gn (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
          (multiplicity + if i ∈ T3 then thirdBoost else 0)).mp (ord i hiz)
        by_cases hi3 : i ∈ T3
        · simp only [hiz, hi3, ite_true, ite_false, sub_zero] at hord ⊢
          exact_mod_cast hord
        · simp only [hiz, hi3, ite_false, add_zero, sub_zero] at hord ⊢
          exact_mod_cast hord
    have hsum := Finset.sum_le_sum lo_each
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hT3sub] at hsum
    have hzle : (Az z ∩ zeros).card ≤ c₀ := by
      rw [← hzcard]
      exact Finset.card_le_card Finset.inter_subset_right
    have hwt : (P64Caps.Weighted.weightedSupportDegree G wY : ℤ) ≤ (baseSpatial : ℤ) + (thirdBoost : ℤ) * T3.card := by
      exact_mod_cast gwt
    have hzZ : ((Az z ∩ zeros).card : ℤ) ≤ (c₀ : ℤ) := by exact_mod_cast hzle
    have hcZ : (c₀ : ℤ) ≤ 8685 := by exact_mod_cast hc₀_cap
    change _ ≤ (115510499 : ℤ)
    change _ ≤ (39404867599 : ℤ) + 9576 * T3.card at hwt
    linarith only [hsum, hwt, hzZ, hcZ]
  let c := 4999999900000000000 * q
  have ticket : SliceTicket u₀ u₁ q S P Az c :=
    SliceTicket.lineOrder G 13300 ordinate (seed q) priceWeight priceGap (witnessLT3 q)
      (p64_priced q hq) gn gd sz gwt_cap root deficit
  refine ⟨∅, 1, fun _ => S, fun _ => c, fun _ => le_rfl, ?_, fun _ => ticket, ?_⟩
  · exact fun z hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hz⟩)
  · simpa only [Finset.card_empty, zero_add, Fin.sum_univ_one] using reserved_room q

theorem payment_or_ceiling {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (hq : q = 1 ∨ q = 2) (window : ResidualWindow f) (hn3 : (three f).card ≤ 25000)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    {z₀ : K} {P₀ : K[X]} {Az₀ : Finset I} (d₀ : NativeAt f z₀ P₀ Az₀) :
    FamilyPayment u₀ u₁ q S P Az
      (5000000000000000000 * q - 500000000 * q - escapeReserve q - denominatorReserve q) ∨
    TangentThirdCeiling f :=
  (Classical.em (TangentThirdCeiling f)).elim Or.inr
    (fun many => Or.inl (payment_of_large_charge f hq window hn3 S P Az native d₀ many))

theorem native_ceiling {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (low : LowRepresentative d)
    (small : TangentThirdCeiling f) :
    6 * d.D.n0 + 2 * d.D.n3 ≤ 52105 := by
  have cap (i : I) : f.k i ≤ 3 := d.orders ▸ low.orderCap i
  obtain ⟨n0, _, _, n3⟩ := B6407GateOrdinary.same_counts d cap
  rw [n0, n3]
  exact small

end ProximityPrize.SubmissionBinaryLower.B6418LowTangentThird
