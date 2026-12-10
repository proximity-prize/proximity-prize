import ProximityPrize.SubmissionBinaryLower.Binary6407FarkasVerifier
import ProximityPrize.SubmissionBinaryLower.KerD3Orders6410
import ProximityPrize.SubmissionBinaryLower.B6401Main
import ProximityPrize.SubmissionBinaryLower.OrderProfile

namespace ProximityPrize.SubmissionBinaryLower.B6410CubicCase
open Polynomial ReedSolomon PolynomialDifferential
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ListAndMCA BCHKSSubstitutionVanish
open B6410KerD3Orders B6402DimensionBudget B6401KerD2 B6401KerDOrders
open B6401PointSurplus B6401ResLineOrd B6401SmallAlg
open B6401FactorBound (card_evalZBiPoly_good_deg_le wdegBiDom_coeff_le_of_wdeg
  wdegBiDom_ge_natDegree_mul)
open B6407HybridP64 (linePow linePow_natDegree_le eval_linePow)
open P64Cofactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => BiPoly (Polynomial Fld)

abbrev A : ℕ := 1482028

/-- The affine word is bad on an agreement set if its two components cannot
both be interpolated there by polynomials of the code degree. -/
abbrev BadOn6410 := B6407HybridP64.BadOn6407

def arklibBoundPowQ (q B H : ℕ) : ℚ :=
  let theta : ℚ := ((N - wY : ℕ) : ℚ) / ((A - wY : ℕ) : ℚ)
  let psi : ℚ := 1 + (2 * (wY : ℚ) - 1) * (2 * (B : ℚ) - 1) + 2 * ((B - (2 * wY + 1) : ℕ) : ℚ)
  (2 * (B : ℚ) - 1) * (H : ℚ) + theta * ((q : ℚ) * (B : ℚ) + (H : ℚ) * psi) +
    (q : ℚ) * ((N - wY - 1 : ℕ) : ℚ) * (B : ℚ)

lemma ordinaryUnifiedPowerFactorAtOrHeight_le_pow (q B H : ℕ) :
    ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY + 1) ≤
      max (H : ℚ) (arklibBoundPowQ q B H) := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · rw [ordinaryUnifiedPowerFactorAtOrHeight_zero]
    exact le_max_left _ _
  · rw [ordinaryUnifiedPowerFactorAtOrHeight_of_pos N wY q B H A (wY + 1) hB]
    rw [ordinaryUnifiedPowerFactorAt_succ_eq N wY q B H A (by norm_num [wY, A]) (by norm_num [N, A])]
    have heq : ordinaryUnifiedPowerFactorRaw (((N - wY : ℕ) : ℚ) / ((A - wY : ℕ) : ℚ)) N wY q B H =
        arklibBoundPowQ q B H := by
      unfold ordinaryUnifiedPowerFactorRaw arklibBoundPowQ ordinaryPsi
      have hsub : B - 2 * wY - 1 = B - (2 * wY + 1) := by omega
      have hB1 : 1 ≤ 2 * B := by omega
      have hw1 : 1 ≤ 2 * wY := by norm_num [wY]
      rw [hsub]
      push_cast
      rw [Nat.cast_sub hB1, Nat.cast_sub hw1]
      push_cast
      ring
    rw [heq]
    exact le_max_right _ _

theorem card_le_of_biPoly_pow
    (u₀ u₁ : Idx → Fld) (q : ℕ) (hq : 1 ≤ q)
    (R : Tri) (B H : ℕ) (hR : R ≠ 0) (hB : R.natDegree ≤ B)
    (hH : ∀ j a, ((R.coeff j).coeff a).natDegree ≤ H)
    (Vs : Finset Fld) (P : Fld → Fld[X]) (Az : Fld → Finset Idx)
    (hP : ∀ z ∈ Vs, (P z).natDegree ≤ wY)
    (hcurve : ∀ z ∈ Vs, triEval R z (P z) = 0)
    (hcard : ∀ z ∈ Vs, A ≤ (Az z).card)
    (hmatch : ∀ z ∈ Vs, ∀ i ∈ Az z, (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (hbad : ∀ z ∈ Vs, BadOn6410 u₀ u₁ (Az z)) :
    (Vs.card : ℚ) ≤ max (H : ℚ) (arklibBoundPowQ q B H) := by
  let dom : Fin BinaryIRSProfile.domainSize ↪ Fld := BinaryIRSProfile.domain
  let u₀' : Fin BinaryIRSProfile.domainSize → Fld := u₀
  let u₁' : Fin BinaryIRSProfile.domainSize → Fld := u₁
  let values : Fin (q + 1) → Fin BinaryIRSProfile.domainSize → Fld :=
    fun t => if t.val = 0 then u₀' else if t.val = q then u₁' else 0
  have hword : ∀ z : Fld, powerBatchedWord (ℓ := q) values z = fun i => u₀' i + z ^ q * u₁' i := by
    intro z
    funext i
    unfold powerBatchedWord
    rw [Fin.sum_univ_succ]
    simp only [values, Fin.val_zero, ↓reduceIte, pow_zero, one_mul, Fin.val_succ, Nat.succ_ne_zero]
    congr 1
    let last : Fin q := ⟨q - 1, by omega⟩
    rw [Finset.sum_eq_single last]
    · have hval : last.val + 1 = q := by dsimp [last]; omega
      simp [hval]
    · intro b _ hb
      have hne : b.val + 1 ≠ q := by
        intro h; apply hb; exact Fin.ext (by dsimp [last]; omega)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ last) h
  have hQne : biPolyToDiffPoly R ≠ 0 := biPolyToDiffPoly_ne_zero hR
  have hdeg : (biPolyToDiffPoly R).degreeOf (some 0) ≤ B :=
    (degreeOf_biPolyToDiffPoly_le R).trans hB
  have hht : MvPolynomial.CoeffNatDegreeLE (biPolyToDiffPoly R) H :=
    coeffNatDegreeLE_biPolyToDiffPoly R hH
  obtain ⟨ex, hexcard, hgood⟩ := ReedSolomon.exists_baseExceptional_ordinaryPowerEquation
    (n := BinaryIRSProfile.domainSize) (ℓ := q) dom values
    (biPolyToDiffPoly R) wY H B (wY + 1) A
    hQne (by norm_num [wY]) (by norm_num [wY]) (by norm_num [wY, A]) hht hdeg
  have hsub : Vs ⊆ ex := by
    intro z hz
    by_contra hzex
    have hPdeg : (P z).degree < (wY + 1 : ℕ) := by
      by_cases h0 : P z = 0
      · simp [h0]
      · exact (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm =>
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP z hz) (by omega))
    have hdiff : differentialSpecialization (challengeSpecialization (biPolyToDiffPoly R) z) (P z) = 0 := by
      rw [differentialSpecialization_biPolyToDiffPoly]
      exact hcurve z hz
    have hagree : A ≤ (polynomialAgreementSet dom
        (powerBatchedWord (ℓ := q) values z) (P z)).card := by
      refine (hcard z hz).trans (Finset.card_le_card ?_)
      intro i hi
      exact (ReedSolomon.mem_polynomialAgreementSet dom
        (powerBatchedWord (ℓ := q) values z) (P z) i).mpr (by rw [hword]; exact hmatch z hz i hi)
    obtain ⟨Pvec, hPvec_deg, _, hPvec_ag⟩ := hgood z hzex (P z) hPdeg hdiff hagree
    apply hbad z hz
    refine ⟨Pvec 0, Pvec ⟨q, by omega⟩, ?_, ?_, ?_⟩
    · exact P64Shorten.natDegree_le_of_degree_lt_nat (hPvec_deg 0) le_rfl
    · exact P64Shorten.natDegree_le_of_degree_lt_nat (hPvec_deg ⟨q, by omega⟩) le_rfl
    · intro i hi
      have hmem : (i : Fin BinaryIRSProfile.domainSize) ∈ polynomialAgreementSet dom
          (powerBatchedWord (ℓ := q) values z) (P z) :=
        (ReedSolomon.mem_polynomialAgreementSet dom
          (powerBatchedWord (ℓ := q) values z) (P z) i).mpr (by rw [hword]; exact hmatch z hz i hi)
      have hdom_eq : ∀ h, dom.trans ⟨RingHom.id Fld, h⟩ = dom := fun _ => by ext j; rfl
      have hval_eq : (fun t j => (RingHom.id Fld) (values t j)) = values := rfl
      rw [hdom_eq, hval_eq] at hPvec_ag
      rw [hPvec_ag] at hmem
      have hmem' := (ReedSolomon.mem_commonCurveAgreementSet dom values Pvec i).mp hmem
      have h0 := hmem' 0
      have hq' := hmem' ⟨q, by omega⟩
      simp only [values, Fin.val_zero, ↓reduceIte, show q ≠ 0 by omega] at h0 hq'
      exact ⟨h0, hq'⟩
  have hle : (Vs.card : ℚ) ≤ (ex.card : ℚ) := by exact_mod_cast Finset.card_le_card hsub
  have hexcard' : (ex.card : ℚ) ≤ ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY + 1) := by
    simpa only [show BinaryIRSProfile.domainSize = N from rfl] using hexcard
  exact hle.trans (hexcard'.trans (ordinaryUnifiedPowerFactorAtOrHeight_le_pow q B H))

abbrev quotCap : ℕ := 4_999_000_000_000_000

structure Ticket where
  m : ℕ
  s : ℕ
  height : ℕ
  multiplier : ℕ

def Ticket.weight (t : Ticket) : ℕ := 2 * A * t.m - 1

def Ticket.degree (t : Ticket) (upper : ℕ) : ℕ :=
  (3 * t.weight + t.s * (upper - 3 * (wY - 1))) / wY

def Ticket.resultantHeight (t : Ticket) : ℕ := 3 * t.height + t.s * 196

def Ticket.columns (t : Ticket) (lower : ℕ) : ℕ :=
  fmE wY t.weight t.s - fmE wY (t.weight - lower) (t.s - 3)

def Ticket.orderCost (t : Ticket) (k : ℕ) : ℕ :=
  (t.height - 195) * (fmR t.m t.s - fmR (t.m-k) (t.s-3))

def Ticket.base (t : Ticket) (lower : ℕ) : ℤ :=
  (t.columns lower : ℤ) * (t.height + 1 - (t.weight/wY) : ℕ) - N * fmR t.m t.s * 196

def Ticket.valid (upper : ℕ) (t : Ticket) : Bool :=
  decide (0 < t.m ∧ 3 ≤ t.s ∧ 196 ≤ t.height ∧ t.weight / wY ≤ t.height ∧
    max (t.resultantHeight : ℚ) (arklibBoundPowQ 1 (t.degree upper) t.resultantHeight) ≤ quotCap)

/-- Nonnegative multipliers combine the fit-size, substitution-multiplicity,
leading-coefficient, and failed quotient-ticket inequalities. The order
cutoff is the largest ticket multiplicity, where every ticket cost saturates. -/
structure Interval where
  b : ℕ
  lower : ℕ
  upper : ℕ
  fit : ℕ
  mult : ℕ
  lead : ℕ
  floor : ℤ
  tickets : List Ticket

def Interval.cutoff (c : Interval) : ℕ :=
  c.tickets.foldr (fun t n => max t.m n) 0

def Interval.orderCost (c : Interval) (k : ℕ) : ℤ :=
  (c.tickets.map (fun t => (t.multiplier : ℤ) * t.orderCost k)).sum

def Interval.base (c : Interval) : ℤ :=
  (c.tickets.map (fun t => (t.multiplier : ℤ) * t.base c.lower)).sum

def Interval.fitCost (c : Interval) (k : ℕ) : ℤ :=
  -(c.fit : ℤ) + (c.mult : ℤ) * cubicMultiplicity k

def Interval.leadingCost (c : Interval) (k : ℕ) : ℤ :=
  (c.lead : ℤ) * leadingMultiplicity c.b k

def Interval.valid (c : Interval) : Prop :=
  c.tickets.all (Ticket.valid c.upper) = true ∧
  (List.range (c.cutoff+1)).all (fun k => decide
    (c.floor ≤ c.leadingCost k - c.orderCost k ∧
     c.floor ≤ c.fitCost k + c.leadingCost k - c.orderCost k)) = true ∧
  -(c.fit : ℤ)*A + (c.mult : ℤ)*(c.upper - 3*(wY-1) : ℕ) +
    (c.lead : ℤ)*(c.upper - 3*(wY-1) - 2*c.b*wY : ℕ) - c.base < N*c.floor

instance (c : Interval) : Decidable c.valid := by
  unfold Interval.valid
  infer_instance

theorem leadingMultiplicity_mono (b : ℕ) : Monotone (leadingMultiplicity b) := by
  intro j k h
  unfold leadingMultiplicity
  have ha : (if b < j then 1 else 0) ≤ (if b < k then 1 else 0) := by split_ifs <;> omega
  have hc : (if b+1 < j then 1 else 0) ≤ (if b+1 < k then 1 else 0) := by split_ifs <;> omega
  apply min_le_min
  · exact Nat.mul_le_mul_left _ (max_le_max ha (by omega))
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (max_le_max hc (by omega))) _

theorem le_cutoff {c : Interval} {t : Ticket} (ht : t ∈ c.tickets) : t.m ≤ c.cutoff := by
  unfold Interval.cutoff
  revert ht
  induction c.tickets with
  | nil => simp
  | cons t' ts ih =>
    simp only [List.mem_cons, List.foldr_cons]
    rintro (rfl | hh)
    · exact le_max_left _ _
    · exact (ih hh).trans (le_max_right _ _)

theorem clipped_orderCost (c : Interval) (k : ℕ) :
    c.orderCost (min k c.cutoff) = c.orderCost k := by
  unfold Interval.orderCost
  congr 1
  apply List.map_congr_left
  intro t ht
  have he : t.m - min k c.cutoff = t.m - k := by have := le_cutoff ht; omega
  simp [Ticket.orderCost, he]

theorem sum_leadingCost {ι : Type*} [Fintype ι] (c : Interval) (k : ι → ℕ) :
    (∑ i, c.leadingCost (k i)) =
      (c.lead : ℤ) * ↑(∑ i, leadingMultiplicity c.b (k i)) := by
  unfold Interval.leadingCost
  rw [Nat.cast_sum, Finset.mul_sum]

theorem sum_fitCost {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Interval) (k : ι → ℕ) (fit : Finset ι) :
    (∑ i, if i ∈ fit then c.fitCost (k i) else 0) =
      -(c.fit : ℤ)*(fit.card : ℤ) + (c.mult : ℤ) * ↑(∑ i ∈ fit, cubicMultiplicity (k i)) := by
  classical
  have hfilter : (Finset.univ : Finset ι).filter (· ∈ fit) = fit := by ext i; simp
  rw [← Finset.sum_filter, hfilter]
  simp only [Interval.fitCost, Finset.sum_add_distrib, Finset.sum_const,
    Finset.mul_sum, Nat.cast_sum, nsmul_eq_mul] <;> ring

theorem sum_orderCost {ι : Type*} [Fintype ι] (tickets : List Ticket) (k : ι → ℕ) :
    (∑ i, (tickets.map (fun t => (t.multiplier : ℤ) * t.orderCost (k i))).sum) =
    (tickets.map (fun t => (t.multiplier : ℤ) * ↑(∑ i, t.orderCost (k i)))).sum := by
  induction tickets with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, Nat.cast_sum, Finset.mul_sum]

theorem exists_ticket {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Interval) (hc : c.valid) (k : ι → ℕ) (fit : Finset ι)
    (hN : Fintype.card ι = N) (hfit : A ≤ fit.card)
    (hmult : ∑ i ∈ fit, cubicMultiplicity (k i) ≤ c.upper - 3*(wY-1))
    (hlead : ∑ i, leadingMultiplicity c.b (k i) ≤ c.upper - 3*(wY-1) - 2*c.b*wY) :
    ∃ t ∈ c.tickets, (↑(∑ i, t.orderCost (k i)) : ℤ) < t.base c.lower := by
  classical
  by_contra! hnone
  have per (i : ι) :
      c.floor ≤ (if i ∈ fit then c.fitCost (k i) else 0) + c.leadingCost (k i) - c.orderCost (k i) := by
    let j := min (k i) c.cutoff
    have hj : j ∈ List.range (c.cutoff+1) := List.mem_range.mpr (by dsimp [j]; omega)
    have h := of_decide_eq_true (List.all_eq_true.mp hc.2.1 j hj)
    have hr := clipped_orderCost c (k i)
    have hL : c.leadingCost j ≤ c.leadingCost (k i) := by
      unfold Interval.leadingCost
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast leadingMultiplicity_mono c.b (min_le_left (k i) c.cutoff)
    have hF : c.fitCost j ≤ c.fitCost (k i) := by
      unfold Interval.fitCost
      have hm : cubicMultiplicity j ≤ cubicMultiplicity (k i) :=
        max_le_max (min_le_left _ _) (by dsimp [j]; omega)
      have hmZ : (cubicMultiplicity j : ℤ) ≤ (cubicMultiplicity (k i) : ℤ) := by exact_mod_cast hm
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmZ (Int.natCast_nonneg c.mult))
    by_cases hf : i ∈ fit
    · rw [if_pos hf]; change c.orderCost j = _ at hr; linarith [h.2]
    · rw [if_neg hf, zero_add]; change c.orderCost j = _ at hr; linarith [h.1]
  have tally := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => per i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_fitCost, sum_leadingCost] at tally
  simp only [Finset.sum_const, Finset.card_univ, hN, nsmul_eq_mul] at tally
  change (N : ℤ) * c.floor ≤ _ at tally
  have hcost : c.base ≤ ∑ i : ι, c.orderCost (k i) := by
    unfold Interval.base Interval.orderCost
    rw [sum_orderCost]
    generalize c.tickets = ts at *
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (mul_le_mul_of_nonneg_left (hnone t (by simp)) (by positivity))
        (ih fun v hv => hnone v (by simp [hv]))
  have ha : -(c.fit : ℤ)*(fit.card : ℤ) ≤ -(c.fit : ℤ)*A :=
    mul_le_mul_of_nonpos_left (by exact_mod_cast hfit) (neg_nonpos.mpr (Int.natCast_nonneg _))
  have hb : (c.mult : ℤ)*↑(∑ i ∈ fit, cubicMultiplicity (k i)) ≤
      (c.mult : ℤ)*(c.upper-3*(wY-1) : ℕ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hmult) (by positivity)
  have hd : (c.lead : ℤ)*↑(∑ i, leadingMultiplicity c.b (k i)) ≤
      (c.lead : ℤ)*(c.upper-3*(wY-1)-2*c.b*wY : ℕ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hlead) (by positivity)
  linarith [hc.2.2]

def interval0 : Interval := ⟨0, 3145722, 4177913, 0, 0, 11428571429, -17011389142, [⟨21, 17, 847606, 27⟩]⟩
theorem interval0_ok : interval0.valid := by decide +kernel

def interval1 : Interval := ⟨0, 4177914, 5210105, 0, 0, 10623818526, -17104890660, [⟨23, 17, 720765, 26⟩]⟩
theorem interval1_ok : interval1.valid := by decide +kernel

def interval2 : Interval := ⟨0, 5210106, 6242297, 0, 0, 9456000000, -18923856864, [⟨25, 17, 626907, 26⟩]⟩
theorem interval2_ok : interval2.valid := by decide +kernel

def interval3 : Interval := ⟨0, 6242298, 7274489, 0, 0, 8647959184, -19471211680, [⟨28, 17, 539999, 24⟩]⟩
theorem interval3_ok : interval3.valid := by decide +kernel

def interval4 : Interval := ⟨0, 7274490, 8306681, 0, 0, 7658688866, -20239844602, [⟨31, 17, 474220, 22⟩]⟩
theorem interval4_ok : interval4.valid := by decide +kernel

def interval5 : Interval := ⟨0, 8306682, 9338873, 0, 0, 6364234057, -20827121558, [⟨39, 17, 380368, 17⟩]⟩
theorem interval5_ok : interval5.valid := by decide +kernel

def interval6 : Interval := ⟨0, 9338874, 10371065, 0, 0, 3593750000, -31733315625, [⟨32, 17, 422700, 23⟩]⟩
theorem interval6_ok : interval6.valid := by decide +kernel

def interval7 : Interval := ⟨0, 10371066, 11403257, 0, 0, 4156804734, -33192257546, [⟨26, 17, 463463, 32⟩]⟩
theorem interval7_ok : interval7.valid := by decide +kernel

def interval8 : Interval := ⟨0, 11403258, 12435449, 0, 0, 4375000000, -33069768620, [⟨24, 17, 463463, 37⟩]⟩
theorem interval8_ok : interval8.valid := by decide +kernel

def interval9 : Interval := ⟨0, 12435450, 13467641, 0, 0, 4727891156, -35257518860, [⟨21, 17, 475600, 48⟩]⟩
theorem interval9_ok : interval9.valid := by decide +kernel

def interval10 : Interval := ⟨0, 13467642, 14499833, 0, 0, 4487500000, -37478170424, [⟨20, 17, 464781, 54⟩]⟩
theorem interval10_ok : interval10.valid := by decide +kernel

def interval11 : Interval := ⟨0, 14499834, 15532025, 0, 0, 4570637119, -38081770610, [⟨19, 17, 454442, 61⟩]⟩
theorem interval11_ok : interval11.valid := by decide +kernel

def interval12 : Interval := ⟨0, 15532026, 16564217, 0, 0, 46450617, -750854586, [⟨18, 17, 443346, 1⟩]⟩
theorem interval12_ok : interval12.valid := by decide +kernel

def interval13 : Interval := ⟨0, 16564218, 17596409, 0, 0, 46450617, -694462107, [⟨18, 17, 424899, 1⟩]⟩
theorem interval13_ok : interval13.valid := by decide +kernel

def interval14 : Interval := ⟨0, 17596410, 18628601, 0, 0, 42129630, -695630337, [⟨18, 17, 406906, 1⟩]⟩
theorem interval14_ok : interval14.valid := by decide +kernel

def interval15 : Interval := ⟨0, 18628602, 19660793, 0, 0, 42129630, -645082842, [⟨18, 17, 390371, 1⟩]⟩
theorem interval15_ok : interval15.valid := by decide +kernel

def interval16 : Interval := ⟨0, 19660794, 20692985, 0, 0, 42129630, -600247643, [⟨18, 17, 375124, 1⟩]⟩
theorem interval16_ok : interval16.valid := by decide +kernel

def interval17 : Interval := ⟨0, 20692986, 20735380, 0, 0, 42129630, -600247643, [⟨18, 17, 375124, 1⟩]⟩
theorem interval17_ok : interval17.valid := by decide +kernel

def interval18 : Interval := ⟨0, 20735381, 20742446, 0, 0, 42129630, -600247643, [⟨18, 17, 375124, 1⟩]⟩
theorem interval18_ok : interval18.valid := by decide +kernel

def interval19 : Interval := ⟨0, 20742447, 20745979, 0, 0, 42129630, -600247643, [⟨18, 17, 375124, 1⟩]⟩
theorem interval19_ok : interval19.valid := by decide +kernel

def interval20 : Interval := ⟨0, 20745980, 20747745, 0, 0, 42129630, -597807823, [⟨18, 17, 374264, 1⟩]⟩
theorem interval20_ok : interval20.valid := by decide +kernel

def interval21 : Interval := ⟨0, 20747746, 20748391, 0, 0, 42129630, -597807823, [⟨18, 17, 374264, 1⟩]⟩
theorem interval21_ok : interval21.valid := by decide +kernel

def interval22 : Interval := ⟨1, 5242872, 6275063, 0, 0, 9456000000, -28379856864, [⟨25, 17, 626907, 26⟩]⟩
theorem interval22_ok : interval22.valid := by decide +kernel

def interval23 : Interval := ⟨1, 6275064, 7307255, 0, 0, 8647959184, -28119170864, [⟨28, 17, 539999, 24⟩]⟩
theorem interval23_ok : interval23.valid := by decide +kernel

def interval24 : Interval := ⟨1, 7307256, 8339447, 0, 0, 7470703125, -27550257045, [⟨32, 17, 462152, 21⟩]⟩
theorem interval24_ok : interval24.valid := by decide +kernel

def interval25 : Interval := ⟨1, 8339448, 9371639, 0, 0, 6364234057, -27191355615, [⟨39, 17, 380368, 17⟩]⟩
theorem interval25_ok : interval25.valid := by decide +kernel

def interval26 : Interval := ⟨1, 9371640, 10403831, 0, 0, 3107638889, -29297762157, [⟨24, 7, 655138, 27⟩]⟩
theorem interval26_ok : interval26.valid := by decide +kernel

def interval27 : Interval := ⟨1, 10403832, 11436023, 0, 0, 6250000, -564115400, [⟨12, 3, 1318895, 1⟩]⟩
theorem interval27_ok : interval27.valid := by decide +kernel

def interval28 : Interval := ⟨1, 11436024, 12468215, 0, 0, 300000000, -29761464064, [⟨10, 3, 1486019, 67⟩]⟩
theorem interval28_ok : interval28.valid := by decide +kernel

def interval29 : Interval := ⟨1, 12468216, 13500407, 0, 0, 2955555556, -38821822885, [⟨30, 14, 418566, 27⟩]⟩
theorem interval29_ok : interval29.valid := by decide +kernel

def interval30 : Interval := ⟨1, 13500408, 14532599, 0, 0, 3854595336, -42295630420, [⟨27, 17, 397015, 35⟩]⟩
theorem interval30_ok : interval30.valid := by decide +kernel

def interval31 : Interval := ⟨1, 14532600, 15564791, 0, 0, 4123263889, -43476977955, [⟨24, 17, 405895, 43⟩]⟩
theorem interval31_ok : interval31.valid := by decide +kernel

def interval32 : Interval := ⟨1, 15564792, 16596983, 0, 0, 4125000000, -48004454428, [⟨20, 17, 423797, 59⟩]⟩
theorem interval32_ok : interval32.valid := by decide +kernel

def interval33 : Interval := ⟨1, 16596984, 17629175, 0, 0, 4168975069, -49502480367, [⟨19, 17, 415180, 67⟩]⟩
theorem interval33_ok : interval33.valid := by decide +kernel

def interval34 : Interval := ⟨1, 17629176, 18661367, 0, 0, 41689751, -877735040, [⟨19, 17, 397982, 1⟩]⟩
theorem interval34_ok : interval34.valid := by decide +kernel

def interval35 : Interval := ⟨1, 18661368, 19693559, 0, 0, 42129630, -729342102, [⟨18, 17, 390371, 1⟩]⟩
theorem interval35_ok : interval35.valid := by decide +kernel

def interval36 : Interval := ⟨1, 19693560, 20725751, 0, 0, 37962963, -728565360, [⟨18, 17, 375124, 1⟩]⟩
theorem interval36_ok : interval36.valid := by decide +kernel

def interval37 : Interval := ⟨1, 20725752, 20737631, 0, 0, 37962963, -728565360, [⟨18, 17, 375124, 1⟩]⟩
theorem interval37_ok : interval37.valid := by decide +kernel

def interval38 : Interval := ⟨1, 20737632, 20743571, 0, 0, 37962963, -728565360, [⟨18, 17, 375124, 1⟩]⟩
theorem interval38_ok : interval38.valid := by decide +kernel

def interval39 : Interval := ⟨1, 20743572, 20746541, 0, 0, 37962963, -728565360, [⟨18, 17, 375124, 1⟩]⟩
theorem interval39_ok : interval39.valid := by decide +kernel

def interval40 : Interval := ⟨1, 20746542, 20748026, 0, 0, 37962963, -725936340, [⟨18, 17, 374264, 1⟩]⟩
theorem interval40_ok : interval40.valid := by decide +kernel

def interval41 : Interval := ⟨1, 20748027, 20748391, 0, 0, 37962963, -725936340, [⟨18, 17, 374264, 1⟩]⟩
theorem interval41_ok : interval41.valid := by decide +kernel

def interval42 : Interval := ⟨2, 7340022, 8372213, 0, 0, 7470703125, -34922179740, [⟨32, 17, 460849, 21⟩]⟩
theorem interval42_ok : interval42.valid := by decide +kernel

def interval43 : Interval := ⟨2, 8372214, 9404405, 0, 0, 6364234057, -33477564296, [⟨39, 17, 379484, 17⟩]⟩
theorem interval43_ok : interval43.valid := by decide +kernel

def interval44 : Interval := ⟨2, 9404406, 10436597, 0, 0, 2825000000, -31402031552, [⟨20, 6, 779783, 32⟩]⟩
theorem interval44_ok : interval44.valid := by decide +kernel

def interval45 : Interval := ⟨2, 10436598, 11468789, 0, 0, 625000000, -29641866200, [⟨12, 3, 1318895, 53⟩]⟩
theorem interval45_ok : interval45.valid := by decide +kernel

def interval46 : Interval := ⟨2, 11468790, 12500981, 0, 0, 532544379, -29462756394, [⟨13, 3, 1202931, 49⟩]⟩
theorem interval46_ok : interval46.valid := by decide +kernel

def interval47 : Interval := ⟨2, 12500982, 13533173, 0, 0, 510204082, -29700476414, [⟨14, 3, 1113206, 46⟩]⟩
theorem interval47_ok : interval47.valid := by decide +kernel

def interval48 : Interval := ⟨2, 13533174, 14565365, 0, 0, 250000000, -30668805369, [⟨10, 3, 1409476, 71⟩]⟩
theorem interval48_ok : interval48.valid := by decide +kernel

def interval49 : Interval := ⟨2, 14565366, 15597557, 0, 0, 2469136, -372482736, [⟨9, 3, 1486019, 1⟩]⟩
theorem interval49_ok : interval49.valid := by decide +kernel

def interval50 : Interval := ⟨2, 15597558, 16629749, 0, 0, 6250000, -312366336, [⟨8, 4, 1385619, 1⟩]⟩
theorem interval50_ok : interval50.valid := by decide +kernel

def interval51 : Interval := ⟨2, 16629750, 17661941, 0, 0, 3117283951, -49308719245, [⟨18, 12, 516465, 60⟩]⟩
theorem interval51_ok : interval51.valid := by decide +kernel

def interval52 : Interval := ⟨2, 17661942, 18694133, 0, 0, 3781163435, -59725128155, [⟨19, 17, 397015, 70⟩]⟩
theorem interval52_ok : interval52.valid := by decide +kernel

def interval53 : Interval := ⟨2, 18694134, 19726325, 0, 0, 3781163435, -60051694081, [⟨19, 17, 382149, 73⟩]⟩
theorem interval53_ok : interval53.valid := by decide +kernel

def interval54 : Interval := ⟨2, 19726326, 20733524, 0, 0, 37962963, -804491286, [⟨18, 17, 375124, 1⟩]⟩
theorem interval54_ok : interval54.valid := by decide +kernel

def interval55 : Interval := ⟨2, 20733525, 20741518, 0, 0, 37962963, -804491286, [⟨18, 17, 375124, 1⟩]⟩
theorem interval55_ok : interval55.valid := by decide +kernel

def interval56 : Interval := ⟨2, 20741519, 20745515, 0, 0, 37962963, -804491286, [⟨18, 17, 375124, 1⟩]⟩
theorem interval56_ok : interval56.valid := by decide +kernel

def interval57 : Interval := ⟨2, 20745516, 20747513, 0, 0, 37962963, -801862266, [⟨18, 17, 374264, 1⟩]⟩
theorem interval57_ok : interval57.valid := by decide +kernel

def interval58 : Interval := ⟨2, 20747514, 20748391, 0, 0, 37962963, -801862266, [⟨18, 17, 374264, 1⟩]⟩
theorem interval58_ok : interval58.valid := by decide +kernel

def interval59 : Interval := ⟨3, 9437172, 10469363, 0, 0, 2825000000, -34227031552, [⟨20, 6, 779783, 32⟩]⟩
theorem interval59_ok : interval59.valid := by decide +kernel

def interval60 : Interval := ⟨3, 10469364, 11501555, 0, 0, 625000000, -30266866200, [⟨12, 3, 1318895, 53⟩]⟩
theorem interval60_ok : interval60.valid := by decide +kernel

def interval61 : Interval := ⟨3, 11501556, 12533747, 0, 0, 532544379, -29995300773, [⟨13, 3, 1202931, 49⟩]⟩
theorem interval61_ok : interval61.valid := by decide +kernel

def interval62 : Interval := ⟨3, 12533748, 13565939, 0, 0, 510204082, -30210680496, [⟨14, 3, 1113206, 46⟩]⟩
theorem interval62_ok : interval62.valid := by decide +kernel

def interval63 : Interval := ⟨3, 13565940, 13983731, 0, 0, 473372781, -30461940312, [⟨13, 3, 1168678, 51⟩]⟩
theorem interval63_ok : interval63.valid := by decide +kernel

def interval64 : Interval := ⟨3, 13983732, 14401523, 0, 0, 473372781, -30236541132, [⟨13, 3, 1160417, 51⟩]⟩
theorem interval64_ok : interval64.valid := by decide +kernel

def interval65 : Interval := ⟨3, 14401524, 15433715, 0, 0, 0, -339125670, [⟨5, 3, 2146560, 2⟩]⟩
theorem interval65_ok : interval65.valid := by decide +kernel

def interval66 : Interval := ⟨3, 15433716, 16465907, 0, 0, 0, -326326090, [⟨5, 3, 2065550, 2⟩]⟩
theorem interval66_ok : interval66.valid := by decide +kernel

def interval67 : Interval := ⟨3, 16465908, 17498099, 0, 0, 0, -436763576, [⟨6, 4, 1571287, 2⟩]⟩
theorem interval67_ok : interval67.valid := by decide +kernel

def interval68 : Interval := ⟨3, 17498100, 18530291, 0, 0, 0, -420657090, [⟨6, 4, 1513350, 2⟩]⟩
theorem interval68_ok : interval68.valid := by decide +kernel

def interval69 : Interval := ⟨3, 18530292, 19562483, 0, 0, 3061224, -521055710, [⟨7, 5, 1202800, 2⟩]⟩
theorem interval69_ok : interval69.valid := by decide +kernel

def interval70 : Interval := ⟨3, 19562484, 20594675, 0, 0, 3125000, -638584200, [⟨8, 6, 985955, 2⟩]⟩
theorem interval70_ok : interval70.valid := by decide +kernel

def interval71 : Interval := ⟨3, 20594676, 20739834, 0, 0, 3407202216, -68450630445, [⟨19, 17, 367524, 75⟩]⟩
theorem interval71_ok : interval71.valid := by decide +kernel

def interval72 : Interval := ⟨3, 20739835, 20744673, 0, 0, 34072022, -1007834114, [⟨19, 17, 367524, 1⟩]⟩
theorem interval72_ok : interval72.valid := by decide +kernel

def interval73 : Interval := ⟨3, 20744674, 20747092, 0, 0, 34072022, -1007834114, [⟨19, 17, 367524, 1⟩]⟩
theorem interval73_ok : interval73.valid := by decide +kernel

def interval74 : Interval := ⟨3, 20747093, 20748302, 0, 0, 34072022, -1007834114, [⟨19, 17, 367524, 1⟩]⟩
theorem interval74_ok : interval74.valid := by decide +kernel

def interval75 : Interval := ⟨3, 20748303, 20748391, 0, 0, 34072022, -1007834114, [⟨19, 17, 367524, 1⟩]⟩
theorem interval75_ok : interval75.valid := by decide +kernel

def interval76 : Interval := ⟨4, 11534322, 12566513, 0, 0, 532544379, -30527845152, [⟨13, 3, 1202931, 49⟩]⟩
theorem interval76_ok : interval76.valid := by decide +kernel

def interval77 : Interval := ⟨4, 12566514, 13598705, 0, 0, 488888889, -30311354976, [⟨15, 3, 1049176, 42⟩]⟩
theorem interval77_ok : interval77.valid := by decide +kernel

def interval78 : Interval := ⟨4, 13598706, 14016497, 0, 0, 45918367347, -3108008735078, [⟨14, 3, 1105708, 4676⟩]⟩
theorem interval78_ok : interval78.valid := by decide +kernel

def interval79 : Interval := ⟨4, 14016498, 14434289, 0, 0, 45918367347, -3065484410773, [⟨14, 3, 1091012, 4676⟩]⟩
theorem interval79_ok : interval79.valid := by decide +kernel

def interval80 : Interval := ⟨4, 14434290, 15466481, 0, 0, 0, -339125670, [⟨5, 3, 2146560, 2⟩]⟩
theorem interval80_ok : interval80.valid := by decide +kernel

def interval81 : Interval := ⟨4, 15466482, 16498673, 0, 0, 0, -326326090, [⟨5, 3, 2065550, 2⟩]⟩
theorem interval81_ok : interval81.valid := by decide +kernel

def interval82 : Interval := ⟨4, 16498674, 17530865, 0, 0, 0, -436763576, [⟨6, 4, 1571287, 2⟩]⟩
theorem interval82_ok : interval82.valid := by decide +kernel

def interval83 : Interval := ⟨4, 17530866, 18563057, 0, 0, 0, -420657090, [⟨6, 4, 1513350, 2⟩]⟩
theorem interval83_ok : interval83.valid := by decide +kernel

def interval84 : Interval := ⟨4, 18563058, 19595249, 0, 0, 0, -536361830, [⟨7, 5, 1202800, 2⟩]⟩
theorem interval84_ok : interval84.valid := by decide +kernel

def interval85 : Interval := ⟨4, 19595250, 20627441, 0, 0, 0, -517401032, [⟨7, 5, 1160287, 2⟩]⟩
theorem interval85_ok : interval85.valid := by decide +kernel

def interval86 : Interval := ⟨4, 20627442, 20734253, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval86_ok : interval86.valid := by decide +kernel

def interval87 : Interval := ⟨4, 20734254, 20741882, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval87_ok : interval87.valid := by decide +kernel

def interval88 : Interval := ⟨4, 20741883, 20745697, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval88_ok : interval88.valid := by decide +kernel

def interval89 : Interval := ⟨4, 20745698, 20747604, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval89_ok : interval89.valid := by decide +kernel

def interval90 : Interval := ⟨4, 20747605, 20748391, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval90_ok : interval90.valid := by decide +kernel

def interval91 : Interval := ⟨5, 13631472, 14041071, 0, 0, 493827160, -31848343295, [⟨9, 3, 1541840, 81⟩]⟩
theorem interval91_ok : interval91.valid := by decide +kernel

def interval92 : Interval := ⟨5, 14041072, 14450671, 0, 0, 493827160, -31547399540, [⟨9, 3, 1527495, 81⟩]⟩
theorem interval92_ok : interval92.valid := by decide +kernel

def interval93 : Interval := ⟨5, 14450672, 15482863, 0, 0, 0, -339125670, [⟨5, 3, 2146560, 2⟩]⟩
theorem interval93_ok : interval93.valid := by decide +kernel

def interval94 : Interval := ⟨5, 15482864, 16515055, 0, 0, 0, -326326090, [⟨5, 3, 2065550, 2⟩]⟩
theorem interval94_ok : interval94.valid := by decide +kernel

def interval95 : Interval := ⟨5, 16515056, 17547247, 0, 0, 0, -436763576, [⟨6, 4, 1571287, 2⟩]⟩
theorem interval95_ok : interval95.valid := by decide +kernel

def interval96 : Interval := ⟨5, 17547248, 18579439, 0, 0, 0, -420657090, [⟨6, 4, 1513350, 2⟩]⟩
theorem interval96_ok : interval96.valid := by decide +kernel

def interval97 : Interval := ⟨5, 18579440, 19611631, 0, 0, 0, -536361830, [⟨7, 5, 1202800, 2⟩]⟩
theorem interval97_ok : interval97.valid := by decide +kernel

def interval98 : Interval := ⟨5, 19611632, 20643823, 0, 0, 0, -517401032, [⟨7, 5, 1160287, 2⟩]⟩
theorem interval98_ok : interval98.valid := by decide +kernel

def interval99 : Interval := ⟨5, 20643824, 20736300, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval99_ok : interval99.valid := by decide +kernel

def interval100 : Interval := ⟨5, 20736301, 20742906, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval100_ok : interval100.valid := by decide +kernel

def interval101 : Interval := ⟨5, 20742907, 20746209, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval101_ok : interval101.valid := by decide +kernel

def interval102 : Interval := ⟨5, 20746210, 20747860, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval102_ok : interval102.valid := by decide +kernel

def interval103 : Interval := ⟨5, 20747861, 20748391, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval103_ok : interval103.valid := by decide +kernel

def interval104 : Interval := ⟨6, 15728622, 16760813, 0, 0, 0, -213357085, [⟨6, 3, 1855474, 1⟩]⟩
theorem interval104_ok : interval104.valid := by decide +kernel

def interval105 : Interval := ⟨6, 16760814, 17793005, 0, 0, 0, -432622488, [⟨6, 4, 1556391, 2⟩]⟩
theorem interval105_ok : interval105.valid := by decide +kernel

def interval106 : Interval := ⟨6, 17793006, 18825197, 0, 0, 0, -416814296, [⟨6, 4, 1499527, 2⟩]⟩
theorem interval106_ok : interval106.valid := by decide +kernel

def interval107 : Interval := ⟨6, 18825198, 19857389, 0, 0, 0, -528613026, [⟨7, 5, 1185426, 2⟩]⟩
theorem interval107_ok : interval107.valid := by decide +kernel

def interval108 : Interval := ⟨6, 19857390, 20735572, 0, 0, 0, -513768362, [⟨7, 5, 1152142, 2⟩]⟩
theorem interval108_ok : interval108.valid := by decide +kernel

def interval109 : Interval := ⟨6, 20735573, 20742542, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval109_ok : interval109.valid := by decide +kernel

def interval110 : Interval := ⟨6, 20742543, 20746027, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval110_ok : interval110.valid := by decide +kernel

def interval111 : Interval := ⟨6, 20746028, 20747769, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval111_ok : interval111.valid := by decide +kernel

def interval112 : Interval := ⟨6, 20747770, 20748391, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval112_ok : interval112.valid := by decide +kernel

def interval113 : Interval := ⟨7, 17825772, 18857963, 0, 0, 0, -416814296, [⟨6, 4, 1499527, 2⟩]⟩
theorem interval113_ok : interval113.valid := by decide +kernel

def interval114 : Interval := ⟨7, 18857964, 19890155, 0, 0, 0, -528613026, [⟨7, 5, 1185426, 2⟩]⟩
theorem interval114_ok : interval114.valid := by decide +kernel

def interval115 : Interval := ⟨7, 19890156, 20736084, 0, 0, 0, -513768362, [⟨7, 5, 1152142, 2⟩]⟩
theorem interval115_ok : interval115.valid := by decide +kernel

def interval116 : Interval := ⟨7, 20736085, 20742798, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval116_ok : interval116.valid := by decide +kernel

def interval117 : Interval := ⟨7, 20742799, 20746155, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval117_ok : interval117.valid := by decide +kernel

def interval118 : Interval := ⟨7, 20746156, 20747833, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval118_ok : interval118.valid := by decide +kernel

def interval119 : Interval := ⟨7, 20747834, 20748391, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval119_ok : interval119.valid := by decide +kernel

def interval120 : Interval := ⟨8, 19922922, 20736596, 0, 0, 0, -513768362, [⟨7, 5, 1152142, 2⟩]⟩
theorem interval120_ok : interval120.valid := by decide +kernel

def interval121 : Interval := ⟨8, 20736597, 20743054, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval121_ok : interval121.valid := by decide +kernel

def interval122 : Interval := ⟨8, 20743055, 20746283, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval122_ok : interval122.valid := by decide +kernel

def interval123 : Interval := ⟨8, 20746284, 20747897, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval123_ok : interval123.valid := by decide +kernel

def interval124 : Interval := ⟨8, 20747898, 20748391, 40625000, 3125000, 0, -656513570, [⟨8, 6, 980066, 2⟩]⟩
theorem interval124_ok : interval124.valid := by decide +kernel

theorem interval_cover (b W : ℕ) (hb : b ≤ 8)
    (hlo : (3+2*b)*wY-3 ≤ W) (hhi : W ≤ 20748391) :
    ∃ c : Interval, c.valid ∧ c.b = b ∧ c.lower ≤ W ∧ W ≤ c.upper := by
  norm_num [wY] at hlo
  interval_cases b
  · by_cases split14499833 : W ≤ 14499833
    · by_cases split8306681 : W ≤ 8306681
      · by_cases split5210105 : W ≤ 5210105
        · by_cases split4177913 : W ≤ 4177913
          · exact ⟨interval0, interval0_ok, rfl, by change 3145722 ≤ W; omega, by change W ≤ 4177913; omega⟩
          · exact ⟨interval1, interval1_ok, rfl, by change 4177914 ≤ W; omega, by change W ≤ 5210105; omega⟩
        · by_cases split6242297 : W ≤ 6242297
          · exact ⟨interval2, interval2_ok, rfl, by change 5210106 ≤ W; omega, by change W ≤ 6242297; omega⟩
          · by_cases split7274489 : W ≤ 7274489
            · exact ⟨interval3, interval3_ok, rfl, by change 6242298 ≤ W; omega, by change W ≤ 7274489; omega⟩
            · exact ⟨interval4, interval4_ok, rfl, by change 7274490 ≤ W; omega, by change W ≤ 8306681; omega⟩
      · by_cases split11403257 : W ≤ 11403257
        · by_cases split9338873 : W ≤ 9338873
          · exact ⟨interval5, interval5_ok, rfl, by change 8306682 ≤ W; omega, by change W ≤ 9338873; omega⟩
          · by_cases split10371065 : W ≤ 10371065
            · exact ⟨interval6, interval6_ok, rfl, by change 9338874 ≤ W; omega, by change W ≤ 10371065; omega⟩
            · exact ⟨interval7, interval7_ok, rfl, by change 10371066 ≤ W; omega, by change W ≤ 11403257; omega⟩
        · by_cases split12435449 : W ≤ 12435449
          · exact ⟨interval8, interval8_ok, rfl, by change 11403258 ≤ W; omega, by change W ≤ 12435449; omega⟩
          · by_cases split13467641 : W ≤ 13467641
            · exact ⟨interval9, interval9_ok, rfl, by change 12435450 ≤ W; omega, by change W ≤ 13467641; omega⟩
            · exact ⟨interval10, interval10_ok, rfl, by change 13467642 ≤ W; omega, by change W ≤ 14499833; omega⟩
    · by_cases split19660793 : W ≤ 19660793
      · by_cases split16564217 : W ≤ 16564217
        · by_cases split15532025 : W ≤ 15532025
          · exact ⟨interval11, interval11_ok, rfl, by change 14499834 ≤ W; omega, by change W ≤ 15532025; omega⟩
          · exact ⟨interval12, interval12_ok, rfl, by change 15532026 ≤ W; omega, by change W ≤ 16564217; omega⟩
        · by_cases split17596409 : W ≤ 17596409
          · exact ⟨interval13, interval13_ok, rfl, by change 16564218 ≤ W; omega, by change W ≤ 17596409; omega⟩
          · by_cases split18628601 : W ≤ 18628601
            · exact ⟨interval14, interval14_ok, rfl, by change 17596410 ≤ W; omega, by change W ≤ 18628601; omega⟩
            · exact ⟨interval15, interval15_ok, rfl, by change 18628602 ≤ W; omega, by change W ≤ 19660793; omega⟩
      · by_cases split20742446 : W ≤ 20742446
        · by_cases split20692985 : W ≤ 20692985
          · exact ⟨interval16, interval16_ok, rfl, by change 19660794 ≤ W; omega, by change W ≤ 20692985; omega⟩
          · by_cases split20735380 : W ≤ 20735380
            · exact ⟨interval17, interval17_ok, rfl, by change 20692986 ≤ W; omega, by change W ≤ 20735380; omega⟩
            · exact ⟨interval18, interval18_ok, rfl, by change 20735381 ≤ W; omega, by change W ≤ 20742446; omega⟩
        · by_cases split20745979 : W ≤ 20745979
          · exact ⟨interval19, interval19_ok, rfl, by change 20742447 ≤ W; omega, by change W ≤ 20745979; omega⟩
          · by_cases split20747745 : W ≤ 20747745
            · exact ⟨interval20, interval20_ok, rfl, by change 20745980 ≤ W; omega, by change W ≤ 20747745; omega⟩
            · exact ⟨interval21, interval21_ok, rfl, by change 20747746 ≤ W; omega, by change W ≤ 20748391; omega⟩
  · by_cases split15564791 : W ≤ 15564791
    · by_cases split10403831 : W ≤ 10403831
      · by_cases split7307255 : W ≤ 7307255
        · by_cases split6275063 : W ≤ 6275063
          · exact ⟨interval22, interval22_ok, rfl, by change 5242872 ≤ W; omega, by change W ≤ 6275063; omega⟩
          · exact ⟨interval23, interval23_ok, rfl, by change 6275064 ≤ W; omega, by change W ≤ 7307255; omega⟩
        · by_cases split8339447 : W ≤ 8339447
          · exact ⟨interval24, interval24_ok, rfl, by change 7307256 ≤ W; omega, by change W ≤ 8339447; omega⟩
          · by_cases split9371639 : W ≤ 9371639
            · exact ⟨interval25, interval25_ok, rfl, by change 8339448 ≤ W; omega, by change W ≤ 9371639; omega⟩
            · exact ⟨interval26, interval26_ok, rfl, by change 9371640 ≤ W; omega, by change W ≤ 10403831; omega⟩
      · by_cases split12468215 : W ≤ 12468215
        · by_cases split11436023 : W ≤ 11436023
          · exact ⟨interval27, interval27_ok, rfl, by change 10403832 ≤ W; omega, by change W ≤ 11436023; omega⟩
          · exact ⟨interval28, interval28_ok, rfl, by change 11436024 ≤ W; omega, by change W ≤ 12468215; omega⟩
        · by_cases split13500407 : W ≤ 13500407
          · exact ⟨interval29, interval29_ok, rfl, by change 12468216 ≤ W; omega, by change W ≤ 13500407; omega⟩
          · by_cases split14532599 : W ≤ 14532599
            · exact ⟨interval30, interval30_ok, rfl, by change 13500408 ≤ W; omega, by change W ≤ 14532599; omega⟩
            · exact ⟨interval31, interval31_ok, rfl, by change 14532600 ≤ W; omega, by change W ≤ 15564791; omega⟩
    · by_cases split20725751 : W ≤ 20725751
      · by_cases split17629175 : W ≤ 17629175
        · by_cases split16596983 : W ≤ 16596983
          · exact ⟨interval32, interval32_ok, rfl, by change 15564792 ≤ W; omega, by change W ≤ 16596983; omega⟩
          · exact ⟨interval33, interval33_ok, rfl, by change 16596984 ≤ W; omega, by change W ≤ 17629175; omega⟩
        · by_cases split18661367 : W ≤ 18661367
          · exact ⟨interval34, interval34_ok, rfl, by change 17629176 ≤ W; omega, by change W ≤ 18661367; omega⟩
          · by_cases split19693559 : W ≤ 19693559
            · exact ⟨interval35, interval35_ok, rfl, by change 18661368 ≤ W; omega, by change W ≤ 19693559; omega⟩
            · exact ⟨interval36, interval36_ok, rfl, by change 19693560 ≤ W; omega, by change W ≤ 20725751; omega⟩
      · by_cases split20743571 : W ≤ 20743571
        · by_cases split20737631 : W ≤ 20737631
          · exact ⟨interval37, interval37_ok, rfl, by change 20725752 ≤ W; omega, by change W ≤ 20737631; omega⟩
          · exact ⟨interval38, interval38_ok, rfl, by change 20737632 ≤ W; omega, by change W ≤ 20743571; omega⟩
        · by_cases split20746541 : W ≤ 20746541
          · exact ⟨interval39, interval39_ok, rfl, by change 20743572 ≤ W; omega, by change W ≤ 20746541; omega⟩
          · by_cases split20748026 : W ≤ 20748026
            · exact ⟨interval40, interval40_ok, rfl, by change 20746542 ≤ W; omega, by change W ≤ 20748026; omega⟩
            · exact ⟨interval41, interval41_ok, rfl, by change 20748027 ≤ W; omega, by change W ≤ 20748391; omega⟩
  · by_cases split15597557 : W ≤ 15597557
    · by_cases split11468789 : W ≤ 11468789
      · by_cases split9404405 : W ≤ 9404405
        · by_cases split8372213 : W ≤ 8372213
          · exact ⟨interval42, interval42_ok, rfl, by change 7340022 ≤ W; omega, by change W ≤ 8372213; omega⟩
          · exact ⟨interval43, interval43_ok, rfl, by change 8372214 ≤ W; omega, by change W ≤ 9404405; omega⟩
        · by_cases split10436597 : W ≤ 10436597
          · exact ⟨interval44, interval44_ok, rfl, by change 9404406 ≤ W; omega, by change W ≤ 10436597; omega⟩
          · exact ⟨interval45, interval45_ok, rfl, by change 10436598 ≤ W; omega, by change W ≤ 11468789; omega⟩
      · by_cases split13533173 : W ≤ 13533173
        · by_cases split12500981 : W ≤ 12500981
          · exact ⟨interval46, interval46_ok, rfl, by change 11468790 ≤ W; omega, by change W ≤ 12500981; omega⟩
          · exact ⟨interval47, interval47_ok, rfl, by change 12500982 ≤ W; omega, by change W ≤ 13533173; omega⟩
        · by_cases split14565365 : W ≤ 14565365
          · exact ⟨interval48, interval48_ok, rfl, by change 13533174 ≤ W; omega, by change W ≤ 14565365; omega⟩
          · exact ⟨interval49, interval49_ok, rfl, by change 14565366 ≤ W; omega, by change W ≤ 15597557; omega⟩
    · by_cases split19726325 : W ≤ 19726325
      · by_cases split17661941 : W ≤ 17661941
        · by_cases split16629749 : W ≤ 16629749
          · exact ⟨interval50, interval50_ok, rfl, by change 15597558 ≤ W; omega, by change W ≤ 16629749; omega⟩
          · exact ⟨interval51, interval51_ok, rfl, by change 16629750 ≤ W; omega, by change W ≤ 17661941; omega⟩
        · by_cases split18694133 : W ≤ 18694133
          · exact ⟨interval52, interval52_ok, rfl, by change 17661942 ≤ W; omega, by change W ≤ 18694133; omega⟩
          · exact ⟨interval53, interval53_ok, rfl, by change 18694134 ≤ W; omega, by change W ≤ 19726325; omega⟩
      · by_cases split20741518 : W ≤ 20741518
        · by_cases split20733524 : W ≤ 20733524
          · exact ⟨interval54, interval54_ok, rfl, by change 19726326 ≤ W; omega, by change W ≤ 20733524; omega⟩
          · exact ⟨interval55, interval55_ok, rfl, by change 20733525 ≤ W; omega, by change W ≤ 20741518; omega⟩
        · by_cases split20745515 : W ≤ 20745515
          · exact ⟨interval56, interval56_ok, rfl, by change 20741519 ≤ W; omega, by change W ≤ 20745515; omega⟩
          · by_cases split20747513 : W ≤ 20747513
            · exact ⟨interval57, interval57_ok, rfl, by change 20745516 ≤ W; omega, by change W ≤ 20747513; omega⟩
            · exact ⟨interval58, interval58_ok, rfl, by change 20747514 ≤ W; omega, by change W ≤ 20748391; omega⟩
  · by_cases split16465907 : W ≤ 16465907
    · by_cases split13565939 : W ≤ 13565939
      · by_cases split11501555 : W ≤ 11501555
        · by_cases split10469363 : W ≤ 10469363
          · exact ⟨interval59, interval59_ok, rfl, by change 9437172 ≤ W; omega, by change W ≤ 10469363; omega⟩
          · exact ⟨interval60, interval60_ok, rfl, by change 10469364 ≤ W; omega, by change W ≤ 11501555; omega⟩
        · by_cases split12533747 : W ≤ 12533747
          · exact ⟨interval61, interval61_ok, rfl, by change 11501556 ≤ W; omega, by change W ≤ 12533747; omega⟩
          · exact ⟨interval62, interval62_ok, rfl, by change 12533748 ≤ W; omega, by change W ≤ 13565939; omega⟩
      · by_cases split14401523 : W ≤ 14401523
        · by_cases split13983731 : W ≤ 13983731
          · exact ⟨interval63, interval63_ok, rfl, by change 13565940 ≤ W; omega, by change W ≤ 13983731; omega⟩
          · exact ⟨interval64, interval64_ok, rfl, by change 13983732 ≤ W; omega, by change W ≤ 14401523; omega⟩
        · by_cases split15433715 : W ≤ 15433715
          · exact ⟨interval65, interval65_ok, rfl, by change 14401524 ≤ W; omega, by change W ≤ 15433715; omega⟩
          · exact ⟨interval66, interval66_ok, rfl, by change 15433716 ≤ W; omega, by change W ≤ 16465907; omega⟩
    · by_cases split20594675 : W ≤ 20594675
      · by_cases split18530291 : W ≤ 18530291
        · by_cases split17498099 : W ≤ 17498099
          · exact ⟨interval67, interval67_ok, rfl, by change 16465908 ≤ W; omega, by change W ≤ 17498099; omega⟩
          · exact ⟨interval68, interval68_ok, rfl, by change 17498100 ≤ W; omega, by change W ≤ 18530291; omega⟩
        · by_cases split19562483 : W ≤ 19562483
          · exact ⟨interval69, interval69_ok, rfl, by change 18530292 ≤ W; omega, by change W ≤ 19562483; omega⟩
          · exact ⟨interval70, interval70_ok, rfl, by change 19562484 ≤ W; omega, by change W ≤ 20594675; omega⟩
      · by_cases split20744673 : W ≤ 20744673
        · by_cases split20739834 : W ≤ 20739834
          · exact ⟨interval71, interval71_ok, rfl, by change 20594676 ≤ W; omega, by change W ≤ 20739834; omega⟩
          · exact ⟨interval72, interval72_ok, rfl, by change 20739835 ≤ W; omega, by change W ≤ 20744673; omega⟩
        · by_cases split20747092 : W ≤ 20747092
          · exact ⟨interval73, interval73_ok, rfl, by change 20744674 ≤ W; omega, by change W ≤ 20747092; omega⟩
          · by_cases split20748302 : W ≤ 20748302
            · exact ⟨interval74, interval74_ok, rfl, by change 20747093 ≤ W; omega, by change W ≤ 20748302; omega⟩
            · exact ⟨interval75, interval75_ok, rfl, by change 20748303 ≤ W; omega, by change W ≤ 20748391; omega⟩
  · by_cases split17530865 : W ≤ 17530865
    · by_cases split14016497 : W ≤ 14016497
      · by_cases split12566513 : W ≤ 12566513
        · exact ⟨interval76, interval76_ok, rfl, by change 11534322 ≤ W; omega, by change W ≤ 12566513; omega⟩
        · by_cases split13598705 : W ≤ 13598705
          · exact ⟨interval77, interval77_ok, rfl, by change 12566514 ≤ W; omega, by change W ≤ 13598705; omega⟩
          · exact ⟨interval78, interval78_ok, rfl, by change 13598706 ≤ W; omega, by change W ≤ 14016497; omega⟩
      · by_cases split15466481 : W ≤ 15466481
        · by_cases split14434289 : W ≤ 14434289
          · exact ⟨interval79, interval79_ok, rfl, by change 14016498 ≤ W; omega, by change W ≤ 14434289; omega⟩
          · exact ⟨interval80, interval80_ok, rfl, by change 14434290 ≤ W; omega, by change W ≤ 15466481; omega⟩
        · by_cases split16498673 : W ≤ 16498673
          · exact ⟨interval81, interval81_ok, rfl, by change 15466482 ≤ W; omega, by change W ≤ 16498673; omega⟩
          · exact ⟨interval82, interval82_ok, rfl, by change 16498674 ≤ W; omega, by change W ≤ 17530865; omega⟩
    · by_cases split20734253 : W ≤ 20734253
      · by_cases split19595249 : W ≤ 19595249
        · by_cases split18563057 : W ≤ 18563057
          · exact ⟨interval83, interval83_ok, rfl, by change 17530866 ≤ W; omega, by change W ≤ 18563057; omega⟩
          · exact ⟨interval84, interval84_ok, rfl, by change 18563058 ≤ W; omega, by change W ≤ 19595249; omega⟩
        · by_cases split20627441 : W ≤ 20627441
          · exact ⟨interval85, interval85_ok, rfl, by change 19595250 ≤ W; omega, by change W ≤ 20627441; omega⟩
          · exact ⟨interval86, interval86_ok, rfl, by change 20627442 ≤ W; omega, by change W ≤ 20734253; omega⟩
      · by_cases split20745697 : W ≤ 20745697
        · by_cases split20741882 : W ≤ 20741882
          · exact ⟨interval87, interval87_ok, rfl, by change 20734254 ≤ W; omega, by change W ≤ 20741882; omega⟩
          · exact ⟨interval88, interval88_ok, rfl, by change 20741883 ≤ W; omega, by change W ≤ 20745697; omega⟩
        · by_cases split20747604 : W ≤ 20747604
          · exact ⟨interval89, interval89_ok, rfl, by change 20745698 ≤ W; omega, by change W ≤ 20747604; omega⟩
          · exact ⟨interval90, interval90_ok, rfl, by change 20747605 ≤ W; omega, by change W ≤ 20748391; omega⟩
  · by_cases split18579439 : W ≤ 18579439
    · by_cases split15482863 : W ≤ 15482863
      · by_cases split14041071 : W ≤ 14041071
        · exact ⟨interval91, interval91_ok, rfl, by change 13631472 ≤ W; omega, by change W ≤ 14041071; omega⟩
        · by_cases split14450671 : W ≤ 14450671
          · exact ⟨interval92, interval92_ok, rfl, by change 14041072 ≤ W; omega, by change W ≤ 14450671; omega⟩
          · exact ⟨interval93, interval93_ok, rfl, by change 14450672 ≤ W; omega, by change W ≤ 15482863; omega⟩
      · by_cases split16515055 : W ≤ 16515055
        · exact ⟨interval94, interval94_ok, rfl, by change 15482864 ≤ W; omega, by change W ≤ 16515055; omega⟩
        · by_cases split17547247 : W ≤ 17547247
          · exact ⟨interval95, interval95_ok, rfl, by change 16515056 ≤ W; omega, by change W ≤ 17547247; omega⟩
          · exact ⟨interval96, interval96_ok, rfl, by change 17547248 ≤ W; omega, by change W ≤ 18579439; omega⟩
    · by_cases split20736300 : W ≤ 20736300
      · by_cases split19611631 : W ≤ 19611631
        · exact ⟨interval97, interval97_ok, rfl, by change 18579440 ≤ W; omega, by change W ≤ 19611631; omega⟩
        · by_cases split20643823 : W ≤ 20643823
          · exact ⟨interval98, interval98_ok, rfl, by change 19611632 ≤ W; omega, by change W ≤ 20643823; omega⟩
          · exact ⟨interval99, interval99_ok, rfl, by change 20643824 ≤ W; omega, by change W ≤ 20736300; omega⟩
      · by_cases split20746209 : W ≤ 20746209
        · by_cases split20742906 : W ≤ 20742906
          · exact ⟨interval100, interval100_ok, rfl, by change 20736301 ≤ W; omega, by change W ≤ 20742906; omega⟩
          · exact ⟨interval101, interval101_ok, rfl, by change 20742907 ≤ W; omega, by change W ≤ 20746209; omega⟩
        · by_cases split20747860 : W ≤ 20747860
          · exact ⟨interval102, interval102_ok, rfl, by change 20746210 ≤ W; omega, by change W ≤ 20747860; omega⟩
          · exact ⟨interval103, interval103_ok, rfl, by change 20747861 ≤ W; omega, by change W ≤ 20748391; omega⟩
  · by_cases split19857389 : W ≤ 19857389
    · by_cases split17793005 : W ≤ 17793005
      · by_cases split16760813 : W ≤ 16760813
        · exact ⟨interval104, interval104_ok, rfl, by change 15728622 ≤ W; omega, by change W ≤ 16760813; omega⟩
        · exact ⟨interval105, interval105_ok, rfl, by change 16760814 ≤ W; omega, by change W ≤ 17793005; omega⟩
      · by_cases split18825197 : W ≤ 18825197
        · exact ⟨interval106, interval106_ok, rfl, by change 17793006 ≤ W; omega, by change W ≤ 18825197; omega⟩
        · exact ⟨interval107, interval107_ok, rfl, by change 18825198 ≤ W; omega, by change W ≤ 19857389; omega⟩
    · by_cases split20742542 : W ≤ 20742542
      · by_cases split20735572 : W ≤ 20735572
        · exact ⟨interval108, interval108_ok, rfl, by change 19857390 ≤ W; omega, by change W ≤ 20735572; omega⟩
        · exact ⟨interval109, interval109_ok, rfl, by change 20735573 ≤ W; omega, by change W ≤ 20742542; omega⟩
      · by_cases split20746027 : W ≤ 20746027
        · exact ⟨interval110, interval110_ok, rfl, by change 20742543 ≤ W; omega, by change W ≤ 20746027; omega⟩
        · by_cases split20747769 : W ≤ 20747769
          · exact ⟨interval111, interval111_ok, rfl, by change 20746028 ≤ W; omega, by change W ≤ 20747769; omega⟩
          · exact ⟨interval112, interval112_ok, rfl, by change 20747770 ≤ W; omega, by change W ≤ 20748391; omega⟩
  · by_cases split20736084 : W ≤ 20736084
    · by_cases split18857963 : W ≤ 18857963
      · exact ⟨interval113, interval113_ok, rfl, by change 17825772 ≤ W; omega, by change W ≤ 18857963; omega⟩
      · by_cases split19890155 : W ≤ 19890155
        · exact ⟨interval114, interval114_ok, rfl, by change 18857964 ≤ W; omega, by change W ≤ 19890155; omega⟩
        · exact ⟨interval115, interval115_ok, rfl, by change 19890156 ≤ W; omega, by change W ≤ 20736084; omega⟩
    · by_cases split20746155 : W ≤ 20746155
      · by_cases split20742798 : W ≤ 20742798
        · exact ⟨interval116, interval116_ok, rfl, by change 20736085 ≤ W; omega, by change W ≤ 20742798; omega⟩
        · exact ⟨interval117, interval117_ok, rfl, by change 20742799 ≤ W; omega, by change W ≤ 20746155; omega⟩
      · by_cases split20747833 : W ≤ 20747833
        · exact ⟨interval118, interval118_ok, rfl, by change 20746156 ≤ W; omega, by change W ≤ 20747833; omega⟩
        · exact ⟨interval119, interval119_ok, rfl, by change 20747834 ≤ W; omega, by change W ≤ 20748391; omega⟩
  · by_cases split20743054 : W ≤ 20743054
    · by_cases split20736596 : W ≤ 20736596
      · exact ⟨interval120, interval120_ok, rfl, by change 19922922 ≤ W; omega, by change W ≤ 20736596; omega⟩
      · exact ⟨interval121, interval121_ok, rfl, by change 20736597 ≤ W; omega, by change W ≤ 20743054; omega⟩
    · by_cases split20746283 : W ≤ 20746283
      · exact ⟨interval122, interval122_ok, rfl, by change 20743055 ≤ W; omega, by change W ≤ 20746283; omega⟩
      · by_cases split20747897 : W ≤ 20747897
        · exact ⟨interval123, interval123_ok, rfl, by change 20746284 ≤ W; omega, by change W ≤ 20747897; omega⟩
        · exact ⟨interval124, interval124_ok, rfl, by change 20747898 ≤ W; omega, by change W ≤ 20748391; omega⟩


theorem quotient_surplus {ι : Type*} [Fintype ι] (t : Ticket) {lower upper W : ℕ} {k : ι → ℕ}
    (ht : t.valid upper = true) (hlo : lower ≤ W) (hN : Fintype.card ι = N)
    (h : (↑(∑ i, t.orderCost (k i)) : ℤ) < t.base lower) :
    let V := varsKerDExact wY t.weight t.s - varsKerDExact wY (t.weight-W) (t.s-3)
    N * rankKerD t.m t.s * (t.height+1) + V * (t.weight/wY) <
      V * (t.height+1) + (∑ i : ι, rankKerD (t.m - min (k i) t.m) (t.s-3))*(t.height-196+1) := by
  classical
  dsimp only
  unfold Ticket.valid at ht
  obtain ⟨_,_,hH,hwidth,_⟩ := of_decide_eq_true ht
  let R := rankKerD t.m t.s
  let V := varsKerDExact wY t.weight t.s - varsKerDExact wY (t.weight-W) (t.s-3)
  let U := ∑ i : ι, rankKerD (t.m - min (k i) t.m) (t.s-3)
  let cost := t.height - 196 + 1
  have hcost : t.height - 195 = cost := by dsimp [cost]; omega
  have hV : t.columns lower ≤ V := by
    unfold Ticket.columns V
    rw [← fmE_eq, ← fmE_eq]
    exact Nat.sub_le_sub_left
      (B6401QuotBridge.varsKerDExact_mono_W wY (t.s-3) (by decide) (by omega)) _
  have hsum : (↑(∑ i, t.orderCost (k i)) : ℤ) = (cost : ℤ)*(N*(R : ℤ)-(U : ℤ)) := by
    have heq (i : ι) : t.m - min (k i) t.m = t.m - k i := by omega
    have hr (i : ι) : rankKerD (t.m-k i) (t.s-3) ≤ R :=
      (rankKerD_mono_left _ (Nat.sub_le _ _)).trans (rankKerD_mono_right _ (Nat.sub_le _ _))
    rw [Nat.cast_sum]
    calc
      _ = ∑ i : ι, (cost : ℤ) * ((R : ℤ) - ↑(rankKerD (t.m-min (k i) t.m) (t.s-3))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Ticket.orderCost, hcost, ← fmR_eq, ← fmR_eq, Nat.cast_mul, Nat.cast_sub (hr i), heq]
      _ = _ := by
        have hconst : (∑ _ : ι, (R : ℤ)) = (N : ℤ)*(R : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, hN, nsmul_eq_mul] <;> rfl
        have hcast : (U : ℤ) = ∑ i : ι, (rankKerD (t.m-min (k i) t.m) (t.s-3) : ℤ) :=
          Nat.cast_sum _ _
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hconst, hcast]
  have hbase : t.base lower ≤ (V : ℤ)*↑(t.height+1-t.weight/wY) - N*(R : ℤ)*196 := by
    unfold Ticket.base
    rw [← fmR_eq]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hV) (by positivity)) _
  rw [hsum] at h
  have he : (↑(t.height+1-t.weight/wY) : ℤ) = (t.height : ℤ)+1-(t.weight/wY : ℕ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast <;> rfl
  rw [he] at hbase
  have hd : (cost : ℤ)+196 = (t.height : ℤ)+1 := by
    change (↑(t.height - 196) : ℤ) + 1 + 196 = (t.height : ℤ) + 1
    rw [Nat.cast_sub hH]
    ring
  have hbase' : t.base lower ≤ (V : ℤ)*((cost : ℤ)+196-(t.weight/wY : ℕ)) - N*(R : ℤ)*196 := by
    rw [hd]
    exact hbase
  change N*R*(t.height+1)+V*(t.weight/wY) < V*(t.height+1)+U*cost
  have hfin : (N : ℤ)*(R : ℤ)*((t.height:ℤ)+1)+(V : ℤ)*(t.weight/wY : ℕ) <
      (V : ℤ)*((t.height:ℤ)+1)+(U : ℤ)*(cost : ℤ) := by
    let common : ℤ := (N : ℤ)*(R : ℤ)*196 + (V : ℤ)*(t.weight/wY : ℕ) + (U : ℤ)*(cost : ℤ)
    have hs : (cost : ℤ)*(N*(R : ℤ)-(U : ℤ))+common <
        (V : ℤ)*((cost : ℤ)+196-(t.weight/wY : ℕ)) - N*(R : ℤ)*196+common :=
      add_lt_add_of_lt_of_le (lt_of_lt_of_le h hbase') le_rfl
    rw [← hd]
    convert hs using 1 <;> dsimp [common] <;> ring
  exact_mod_cast hfin


end ProximityPrize.SubmissionBinaryLower.B6410CubicCase
