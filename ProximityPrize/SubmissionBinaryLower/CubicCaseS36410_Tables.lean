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

abbrev A : ℕ := 1480504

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

def Ticket.resultantHeight (t : Ticket) : ℕ := 3 * t.height + t.s * 253

def Ticket.columns (t : Ticket) (lower : ℕ) : ℕ :=
  fmE wY t.weight t.s - fmE wY (t.weight - lower) (t.s - 3)

def Ticket.orderCost (t : Ticket) (k : ℕ) : ℕ :=
  (t.height - 252) * (fmR t.m t.s - fmR (t.m-k) (t.s-3))

def Ticket.base (t : Ticket) (lower : ℕ) : ℤ :=
  (t.columns lower : ℤ) * (t.height + 1 - (t.weight/wY) : ℕ) - N * fmR t.m t.s * 253

def Ticket.valid (upper : ℕ) (t : Ticket) : Bool :=
  decide (0 < t.m ∧ 3 ≤ t.s ∧ 253 ≤ t.height ∧ t.weight / wY ≤ t.height ∧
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

def c0_3145722 : Interval := ⟨0, 3145722, 4177913, 0, 0, 21319729200, -31187536650, [⟨21, 17, 844299, 50⟩]⟩
theorem c0_3145722_ok : c0_3145722.valid := by decide +kernel
def c1_4177914 : Interval := ⟨0, 4177914, 5210105, 0, 0, 20214240800, -32760813800, [⟨23, 17, 717904, 50⟩]⟩
theorem c1_4177914_ok : c1_4177914.valid := by decide +kernel
def c2_5210106 : Interval := ⟨0, 5210106, 6242297, 0, 0, 18487927950, -35763928800, [⟨25, 17, 626779, 50⟩]⟩
theorem c2_5210106_ok : c2_5210106.valid := by decide +kernel
def c3_6242298 : Interval := ⟨0, 6242298, 7274489, 0, 0, 18267659100, -39784608900, [⟨28, 17, 537773, 50⟩]⟩
theorem c3_6242298_ok : c3_6242298.valid := by decide +kernel
def c4_7274490 : Interval := ⟨0, 7274490, 8306681, 0, 0, 17413281600, -45597806400, [⟨31, 17, 472226, 50⟩]⟩
theorem c4_7274490_ok : c4_7274490.valid := by decide +kernel
def c5_8306682 : Interval := ⟨0, 8306682, 9338873, 0, 0, 18409520800, -61656843600, [⟨39, 17, 379589, 50⟩]⟩
theorem c5_8306682_ok : c5_8306682.valid := by decide +kernel
def c6_9338874 : Interval := ⟨0, 9338874, 10371065, 0, 0, 7760089600, -68733637450, [⟨32, 17, 420887, 50⟩]⟩
theorem c6_9338874_ok : c6_9338874.valid := by decide +kernel
def c7_10371066 : Interval := ⟨0, 10371066, 11403257, 0, 0, 6497366300, -51517954400, [⟨26, 17, 461506, 50⟩]⟩
theorem c7_10371066_ok : c7_10371066.valid := by decide +kernel
def c8_11403258 : Interval := ⟨0, 11403258, 12435449, 0, 0, 5826819600, -44853653600, [⟨24, 17, 462820, 50⟩]⟩
theorem c8_11403258_ok : c8_11403258.valid := by decide +kernel
def c9_12435450 : Interval := ⟨0, 12435450, 13467641, 0, 0, 4947340125, -36374233225, [⟨21, 17, 473600, 50⟩]⟩
theorem c9_12435450_ok : c9_12435450.valid := by decide +kernel
def c10_13467642 : Interval := ⟨0, 13467642, 14499833, 0, 0, 4162263950, -34396171050, [⟨20, 17, 462820, 50⟩]⟩
theorem c10_13467642_ok : c10_13467642.valid := by decide +kernel
def c11_14499834 : Interval := ⟨0, 14499834, 15532025, 0, 0, 3740871750, -31022178000, [⟨19, 17, 452517, 50⟩]⟩
theorem c11_14499834_ok : c11_14499834.valid := by decide +kernel
def c12_15532026 : Interval := ⟨0, 15532026, 16564217, 0, 0, 3328751475, -27852069425, [⟨18, 17, 441460, 50⟩]⟩
theorem c12_15532026_ok : c12_15532026.valid := by decide +kernel
def c13_16564218 : Interval := ⟨0, 16564218, 17596409, 0, 0, 3190148500, -26691259600, [⟨18, 17, 423078, 50⟩]⟩
theorem c13_16564218_ok : c13_16564218.valid := by decide +kernel
def c14_17596410 : Interval := ⟨0, 17596410, 18628601, 0, 0, 2770765725, -27532086325, [⟨18, 17, 405148, 50⟩]⟩
theorem c14_17596410_ok : c14_17596410.valid := by decide +kernel
def c15_18628602 : Interval := ⟨0, 18628602, 19660793, 0, 0, 2658084975, -26411283175, [⟨18, 17, 388672, 50⟩]⟩
theorem c15_18628602_ok : c15_18628602.valid := by decide +kernel
def c16_19660794 : Interval := ⟨0, 19660794, 20692985, 0, 0, 2554181175, -25477530975, [⟨18, 17, 374340, 50⟩]⟩
theorem c16_19660794_ok : c16_19660794.valid := by decide +kernel
def c17_20692986 : Interval := ⟨0, 20692986, 20727055, 0, 0, 2554181175, -25377741075, [⟨18, 17, 373479, 50⟩]⟩
theorem c17_20692986_ok : c17_20692986.valid := by decide +kernel
def c20_5242872 : Interval := ⟨1, 5242872, 6275063, 0, 0, 18487927950, -54017932200, [⟨25, 17, 624376, 50⟩]⟩
theorem c20_5242872_ok : c20_5242872.valid := by decide +kernel
def c21_6275064 : Interval := ⟨1, 6275064, 7307255, 0, 0, 18267659100, -58052268000, [⟨28, 17, 537773, 50⟩]⟩
theorem c21_6275064_ok : c21_6275064.valid := by decide +kernel
def c22_7307256 : Interval := ⟨1, 7307256, 8339447, 0, 0, 17638528500, -65382085500, [⟨32, 17, 460200, 50⟩]⟩
theorem c22_7307256_ok : c22_7307256.valid := by decide +kernel
def c23_8339448 : Interval := ⟨1, 8339448, 9371639, 0, 0, 18366590000, -79879549200, [⟨39, 17, 378704, 50⟩]⟩
theorem c23_8339448_ok : c23_8339448.valid := by decide +kernel
def c24_9371640 : Interval := ⟨1, 9371640, 10403831, 0, 0, 5852458700, -53702994600, [⟨24, 7, 652700, 50⟩]⟩
theorem c24_9371640_ok : c24_9371640.valid := by decide +kernel
def c25_10403832 : Interval := ⟨1, 10403832, 11436023, 0, 0, 592517700, -27261938800, [⟨12, 3, 1314200, 50⟩]⟩
theorem c25_10403832_ok : c25_10403832.valid := by decide +kernel
def c26_11436024 : Interval := ⟨1, 11436024, 12468215, 0, 0, 222537450, -22131856650, [⟨10, 3, 1480737, 50⟩]⟩
theorem c26_11436024_ok : c26_11436024.valid := by decide +kernel
def c27_12468216 : Interval := ⟨1, 12468216, 13500407, 0, 0, 5554558800, -71087426050, [⟨30, 14, 416825, 50⟩]⟩
theorem c27_12468216_ok : c27_12468216.valid := by decide +kernel
def c28_13500408 : Interval := ⟨1, 13500408, 14532599, 0, 0, 9365785000, -100635298000, [⟨44, 23, 261373, 50⟩]⟩
theorem c28_13500408_ok : c28_13500408.valid := by decide +kernel
def c29_14532600 : Interval := ⟨1, 14532600, 15564791, 0, 0, 4808935625, -50175238675, [⟨24, 17, 404141, 50⟩]⟩
theorem c29_14532600_ok : c29_14532600.valid := by decide +kernel
def c30_15564792 : Interval := ⟨1, 15564792, 16596983, 0, 0, 3488421750, -40461145650, [⟨20, 17, 421980, 50⟩]⟩
theorem c30_15564792_ok : c30_15564792.valid := by decide +kernel
def c31_16596984 : Interval := ⟨1, 16596984, 17629175, 0, 0, 3117118375, -36656087575, [⟨19, 17, 413393, 50⟩]⟩
theorem c31_16596984_ok : c31_16596984.valid := by decide +kernel
def c32_17629176 : Interval := ⟨1, 17629176, 18661367, 0, 0, 4189427200, -44827698750, [⟨24, 20, 326597, 50⟩]⟩
theorem c32_17629176_ok : c32_17629176.valid := by decide +kernel
def c33_18661368 : Interval := ⟨1, 18661368, 19693559, 0, 0, 2658084975, -31727453125, [⟨18, 17, 388672, 50⟩]⟩
theorem c33_18661368_ok : c33_18661368.valid := by decide +kernel
def c34_19693560 : Interval := ⟨1, 19693560, 20725751, 0, 0, 2301569850, -32240568900, [⟨18, 17, 373479, 50⟩]⟩
theorem c34_19693560_ok : c34_19693560.valid := by decide +kernel
def c35_20725752 : Interval := ⟨1, 20725752, 20727055, 0, 0, 2301569850, -32240568900, [⟨18, 17, 373479, 50⟩]⟩
theorem c35_20725752_ok : c35_20725752.valid := by decide +kernel
def c38_7340022 : Interval := ⟨2, 7340022, 8372213, 0, 0, 17638528500, -83020614000, [⟨32, 17, 460200, 50⟩]⟩
theorem c38_7340022_ok : c38_7340022.valid := by decide +kernel
def c39_8372214 : Interval := ⟨2, 8372214, 9404405, 0, 0, 18323852800, -98246139200, [⟨39, 17, 378704, 50⟩]⟩
theorem c39_8372214_ok : c39_8372214.valid := by decide +kernel
def c40_9404406 : Interval := ⟨2, 9404406, 10436597, 0, 0, 4397801800, -48882034600, [⟨20, 6, 776926, 50⟩]⟩
theorem c40_9404406_ok : c40_9404406.valid := by decide +kernel
def c41_10436598 : Interval := ⟨2, 10436598, 11468789, 0, 0, 592517700, -27854456500, [⟨12, 3, 1314200, 50⟩]⟩
theorem c41_10436598_ok : c41_10436598.valid := by decide +kernel
def c42_11468790 : Interval := ⟨2, 11468790, 12500981, 0, 0, 544401000, -30178688100, [⟨13, 3, 1207491, 50⟩]⟩
theorem c42_11468790_ok : c42_11468790.valid := by decide +kernel
def c43_12500982 : Interval := ⟨2, 12500982, 13017077, 0, 0, 563302000, -32600386000, [⟨14, 3, 1124485, 50⟩]⟩
theorem c43_12500982_ok : c43_12500982.valid := by decide +kernel
def c44_13017078 : Interval := ⟨2, 13017078, 13533173, 0, 0, 555661000, -32158138000, [⟨14, 3, 1109234, 50⟩]⟩
theorem c44_13017078_ok : c44_13017078.valid := by decide +kernel
def c45_13533174 : Interval := ⟨2, 13533174, 14049269, 0, 0, 153610900, -19124557050, [⟨9, 3, 1536361, 50⟩]⟩
theorem c45_13533174_ok : c45_13533174.valid := by decide +kernel
def c45_14049270 : Interval := ⟨2, 14049270, 14565365, 0, 0, 152181500, -18946596750, [⟨9, 3, 1522067, 50⟩]⟩
theorem c45_14049270_ok : c45_14049270.valid := by decide +kernel
def c46_14565366 : Interval := ⟨2, 14565366, 15597557, 0, 0, 148358300, -18431108850, [⟨9, 3, 1480737, 50⟩]⟩
theorem c46_14565366_ok : c46_14565366.valid := by decide +kernel
def c47_15597558 : Interval := ⟨2, 15597558, 16629749, 0, 0, 276664800, -15666000700, [⟨8, 4, 1380670, 50⟩]⟩
theorem c47_15597558_ok : c47_15597558.valid := by decide +kernel
def c48_16629750 : Interval := ⟨2, 16629750, 17661941, 0, 0, 2602790200, -40857535950, [⟨18, 12, 514419, 50⟩]⟩
theorem c48_16629750_ok : c48_16629750.valid := by decide +kernel
def c49_17661942 : Interval := ⟨2, 17661942, 18694133, 0, 0, 2703362025, -42381349875, [⟨19, 17, 395292, 50⟩]⟩
theorem c49_17661942_ok : c49_17661942.valid := by decide +kernel
def c50_18694134 : Interval := ⟨2, 18694134, 19726325, 0, 0, 2602051725, -40791720375, [⟨19, 17, 380478, 50⟩]⟩
theorem c50_18694134_ok : c50_18694134.valid := by decide +kernel
def c51_19726326 : Interval := ⟨2, 19726326, 20727055, 0, 0, 4821899400, -60778517750, [⟨29, 27, 232345, 50⟩]⟩
theorem c51_19726326_ok : c51_19726326.valid := by decide +kernel
def c54_9437172 : Interval := ⟨3, 9437172, 10469363, 0, 0, 4397801800, -53279836400, [⟨20, 6, 776926, 50⟩]⟩
theorem c54_9437172_ok : c54_9437172.valid := by decide +kernel
def c55_10469364 : Interval := ⟨3, 10469364, 11501555, 0, 0, 592517700, -28446974200, [⟨12, 3, 1314200, 50⟩]⟩
theorem c55_10469364_ok : c55_10469364.valid := by decide +kernel
def c56_11501556 : Interval := ⟨3, 11501556, 12533747, 0, 0, 540411300, -30729925050, [⟨13, 3, 1207491, 50⟩]⟩
theorem c56_11501556_ok : c56_11501556.valid := by decide +kernel
def c57_12533748 : Interval := ⟨3, 12533748, 13049843, 0, 0, 559455500, -33170195500, [⟨14, 3, 1124485, 50⟩]⟩
theorem c57_12533748_ok : c57_12533748.valid := by decide +kernel
def c58_13049844 : Interval := ⟨3, 13049844, 13565939, 0, 0, 555661000, -32713799000, [⟨14, 3, 1109234, 50⟩]⟩
theorem c58_13049844_ok : c58_13049844.valid := by decide +kernel
def c59_13565940 : Interval := ⟨3, 13565940, 13983731, 0, 0, 466684800, -29744855050, [⟨13, 3, 1164511, 50⟩]⟩
theorem c59_13565940_ok : c59_13565940.valid := by decide +kernel
def c60_13983732 : Interval := ⟨3, 13983732, 14401523, 0, 0, 463385200, -29534567400, [⟨13, 3, 1156280, 50⟩]⟩
theorem c60_13983732_ok : c60_13983732.valid := by decide +kernel
def c61_14401524 : Interval := ⟨3, 14401524, 14659571, 0, 0, 301556800, -18621132400, [⟨9, 3, 1508036, 50⟩]⟩
theorem c61_14401524_ok : c61_14401524.valid := by decide +kernel
def c61_14659572 : Interval := ⟨3, 14659572, 14917619, 0, 0, 301556800, -18621132400, [⟨9, 3, 1508036, 50⟩]⟩
theorem c61_14659572_ok : c61_14659572.valid := by decide +kernel
def c62_14917620 : Interval := ⟨3, 14917620, 15089651, 0, 0, 298802000, -18451023500, [⟨9, 3, 1494262, 50⟩]⟩
theorem c62_14917620_ok : c62_14917620.valid := by decide +kernel
def c62_15089652 : Interval := ⟨3, 15089652, 15261683, 0, 0, 298802000, -18451023500, [⟨9, 3, 1494262, 50⟩]⟩
theorem c62_15089652_ok : c62_15089652.valid := by decide +kernel
def c62_15261684 : Interval := ⟨3, 15261684, 15433715, 435639150, 48404350, 0, -11133000500, [⟨6, 3, 1936426, 50⟩]⟩
theorem c62_15261684_ok : c62_15261684.valid := by decide +kernel
def c63_15433716 : Interval := ⟨3, 15433716, 15777779, 430542675, 47838075, 0, -11002757250, [⟨6, 3, 1913775, 50⟩]⟩
theorem c63_15433716_ok : c63_15433716.valid := by decide +kernel
def c63_15777780 : Interval := ⟨3, 15777780, 16121843, 425564100, 47284900, 0, -10875527000, [⟨6, 3, 1891648, 50⟩]⟩
theorem c63_15777780_ok : c63_15777780.valid := by decide +kernel
def c63_16121844 : Interval := ⟨3, 16121844, 16465907, 0, 0, 108100500, -18341051500, [⟨9, 3, 1441592, 50⟩]⟩
theorem c63_16121844_ok : c63_16121844.valid := by decide +kernel
def c64_16465908 : Interval := ⟨3, 16465908, 17498099, 0, 0, 0, -10879766300, [⟨6, 4, 1565686, 50⟩]⟩
theorem c64_16465908_ok : c64_16465908.valid := by decide +kernel
def c65_17498100 : Interval := ⟨3, 17498100, 18530291, 0, 0, 0, -10478515000, [⟨6, 4, 1507952, 50⟩]⟩
theorem c65_17498100_ok : c65_17498100.valid := by decide +kernel
def c66_18530292 : Interval := ⟨3, 18530292, 19562483, 0, 0, 90057750, -12910279750, [⟨7, 5, 1198475, 50⟩]⟩
theorem c66_18530292_ok : c66_18530292.valid := by decide +kernel
def c67_19562484 : Interval := ⟨3, 19562484, 20594675, 0, 0, 98423900, -15761983050, [⟨8, 6, 982373, 50⟩]⟩
theorem c67_19562484_ok : c67_19562484.valid := by decide +kernel
def c68_20594676 : Interval := ⟨3, 20594676, 20727055, 0, 0, 2254891350, -45584760100, [⟨19, 17, 366731, 50⟩]⟩
theorem c68_20594676_ok : c68_20594676.valid := by decide +kernel
def c71_11534322 : Interval := ⟨4, 11534322, 12566513, 0, 0, 540411300, -31038352800, [⟨13, 3, 1198644, 50⟩]⟩
theorem c71_11534322_ok : c71_11534322.valid := by decide +kernel
def c72_12566514 : Interval := ⟨4, 12566514, 13082609, 0, 0, 583523050, -36419761600, [⟨15, 3, 1058966, 50⟩]⟩
theorem c72_12566514_ok : c72_12566514.valid := by decide +kernel
def c73_13082610 : Interval := ⟨4, 13082610, 13598705, 0, 0, 576062850, -36187947000, [⟨15, 3, 1052155, 50⟩]⟩
theorem c73_13082610_ok : c73_13082610.valid := by decide +kernel
def c74_13598706 : Interval := ⟨4, 13598706, 14016497, 0, 0, 496725750, -33099359750, [⟨14, 3, 1101763, 50⟩]⟩
theorem c74_13598706_ok : c74_13598706.valid := by decide +kernel
def c75_14016498 : Interval := ⟨4, 14016498, 14434289, 0, 0, 493402050, -32877867950, [⟨14, 3, 1094392, 50⟩]⟩
theorem c75_14016498_ok : c75_14016498.valid := by decide +kernel
def c76_14434290 : Interval := ⟨4, 14434290, 14692337, 0, 0, 301556800, -18922689200, [⟨9, 3, 1508036, 50⟩]⟩
theorem c76_14434290_ok : c76_14434290.valid := by decide +kernel
def c76_14692338 : Interval := ⟨4, 14692338, 14950385, 0, 0, 298802000, -18749825500, [⟨9, 3, 1494262, 50⟩]⟩
theorem c76_14692338_ok : c76_14692338.valid := by decide +kernel
def c77_14950386 : Interval := ⟨4, 14950386, 15122417, 0, 0, 298802000, -18749825500, [⟨9, 3, 1494262, 50⟩]⟩
theorem c77_14950386_ok : c77_14950386.valid := by decide +kernel
def c77_15122418 : Interval := ⟨4, 15122418, 15294449, 0, 0, 296097000, -18580086750, [⟨9, 3, 1480737, 50⟩]⟩
theorem c77_15122418_ok : c77_15122418.valid := by decide +kernel
def c77_15294450 : Interval := ⟨4, 15294450, 15466481, 430542675, 47838075, 0, -11002757250, [⟨6, 3, 1913775, 50⟩]⟩
theorem c77_15294450_ok : c77_15294450.valid := by decide +kernel
def c78_15466482 : Interval := ⟨4, 15466482, 15810545, 425564100, 47284900, 0, -10875527000, [⟨6, 3, 1891648, 50⟩]⟩
theorem c78_15466482_ok : c78_15466482.valid := by decide +kernel
def c78_15810546 : Interval := ⟨4, 15810546, 16154609, 420699150, 46744350, 0, -10751200500, [⟨6, 3, 1870026, 50⟩]⟩
theorem c78_15810546_ok : c78_15810546.valid := by decide +kernel
def c78_16154610 : Interval := ⟨4, 16154610, 16498673, 0, 0, 0, -10629685750, [⟨6, 3, 1848893, 50⟩]⟩
theorem c78_16154610_ok : c78_16154610.valid := by decide +kernel
def c79_16498674 : Interval := ⟨4, 16498674, 17530865, 0, 0, 0, -10879766300, [⟨6, 4, 1565686, 50⟩]⟩
theorem c79_16498674_ok : c79_16498674.valid := by decide +kernel
def c80_17530866 : Interval := ⟨4, 17530866, 18563057, 0, 0, 0, -10478515000, [⟨6, 4, 1507952, 50⟩]⟩
theorem c80_17530866_ok : c80_17530866.valid := by decide +kernel
def c81_18563058 : Interval := ⟨4, 18563058, 19595249, 0, 0, 0, -13360186450, [⟨7, 5, 1198475, 50⟩]⟩
theorem c81_18563058_ok : c81_18563058.valid := by decide +kernel
def c82_19595250 : Interval := ⟨4, 19595250, 20627441, 0, 0, 0, -12887827850, [⟨7, 5, 1156111, 50⟩]⟩
theorem c82_19595250_ok : c82_19595250.valid := by decide +kernel
def c83_20627442 : Interval := ⟨4, 20627442, 20727055, 1271866700, 97835900, 0, -16352658950, [⟨8, 6, 976505, 50⟩]⟩
theorem c83_20627442_ok : c83_20627442.valid := by decide +kernel
def c86_13631472 : Interval := ⟨5, 13631472, 14041071, 0, 0, 307864200, -19585389750, [⟨9, 3, 1536361, 50⟩]⟩
theorem c86_13631472_ok : c86_13631472.valid := by decide +kernel
def c87_14041072 : Interval := ⟨5, 14041072, 14450671, 0, 0, 304999600, -19403141250, [⟨9, 3, 1522067, 50⟩]⟩
theorem c87_14041072_ok : c87_14041072.valid := by decide +kernel
def c88_14450672 : Interval := ⟨5, 14450672, 14708719, 0, 0, 301556800, -19224246000, [⟨9, 3, 1508036, 50⟩]⟩
theorem c88_14450672_ok : c88_14450672.valid := by decide +kernel
def c88_14708720 : Interval := ⟨5, 14708720, 14966767, 0, 0, 298802000, -19048627500, [⟨9, 3, 1494262, 50⟩]⟩
theorem c88_14708720_ok : c88_14708720.valid := by decide +kernel
def c89_14966768 : Interval := ⟨5, 14966768, 15138799, 0, 0, 298802000, -19048627500, [⟨9, 3, 1494262, 50⟩]⟩
theorem c89_14966768_ok : c89_14966768.valid := by decide +kernel
def c89_15138800 : Interval := ⟨5, 15138800, 15310831, 0, 0, 296097000, -18876183750, [⟨9, 3, 1480737, 50⟩]⟩
theorem c89_15138800_ok : c89_15138800.valid := by decide +kernel
def c89_15310832 : Interval := ⟨5, 15310832, 15482863, 430542675, 47838075, 0, -11002757250, [⟨6, 3, 1913775, 50⟩]⟩
theorem c89_15310832_ok : c89_15310832.valid := by decide +kernel
def c90_15482864 : Interval := ⟨5, 15482864, 15826927, 425564100, 47284900, 0, -10875527000, [⟨6, 3, 1891648, 50⟩]⟩
theorem c90_15482864_ok : c90_15482864.valid := by decide +kernel
def c90_15826928 : Interval := ⟨5, 15826928, 16170991, 420699150, 46744350, 0, -10751200500, [⟨6, 3, 1870026, 50⟩]⟩
theorem c90_15826928_ok : c90_15826928.valid := by decide +kernel
def c90_16170992 : Interval := ⟨5, 16170992, 16515055, 0, 0, 0, -10629685750, [⟨6, 3, 1848893, 50⟩]⟩
theorem c90_16170992_ok : c90_16170992.valid := by decide +kernel
def c91_16515056 : Interval := ⟨5, 16515056, 17547247, 0, 0, 0, -10879766300, [⟨6, 4, 1565686, 50⟩]⟩
theorem c91_16515056_ok : c91_16515056.valid := by decide +kernel
def c92_17547248 : Interval := ⟨5, 17547248, 18579439, 0, 0, 0, -10478515000, [⟨6, 4, 1507952, 50⟩]⟩
theorem c92_17547248_ok : c92_17547248.valid := by decide +kernel
def c93_18579440 : Interval := ⟨5, 18579440, 19611631, 0, 0, 0, -13360186450, [⟨7, 5, 1198475, 50⟩]⟩
theorem c93_18579440_ok : c93_18579440.valid := by decide +kernel
def c94_19611632 : Interval := ⟨5, 19611632, 20643823, 0, 0, 0, -12887827850, [⟨7, 5, 1156111, 50⟩]⟩
theorem c94_19611632_ok : c94_19611632.valid := by decide +kernel
def c95_20643824 : Interval := ⟨5, 20643824, 20727055, 1271866700, 97835900, 0, -16352658950, [⟨8, 6, 976505, 50⟩]⟩
theorem c95_20643824_ok : c95_20643824.valid := by decide +kernel
def c98_15728622 : Interval := ⟨6, 15728622, 16244717, 420699150, 46744350, 0, -10751200500, [⟨6, 3, 1870026, 50⟩]⟩
theorem c98_15728622_ok : c98_15728622.valid := by decide +kernel
def c98_16244718 : Interval := ⟨6, 16244718, 16760813, 0, 0, 0, -10629685750, [⟨6, 3, 1848893, 50⟩]⟩
theorem c98_16244718_ok : c98_16244718.valid := by decide +kernel
def c99_16760814 : Interval := ⟨6, 16760814, 17793005, 0, 0, 0, -10776600500, [⟨6, 4, 1550842, 50⟩]⟩
theorem c99_16760814_ok : c99_16760814.valid := by decide +kernel
def c100_17793006 : Interval := ⟨6, 17793006, 18825197, 0, 0, 0, -10382785700, [⟨6, 4, 1494178, 50⟩]⟩
theorem c100_17793006_ok : c100_17793006.valid := by decide +kernel
def c101_18825198 : Interval := ⟨6, 18825198, 19857389, 0, 0, 0, -13262969600, [⟨7, 5, 1189756, 50⟩]⟩
theorem c101_18825198_ok : c101_18825198.valid := by decide +kernel
def c102_19857390 : Interval := ⟨6, 19857390, 20727055, 0, 0, 0, -12797334450, [⟨7, 5, 1147995, 50⟩]⟩
theorem c102_19857390_ok : c102_19857390.valid := by decide +kernel
def c105_17825772 : Interval := ⟨7, 17825772, 18857963, 0, 0, 0, -10382785700, [⟨6, 4, 1494178, 50⟩]⟩
theorem c105_17825772_ok : c105_17825772.valid := by decide +kernel
def c106_18857964 : Interval := ⟨7, 18857964, 19890155, 0, 0, 0, -13167146500, [⟨7, 5, 1181162, 50⟩]⟩
theorem c106_18857964_ok : c106_18857964.valid := by decide +kernel
def c107_19890156 : Interval := ⟨7, 19890156, 20727055, 0, 0, 0, -12797334450, [⟨7, 5, 1147995, 50⟩]⟩
theorem c107_19890156_ok : c107_19890156.valid := by decide +kernel
def c110_19922922 : Interval := ⟨8, 19922922, 20727055, 0, 0, 0, -12797334450, [⟨7, 5, 1147995, 50⟩]⟩
theorem c110_19922922_ok : c110_19922922.valid := by decide +kernel

theorem interval_cover (b W : ℕ) (hb : b ≤ 8)
    (hlo : (3+2*b)*wY-3 ≤ W) (hhi : W ≤ 20727055) :
    ∃ c : Interval, c.valid ∧ c.b = b ∧ c.lower ≤ W ∧ W ≤ c.upper := by
  norm_num [wY] at hlo
  interval_cases b
  · by_cases cut12435449 : W ≤ 12435449
    · by_cases cut7274489 : W ≤ 7274489
      · by_cases cut5210105 : W ≤ 5210105
        · by_cases cut4177913 : W ≤ 4177913
          · exact ⟨c0_3145722, c0_3145722_ok, rfl, by change 3145722 ≤ W; omega, by change W ≤ 4177913; omega⟩
          · exact ⟨c1_4177914, c1_4177914_ok, rfl, by change 4177914 ≤ W; omega, by change W ≤ 5210105; omega⟩
        · by_cases cut6242297 : W ≤ 6242297
          · exact ⟨c2_5210106, c2_5210106_ok, rfl, by change 5210106 ≤ W; omega, by change W ≤ 6242297; omega⟩
          · exact ⟨c3_6242298, c3_6242298_ok, rfl, by change 6242298 ≤ W; omega, by change W ≤ 7274489; omega⟩
      · by_cases cut9338873 : W ≤ 9338873
        · by_cases cut8306681 : W ≤ 8306681
          · exact ⟨c4_7274490, c4_7274490_ok, rfl, by change 7274490 ≤ W; omega, by change W ≤ 8306681; omega⟩
          · exact ⟨c5_8306682, c5_8306682_ok, rfl, by change 8306682 ≤ W; omega, by change W ≤ 9338873; omega⟩
        · by_cases cut10371065 : W ≤ 10371065
          · exact ⟨c6_9338874, c6_9338874_ok, rfl, by change 9338874 ≤ W; omega, by change W ≤ 10371065; omega⟩
          · by_cases cut11403257 : W ≤ 11403257
            · exact ⟨c7_10371066, c7_10371066_ok, rfl, by change 10371066 ≤ W; omega, by change W ≤ 11403257; omega⟩
            · exact ⟨c8_11403258, c8_11403258_ok, rfl, by change 11403258 ≤ W; omega, by change W ≤ 12435449; omega⟩
    · by_cases cut16564217 : W ≤ 16564217
      · by_cases cut14499833 : W ≤ 14499833
        · by_cases cut13467641 : W ≤ 13467641
          · exact ⟨c9_12435450, c9_12435450_ok, rfl, by change 12435450 ≤ W; omega, by change W ≤ 13467641; omega⟩
          · exact ⟨c10_13467642, c10_13467642_ok, rfl, by change 13467642 ≤ W; omega, by change W ≤ 14499833; omega⟩
        · by_cases cut15532025 : W ≤ 15532025
          · exact ⟨c11_14499834, c11_14499834_ok, rfl, by change 14499834 ≤ W; omega, by change W ≤ 15532025; omega⟩
          · exact ⟨c12_15532026, c12_15532026_ok, rfl, by change 15532026 ≤ W; omega, by change W ≤ 16564217; omega⟩
      · by_cases cut18628601 : W ≤ 18628601
        · by_cases cut17596409 : W ≤ 17596409
          · exact ⟨c13_16564218, c13_16564218_ok, rfl, by change 16564218 ≤ W; omega, by change W ≤ 17596409; omega⟩
          · exact ⟨c14_17596410, c14_17596410_ok, rfl, by change 17596410 ≤ W; omega, by change W ≤ 18628601; omega⟩
        · by_cases cut19660793 : W ≤ 19660793
          · exact ⟨c15_18628602, c15_18628602_ok, rfl, by change 18628602 ≤ W; omega, by change W ≤ 19660793; omega⟩
          · by_cases cut20692985 : W ≤ 20692985
            · exact ⟨c16_19660794, c16_19660794_ok, rfl, by change 19660794 ≤ W; omega, by change W ≤ 20692985; omega⟩
            · exact ⟨c17_20692986, c17_20692986_ok, rfl, by change 20692986 ≤ W; omega, by change W ≤ 20727055; omega⟩
  · by_cases cut13500407 : W ≤ 13500407
    · by_cases cut9371639 : W ≤ 9371639
      · by_cases cut7307255 : W ≤ 7307255
        · by_cases cut6275063 : W ≤ 6275063
          · exact ⟨c20_5242872, c20_5242872_ok, rfl, by change 5242872 ≤ W; omega, by change W ≤ 6275063; omega⟩
          · exact ⟨c21_6275064, c21_6275064_ok, rfl, by change 6275064 ≤ W; omega, by change W ≤ 7307255; omega⟩
        · by_cases cut8339447 : W ≤ 8339447
          · exact ⟨c22_7307256, c22_7307256_ok, rfl, by change 7307256 ≤ W; omega, by change W ≤ 8339447; omega⟩
          · exact ⟨c23_8339448, c23_8339448_ok, rfl, by change 8339448 ≤ W; omega, by change W ≤ 9371639; omega⟩
      · by_cases cut11436023 : W ≤ 11436023
        · by_cases cut10403831 : W ≤ 10403831
          · exact ⟨c24_9371640, c24_9371640_ok, rfl, by change 9371640 ≤ W; omega, by change W ≤ 10403831; omega⟩
          · exact ⟨c25_10403832, c25_10403832_ok, rfl, by change 10403832 ≤ W; omega, by change W ≤ 11436023; omega⟩
        · by_cases cut12468215 : W ≤ 12468215
          · exact ⟨c26_11436024, c26_11436024_ok, rfl, by change 11436024 ≤ W; omega, by change W ≤ 12468215; omega⟩
          · exact ⟨c27_12468216, c27_12468216_ok, rfl, by change 12468216 ≤ W; omega, by change W ≤ 13500407; omega⟩
    · by_cases cut17629175 : W ≤ 17629175
      · by_cases cut15564791 : W ≤ 15564791
        · by_cases cut14532599 : W ≤ 14532599
          · exact ⟨c28_13500408, c28_13500408_ok, rfl, by change 13500408 ≤ W; omega, by change W ≤ 14532599; omega⟩
          · exact ⟨c29_14532600, c29_14532600_ok, rfl, by change 14532600 ≤ W; omega, by change W ≤ 15564791; omega⟩
        · by_cases cut16596983 : W ≤ 16596983
          · exact ⟨c30_15564792, c30_15564792_ok, rfl, by change 15564792 ≤ W; omega, by change W ≤ 16596983; omega⟩
          · exact ⟨c31_16596984, c31_16596984_ok, rfl, by change 16596984 ≤ W; omega, by change W ≤ 17629175; omega⟩
      · by_cases cut19693559 : W ≤ 19693559
        · by_cases cut18661367 : W ≤ 18661367
          · exact ⟨c32_17629176, c32_17629176_ok, rfl, by change 17629176 ≤ W; omega, by change W ≤ 18661367; omega⟩
          · exact ⟨c33_18661368, c33_18661368_ok, rfl, by change 18661368 ≤ W; omega, by change W ≤ 19693559; omega⟩
        · by_cases cut20725751 : W ≤ 20725751
          · exact ⟨c34_19693560, c34_19693560_ok, rfl, by change 19693560 ≤ W; omega, by change W ≤ 20725751; omega⟩
          · exact ⟨c35_20725752, c35_20725752_ok, rfl, by change 20725752 ≤ W; omega, by change W ≤ 20727055; omega⟩
  · by_cases cut13533173 : W ≤ 13533173
    · by_cases cut10436597 : W ≤ 10436597
      · by_cases cut8372213 : W ≤ 8372213
        · exact ⟨c38_7340022, c38_7340022_ok, rfl, by change 7340022 ≤ W; omega, by change W ≤ 8372213; omega⟩
        · by_cases cut9404405 : W ≤ 9404405
          · exact ⟨c39_8372214, c39_8372214_ok, rfl, by change 8372214 ≤ W; omega, by change W ≤ 9404405; omega⟩
          · exact ⟨c40_9404406, c40_9404406_ok, rfl, by change 9404406 ≤ W; omega, by change W ≤ 10436597; omega⟩
      · by_cases cut12500981 : W ≤ 12500981
        · by_cases cut11468789 : W ≤ 11468789
          · exact ⟨c41_10436598, c41_10436598_ok, rfl, by change 10436598 ≤ W; omega, by change W ≤ 11468789; omega⟩
          · exact ⟨c42_11468790, c42_11468790_ok, rfl, by change 11468790 ≤ W; omega, by change W ≤ 12500981; omega⟩
        · by_cases cut13017077 : W ≤ 13017077
          · exact ⟨c43_12500982, c43_12500982_ok, rfl, by change 12500982 ≤ W; omega, by change W ≤ 13017077; omega⟩
          · exact ⟨c44_13017078, c44_13017078_ok, rfl, by change 13017078 ≤ W; omega, by change W ≤ 13533173; omega⟩
    · by_cases cut16629749 : W ≤ 16629749
      · by_cases cut14565365 : W ≤ 14565365
        · by_cases cut14049269 : W ≤ 14049269
          · exact ⟨c45_13533174, c45_13533174_ok, rfl, by change 13533174 ≤ W; omega, by change W ≤ 14049269; omega⟩
          · exact ⟨c45_14049270, c45_14049270_ok, rfl, by change 14049270 ≤ W; omega, by change W ≤ 14565365; omega⟩
        · by_cases cut15597557 : W ≤ 15597557
          · exact ⟨c46_14565366, c46_14565366_ok, rfl, by change 14565366 ≤ W; omega, by change W ≤ 15597557; omega⟩
          · exact ⟨c47_15597558, c47_15597558_ok, rfl, by change 15597558 ≤ W; omega, by change W ≤ 16629749; omega⟩
      · by_cases cut18694133 : W ≤ 18694133
        · by_cases cut17661941 : W ≤ 17661941
          · exact ⟨c48_16629750, c48_16629750_ok, rfl, by change 16629750 ≤ W; omega, by change W ≤ 17661941; omega⟩
          · exact ⟨c49_17661942, c49_17661942_ok, rfl, by change 17661942 ≤ W; omega, by change W ≤ 18694133; omega⟩
        · by_cases cut19726325 : W ≤ 19726325
          · exact ⟨c50_18694134, c50_18694134_ok, rfl, by change 18694134 ≤ W; omega, by change W ≤ 19726325; omega⟩
          · exact ⟨c51_19726326, c51_19726326_ok, rfl, by change 19726326 ≤ W; omega, by change W ≤ 20727055; omega⟩
  · by_cases cut15089651 : W ≤ 15089651
    · by_cases cut13565939 : W ≤ 13565939
      · by_cases cut11501555 : W ≤ 11501555
        · by_cases cut10469363 : W ≤ 10469363
          · exact ⟨c54_9437172, c54_9437172_ok, rfl, by change 9437172 ≤ W; omega, by change W ≤ 10469363; omega⟩
          · exact ⟨c55_10469364, c55_10469364_ok, rfl, by change 10469364 ≤ W; omega, by change W ≤ 11501555; omega⟩
        · by_cases cut12533747 : W ≤ 12533747
          · exact ⟨c56_11501556, c56_11501556_ok, rfl, by change 11501556 ≤ W; omega, by change W ≤ 12533747; omega⟩
          · by_cases cut13049843 : W ≤ 13049843
            · exact ⟨c57_12533748, c57_12533748_ok, rfl, by change 12533748 ≤ W; omega, by change W ≤ 13049843; omega⟩
            · exact ⟨c58_13049844, c58_13049844_ok, rfl, by change 13049844 ≤ W; omega, by change W ≤ 13565939; omega⟩
      · by_cases cut14401523 : W ≤ 14401523
        · by_cases cut13983731 : W ≤ 13983731
          · exact ⟨c59_13565940, c59_13565940_ok, rfl, by change 13565940 ≤ W; omega, by change W ≤ 13983731; omega⟩
          · exact ⟨c60_13983732, c60_13983732_ok, rfl, by change 13983732 ≤ W; omega, by change W ≤ 14401523; omega⟩
        · by_cases cut14659571 : W ≤ 14659571
          · exact ⟨c61_14401524, c61_14401524_ok, rfl, by change 14401524 ≤ W; omega, by change W ≤ 14659571; omega⟩
          · by_cases cut14917619 : W ≤ 14917619
            · exact ⟨c61_14659572, c61_14659572_ok, rfl, by change 14659572 ≤ W; omega, by change W ≤ 14917619; omega⟩
            · exact ⟨c62_14917620, c62_14917620_ok, rfl, by change 14917620 ≤ W; omega, by change W ≤ 15089651; omega⟩
    · by_cases cut16465907 : W ≤ 16465907
      · by_cases cut15433715 : W ≤ 15433715
        · by_cases cut15261683 : W ≤ 15261683
          · exact ⟨c62_15089652, c62_15089652_ok, rfl, by change 15089652 ≤ W; omega, by change W ≤ 15261683; omega⟩
          · exact ⟨c62_15261684, c62_15261684_ok, rfl, by change 15261684 ≤ W; omega, by change W ≤ 15433715; omega⟩
        · by_cases cut15777779 : W ≤ 15777779
          · exact ⟨c63_15433716, c63_15433716_ok, rfl, by change 15433716 ≤ W; omega, by change W ≤ 15777779; omega⟩
          · by_cases cut16121843 : W ≤ 16121843
            · exact ⟨c63_15777780, c63_15777780_ok, rfl, by change 15777780 ≤ W; omega, by change W ≤ 16121843; omega⟩
            · exact ⟨c63_16121844, c63_16121844_ok, rfl, by change 16121844 ≤ W; omega, by change W ≤ 16465907; omega⟩
      · by_cases cut18530291 : W ≤ 18530291
        · by_cases cut17498099 : W ≤ 17498099
          · exact ⟨c64_16465908, c64_16465908_ok, rfl, by change 16465908 ≤ W; omega, by change W ≤ 17498099; omega⟩
          · exact ⟨c65_17498100, c65_17498100_ok, rfl, by change 17498100 ≤ W; omega, by change W ≤ 18530291; omega⟩
        · by_cases cut19562483 : W ≤ 19562483
          · exact ⟨c66_18530292, c66_18530292_ok, rfl, by change 18530292 ≤ W; omega, by change W ≤ 19562483; omega⟩
          · by_cases cut20594675 : W ≤ 20594675
            · exact ⟨c67_19562484, c67_19562484_ok, rfl, by change 19562484 ≤ W; omega, by change W ≤ 20594675; omega⟩
            · exact ⟨c68_20594676, c68_20594676_ok, rfl, by change 20594676 ≤ W; omega, by change W ≤ 20727055; omega⟩
  · by_cases cut15294449 : W ≤ 15294449
    · by_cases cut14016497 : W ≤ 14016497
      · by_cases cut13082609 : W ≤ 13082609
        · by_cases cut12566513 : W ≤ 12566513
          · exact ⟨c71_11534322, c71_11534322_ok, rfl, by change 11534322 ≤ W; omega, by change W ≤ 12566513; omega⟩
          · exact ⟨c72_12566514, c72_12566514_ok, rfl, by change 12566514 ≤ W; omega, by change W ≤ 13082609; omega⟩
        · by_cases cut13598705 : W ≤ 13598705
          · exact ⟨c73_13082610, c73_13082610_ok, rfl, by change 13082610 ≤ W; omega, by change W ≤ 13598705; omega⟩
          · exact ⟨c74_13598706, c74_13598706_ok, rfl, by change 13598706 ≤ W; omega, by change W ≤ 14016497; omega⟩
      · by_cases cut14692337 : W ≤ 14692337
        · by_cases cut14434289 : W ≤ 14434289
          · exact ⟨c75_14016498, c75_14016498_ok, rfl, by change 14016498 ≤ W; omega, by change W ≤ 14434289; omega⟩
          · exact ⟨c76_14434290, c76_14434290_ok, rfl, by change 14434290 ≤ W; omega, by change W ≤ 14692337; omega⟩
        · by_cases cut14950385 : W ≤ 14950385
          · exact ⟨c76_14692338, c76_14692338_ok, rfl, by change 14692338 ≤ W; omega, by change W ≤ 14950385; omega⟩
          · by_cases cut15122417 : W ≤ 15122417
            · exact ⟨c77_14950386, c77_14950386_ok, rfl, by change 14950386 ≤ W; omega, by change W ≤ 15122417; omega⟩
            · exact ⟨c77_15122418, c77_15122418_ok, rfl, by change 15122418 ≤ W; omega, by change W ≤ 15294449; omega⟩
    · by_cases cut16498673 : W ≤ 16498673
      · by_cases cut15810545 : W ≤ 15810545
        · by_cases cut15466481 : W ≤ 15466481
          · exact ⟨c77_15294450, c77_15294450_ok, rfl, by change 15294450 ≤ W; omega, by change W ≤ 15466481; omega⟩
          · exact ⟨c78_15466482, c78_15466482_ok, rfl, by change 15466482 ≤ W; omega, by change W ≤ 15810545; omega⟩
        · by_cases cut16154609 : W ≤ 16154609
          · exact ⟨c78_15810546, c78_15810546_ok, rfl, by change 15810546 ≤ W; omega, by change W ≤ 16154609; omega⟩
          · exact ⟨c78_16154610, c78_16154610_ok, rfl, by change 16154610 ≤ W; omega, by change W ≤ 16498673; omega⟩
      · by_cases cut18563057 : W ≤ 18563057
        · by_cases cut17530865 : W ≤ 17530865
          · exact ⟨c79_16498674, c79_16498674_ok, rfl, by change 16498674 ≤ W; omega, by change W ≤ 17530865; omega⟩
          · exact ⟨c80_17530866, c80_17530866_ok, rfl, by change 17530866 ≤ W; omega, by change W ≤ 18563057; omega⟩
        · by_cases cut19595249 : W ≤ 19595249
          · exact ⟨c81_18563058, c81_18563058_ok, rfl, by change 18563058 ≤ W; omega, by change W ≤ 19595249; omega⟩
          · by_cases cut20627441 : W ≤ 20627441
            · exact ⟨c82_19595250, c82_19595250_ok, rfl, by change 19595250 ≤ W; omega, by change W ≤ 20627441; omega⟩
            · exact ⟨c83_20627442, c83_20627442_ok, rfl, by change 20627442 ≤ W; omega, by change W ≤ 20727055; omega⟩
  · by_cases cut15482863 : W ≤ 15482863
    · by_cases cut14708719 : W ≤ 14708719
      · by_cases cut14041071 : W ≤ 14041071
        · exact ⟨c86_13631472, c86_13631472_ok, rfl, by change 13631472 ≤ W; omega, by change W ≤ 14041071; omega⟩
        · by_cases cut14450671 : W ≤ 14450671
          · exact ⟨c87_14041072, c87_14041072_ok, rfl, by change 14041072 ≤ W; omega, by change W ≤ 14450671; omega⟩
          · exact ⟨c88_14450672, c88_14450672_ok, rfl, by change 14450672 ≤ W; omega, by change W ≤ 14708719; omega⟩
      · by_cases cut15138799 : W ≤ 15138799
        · by_cases cut14966767 : W ≤ 14966767
          · exact ⟨c88_14708720, c88_14708720_ok, rfl, by change 14708720 ≤ W; omega, by change W ≤ 14966767; omega⟩
          · exact ⟨c89_14966768, c89_14966768_ok, rfl, by change 14966768 ≤ W; omega, by change W ≤ 15138799; omega⟩
        · by_cases cut15310831 : W ≤ 15310831
          · exact ⟨c89_15138800, c89_15138800_ok, rfl, by change 15138800 ≤ W; omega, by change W ≤ 15310831; omega⟩
          · exact ⟨c89_15310832, c89_15310832_ok, rfl, by change 15310832 ≤ W; omega, by change W ≤ 15482863; omega⟩
    · by_cases cut17547247 : W ≤ 17547247
      · by_cases cut16170991 : W ≤ 16170991
        · by_cases cut15826927 : W ≤ 15826927
          · exact ⟨c90_15482864, c90_15482864_ok, rfl, by change 15482864 ≤ W; omega, by change W ≤ 15826927; omega⟩
          · exact ⟨c90_15826928, c90_15826928_ok, rfl, by change 15826928 ≤ W; omega, by change W ≤ 16170991; omega⟩
        · by_cases cut16515055 : W ≤ 16515055
          · exact ⟨c90_16170992, c90_16170992_ok, rfl, by change 16170992 ≤ W; omega, by change W ≤ 16515055; omega⟩
          · exact ⟨c91_16515056, c91_16515056_ok, rfl, by change 16515056 ≤ W; omega, by change W ≤ 17547247; omega⟩
      · by_cases cut19611631 : W ≤ 19611631
        · by_cases cut18579439 : W ≤ 18579439
          · exact ⟨c92_17547248, c92_17547248_ok, rfl, by change 17547248 ≤ W; omega, by change W ≤ 18579439; omega⟩
          · exact ⟨c93_18579440, c93_18579440_ok, rfl, by change 18579440 ≤ W; omega, by change W ≤ 19611631; omega⟩
        · by_cases cut20643823 : W ≤ 20643823
          · exact ⟨c94_19611632, c94_19611632_ok, rfl, by change 19611632 ≤ W; omega, by change W ≤ 20643823; omega⟩
          · exact ⟨c95_20643824, c95_20643824_ok, rfl, by change 20643824 ≤ W; omega, by change W ≤ 20727055; omega⟩
  · by_cases cut17793005 : W ≤ 17793005
    · by_cases cut16244717 : W ≤ 16244717
      · exact ⟨c98_15728622, c98_15728622_ok, rfl, by change 15728622 ≤ W; omega, by change W ≤ 16244717; omega⟩
      · by_cases cut16760813 : W ≤ 16760813
        · exact ⟨c98_16244718, c98_16244718_ok, rfl, by change 16244718 ≤ W; omega, by change W ≤ 16760813; omega⟩
        · exact ⟨c99_16760814, c99_16760814_ok, rfl, by change 16760814 ≤ W; omega, by change W ≤ 17793005; omega⟩
    · by_cases cut18825197 : W ≤ 18825197
      · exact ⟨c100_17793006, c100_17793006_ok, rfl, by change 17793006 ≤ W; omega, by change W ≤ 18825197; omega⟩
      · by_cases cut19857389 : W ≤ 19857389
        · exact ⟨c101_18825198, c101_18825198_ok, rfl, by change 18825198 ≤ W; omega, by change W ≤ 19857389; omega⟩
        · exact ⟨c102_19857390, c102_19857390_ok, rfl, by change 19857390 ≤ W; omega, by change W ≤ 20727055; omega⟩
  · by_cases cut18857963 : W ≤ 18857963
    · exact ⟨c105_17825772, c105_17825772_ok, rfl, by change 17825772 ≤ W; omega, by change W ≤ 18857963; omega⟩
    · by_cases cut19890155 : W ≤ 19890155
      · exact ⟨c106_18857964, c106_18857964_ok, rfl, by change 18857964 ≤ W; omega, by change W ≤ 19890155; omega⟩
      · exact ⟨c107_19890156, c107_19890156_ok, rfl, by change 19890156 ≤ W; omega, by change W ≤ 20727055; omega⟩
  · exact ⟨c110_19922922, c110_19922922_ok, rfl, by change 19922922 ≤ W; omega, by change W ≤ 20727055; omega⟩

theorem quotient_surplus {ι : Type*} [Fintype ι] (t : Ticket) {lower upper W : ℕ} {k : ι → ℕ}
    (ht : t.valid upper = true) (hlo : lower ≤ W) (hN : Fintype.card ι = N)
    (h : (↑(∑ i, t.orderCost (k i)) : ℤ) < t.base lower) :
    let V := varsKerDExact wY t.weight t.s - varsKerDExact wY (t.weight-W) (t.s-3)
    N * rankKerD t.m t.s * (t.height+1) + V * (t.weight/wY) <
      V * (t.height+1) + (∑ i : ι, rankKerD (t.m - min (k i) t.m) (t.s-3))*(t.height-253+1) := by
  classical
  dsimp only
  unfold Ticket.valid at ht
  obtain ⟨_,_,hH,hwidth,_⟩ := of_decide_eq_true ht
  let R := rankKerD t.m t.s
  let V := varsKerDExact wY t.weight t.s - varsKerDExact wY (t.weight-W) (t.s-3)
  let U := ∑ i : ι, rankKerD (t.m - min (k i) t.m) (t.s-3)
  let cost := t.height - 253 + 1
  have hcost : t.height - 252 = cost := by dsimp [cost]; omega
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
  have hbase : t.base lower ≤ (V : ℤ)*↑(t.height+1-t.weight/wY) - N*(R : ℤ)*253 := by
    unfold Ticket.base
    rw [← fmR_eq]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hV) (by positivity)) _
  rw [hsum] at h
  have he : (↑(t.height+1-t.weight/wY) : ℤ) = (t.height : ℤ)+1-(t.weight/wY : ℕ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast <;> rfl
  rw [he] at hbase
  have hd : (cost : ℤ)+253 = (t.height : ℤ)+1 := by
    change (↑(t.height - 253) : ℤ) + 1 + 253 = (t.height : ℤ) + 1
    rw [Nat.cast_sub hH]
    ring
  have hbase' : t.base lower ≤ (V : ℤ)*((cost : ℤ)+253-(t.weight/wY : ℕ)) - N*(R : ℤ)*253 := by
    rw [hd]
    exact hbase
  change N*R*(t.height+1)+V*(t.weight/wY) < V*(t.height+1)+U*cost
  have hfin : (N : ℤ)*(R : ℤ)*((t.height:ℤ)+1)+(V : ℤ)*(t.weight/wY : ℕ) <
      (V : ℤ)*((t.height:ℤ)+1)+(U : ℤ)*(cost : ℤ) := by
    let common : ℤ := (N : ℤ)*(R : ℤ)*253 + (V : ℤ)*(t.weight/wY : ℕ) + (U : ℤ)*(cost : ℤ)
    have hs : (cost : ℤ)*(N*(R : ℤ)-(U : ℤ))+common <
        (V : ℤ)*((cost : ℤ)+253-(t.weight/wY : ℕ)) - N*(R : ℤ)*253+common :=
      add_lt_add_of_lt_of_le (lt_of_lt_of_le h hbase') le_rfl
    rw [← hd]
    convert hs using 1 <;> dsimp [common] <;> ring
  exact_mod_cast hfin


end ProximityPrize.SubmissionBinaryLower.B6410CubicCase
