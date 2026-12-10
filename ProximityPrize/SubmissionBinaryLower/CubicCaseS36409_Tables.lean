import ProximityPrize.SubmissionBinaryLower.Binary6407FarkasVerifier
import ProximityPrize.SubmissionBinaryLower.KerD3Orders6409
import ProximityPrize.SubmissionBinaryLower.B6401Main
import ProximityPrize.SubmissionBinaryLower.OrderProfile

namespace ProximityPrize.SubmissionBinaryLower.B6409CubicCase
open Polynomial ReedSolomon PolynomialDifferential
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ListAndMCA BCHKSSubstitutionVanish
open B6409KerD3Orders B6402DimensionBudget B6401KerD2 B6401KerDOrders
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

abbrev A : ℕ := 1482188

/-- The affine word is bad on an agreement set if its two components cannot
both be interpolated there by polynomials of the code degree. -/
abbrev BadOn6409 := B6407HybridP64.BadOn6407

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
    (hbad : ∀ z ∈ Vs, BadOn6409 u₀ u₁ (Az z)) :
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

def Ticket.resultantHeight (t : Ticket) : ℕ := 3 * t.height + t.s * 192

def Ticket.columns (t : Ticket) (lower : ℕ) : ℕ :=
  fmE wY t.weight t.s - fmE wY (t.weight - lower) (t.s - 3)

def Ticket.orderCost (t : Ticket) (k : ℕ) : ℕ :=
  (t.height - 191) * (fmR t.m t.s - fmR (t.m-k) (t.s-3))

def Ticket.base (t : Ticket) (lower : ℕ) : ℤ :=
  (t.columns lower : ℤ) * (t.height + 1 - (t.weight/wY) : ℕ) - N * fmR t.m t.s * 192

def Ticket.valid (upper : ℕ) (t : Ticket) : Bool :=
  decide (0 < t.m ∧ 3 ≤ t.s ∧ 192 ≤ t.height ∧ t.weight / wY ≤ t.height ∧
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

def interval0 : Interval := ⟨0, 3145722, 4177913, 0, 0, 11428571429, -17022799882, [⟨21, 17, 847942, 27⟩]⟩
theorem interval0_ok : interval0.valid := by decide +kernel

def interval1 : Interval := ⟨0, 4177914, 5210105, 0, 0, 10623818526, -17111845894, [⟨23, 17, 721054, 26⟩]⟩
theorem interval1_ok : interval1.valid := by decide +kernel

def interval2 : Interval := ⟨0, 5210106, 6242297, 0, 0, 9456000000, -18939493212, [⟨25, 17, 627162, 26⟩]⟩
theorem interval2_ok : interval2.valid := by decide +kernel

def interval3 : Interval := ⟨0, 6242298, 7274489, 0, 0, 8647959184, -19486604992, [⟨28, 17, 540221, 24⟩]⟩
theorem interval3_ok : interval3.valid := by decide +kernel

def interval4 : Interval := ⟨0, 7274490, 8306681, 0, 0, 7658688866, -20258260538, [⟨31, 17, 474418, 22⟩]⟩
theorem interval4_ok : interval4.valid := by decide +kernel

def interval5 : Interval := ⟨0, 8306682, 9338873, 0, 0, 6364234057, -20841949910, [⟨39, 17, 380532, 17⟩]⟩
theorem interval5_ok : interval5.valid := by decide +kernel

def interval6 : Interval := ⟨0, 9338874, 10371065, 0, 0, 3678459938, -31892415642, [⟨31, 17, 431817, 24⟩]⟩
theorem interval6_ok : interval6.valid := by decide +kernel

def interval7 : Interval := ⟨0, 10371066, 11403257, 0, 0, 4156804734, -33215326922, [⟨26, 17, 463657, 32⟩]⟩
theorem interval7_ok : interval7.valid := by decide +kernel

def interval8 : Interval := ⟨0, 11403258, 12435449, 0, 0, 4375000000, -33089512190, [⟨24, 17, 463657, 37⟩]⟩
theorem interval8_ok : interval8.valid := by decide +kernel

def interval9 : Interval := ⟨0, 12435450, 13467641, 0, 0, 4727891156, -35282544236, [⟨21, 17, 475798, 48⟩]⟩
theorem interval9_ok : interval9.valid := by decide +kernel

def interval10 : Interval := ⟨0, 13467642, 14499833, 0, 0, 4487500000, -37507530656, [⟨20, 17, 464975, 54⟩]⟩
theorem interval10_ok : interval10.valid := by decide +kernel

def interval11 : Interval := ⟨0, 14499834, 15532025, 0, 0, 4570637119, -38111853065, [⟨19, 17, 454633, 61⟩]⟩
theorem interval11_ok : interval11.valid := by decide +kernel

def interval12 : Interval := ⟨0, 15532026, 16564217, 0, 0, 46450617, -751438473, [⟨18, 17, 443533, 1⟩]⟩
theorem interval12_ok : interval12.valid := by decide +kernel

def interval13 : Interval := ⟨0, 16564218, 17596409, 0, 0, 46450617, -695024595, [⟨18, 17, 425079, 1⟩]⟩
theorem interval13_ok : interval13.valid := by decide +kernel

def interval14 : Interval := ⟨0, 17596410, 18628601, 0, 0, 42129630, -696171426, [⟨18, 17, 407079, 1⟩]⟩
theorem interval14_ok : interval14.valid := by decide +kernel

def interval15 : Interval := ⟨0, 18628602, 19660793, 0, 0, 42129630, -645605589, [⟨18, 17, 390538, 1⟩]⟩
theorem interval15_ok : interval15.valid := by decide +kernel

def interval16 : Interval := ⟨0, 19660794, 20692985, 0, 0, 42129630, -600718585, [⟨18, 17, 375286, 1⟩]⟩
theorem interval16_ok : interval16.valid := by decide +kernel

def interval17 : Interval := ⟨0, 20692986, 20736220, 0, 0, 42129630, -600718585, [⟨18, 17, 375286, 1⟩]⟩
theorem interval17_ok : interval17.valid := by decide +kernel

def interval18 : Interval := ⟨0, 20736221, 20743426, 0, 0, 42129630, -600718585, [⟨18, 17, 375286, 1⟩]⟩
theorem interval18_ok : interval18.valid := by decide +kernel

def interval19 : Interval := ⟨0, 20743427, 20747029, 0, 0, 42129630, -598278765, [⟨18, 17, 374426, 1⟩]⟩
theorem interval19_ok : interval19.valid := by decide +kernel

def interval20 : Interval := ⟨0, 20747030, 20748830, 0, 0, 42129630, -598278765, [⟨18, 17, 374426, 1⟩]⟩
theorem interval20_ok : interval20.valid := by decide +kernel

def interval21 : Interval := ⟨0, 20748831, 20749731, 0, 0, 42129630, -598278765, [⟨18, 17, 374426, 1⟩]⟩
theorem interval21_ok : interval21.valid := by decide +kernel

def interval22 : Interval := ⟨0, 20749732, 20750181, 0, 0, 42129630, -598278765, [⟨18, 17, 374426, 1⟩]⟩
theorem interval22_ok : interval22.valid := by decide +kernel

def interval23 : Interval := ⟨0, 20750182, 20750406, 0, 0, 42129630, -598278765, [⟨18, 17, 374426, 1⟩]⟩
theorem interval23_ok : interval23.valid := by decide +kernel

def interval24 : Interval := ⟨0, 20750407, 20750519, 0, 0, 42129630, -598278765, [⟨18, 17, 374426, 1⟩]⟩
theorem interval24_ok : interval24.valid := by decide +kernel

def interval25 : Interval := ⟨0, 20750520, 20750575, 0, 0, 42129630, -598278765, [⟨18, 17, 374426, 1⟩]⟩
theorem interval25_ok : interval25.valid := by decide +kernel

def interval26 : Interval := ⟨0, 20750576, 20750603, 0, 0, 42129630, -598278765, [⟨18, 17, 374426, 1⟩]⟩
theorem interval26_ok : interval26.valid := by decide +kernel

def interval27 : Interval := ⟨0, 20750604, 20750617, 0, 0, 42129630, -598278765, [⟨18, 17, 374426, 1⟩]⟩
theorem interval27_ok : interval27.valid := by decide +kernel

def interval28 : Interval := ⟨0, 20750618, 20750624, 0, 0, 42129630, -598278765, [⟨18, 17, 374426, 1⟩]⟩
theorem interval28_ok : interval28.valid := by decide +kernel

def interval29 : Interval := ⟨0, 20750625, 20750628, 0, 0, 42129630, -598278765, [⟨18, 17, 374426, 1⟩]⟩
theorem interval29_ok : interval29.valid := by decide +kernel

def interval30 : Interval := ⟨0, 20750629, 20750630, 0, 0, 42129630, -598278765, [⟨18, 17, 374426, 1⟩]⟩
theorem interval30_ok : interval30.valid := by decide +kernel

def interval31 : Interval := ⟨0, 20750631, 20750631, 0, 0, 42129630, -598278765, [⟨18, 17, 374426, 1⟩]⟩
theorem interval31_ok : interval31.valid := by decide +kernel

def interval32 : Interval := ⟨1, 5242872, 6275063, 0, 0, 9456000000, -28395493212, [⟨25, 17, 627162, 26⟩]⟩
theorem interval32_ok : interval32.valid := by decide +kernel

def interval33 : Interval := ⟨1, 6275064, 7307255, 0, 0, 8647959184, -28134564176, [⟨28, 17, 540221, 24⟩]⟩
theorem interval33_ok : interval33.valid := by decide +kernel

def interval34 : Interval := ⟨1, 7307256, 8339447, 0, 0, 7470703125, -27565267425, [⟨32, 17, 462346, 21⟩]⟩
theorem interval34_ok : interval34.valid := by decide +kernel

def interval35 : Interval := ⟨1, 8339448, 9371639, 0, 0, 6364234057, -27206183967, [⟨39, 17, 380532, 17⟩]⟩
theorem interval35_ok : interval35.valid := by decide +kernel

def interval36 : Interval := ⟨1, 9371640, 10403831, 0, 0, 3107638889, -29159069421, [⟨24, 7, 652782, 27⟩]⟩
theorem interval36_ok : interval36.valid := by decide +kernel

def interval37 : Interval := ⟨1, 10403832, 11436023, 0, 0, 6250000, -564334190, [⟨12, 3, 1319386, 1⟩]⟩
theorem interval37_ok : interval37.valid := by decide +kernel

def interval38 : Interval := ⟨1, 11436024, 12468215, 0, 0, 300000000, -29772958316, [⟨10, 3, 1486572, 67⟩]⟩
theorem interval38_ok : interval38.valid := by decide +kernel

def interval39 : Interval := ⟨1, 12468216, 13500407, 0, 0, 2955555556, -38844499240, [⟨30, 14, 418739, 27⟩]⟩
theorem interval39_ok : interval39.valid := by decide +kernel

def interval40 : Interval := ⟨1, 13500408, 14532599, 0, 0, 3854595336, -42322472235, [⟨27, 17, 397184, 35⟩]⟩
theorem interval40_ok : interval40.valid := by decide +kernel

def interval41 : Interval := ⟨1, 14532600, 15564791, 0, 0, 4123263889, -43504940769, [⟨24, 17, 406068, 43⟩]⟩
theorem interval41_ok : interval41.valid := by decide +kernel

def interval42 : Interval := ⟨1, 15564792, 16596983, 0, 0, 4125000000, -48035196940, [⟨20, 17, 423976, 59⟩]⟩
theorem interval42_ok : interval42.valid := by decide +kernel

def interval43 : Interval := ⟨1, 16596984, 17629175, 0, 0, 4168975069, -49536610167, [⟨19, 17, 415356, 67⟩]⟩
theorem interval43_ok : interval43.valid := by decide +kernel

def interval44 : Interval := ⟨1, 17629176, 18661367, 0, 0, 41689751, -878356046, [⟨19, 17, 398152, 1⟩]⟩
theorem interval44_ok : interval44.valid := by decide +kernel

def interval45 : Interval := ⟨1, 18661368, 19693559, 0, 0, 42129630, -729864849, [⟨18, 17, 390538, 1⟩]⟩
theorem interval45_ok : interval45.valid := by decide +kernel

def interval46 : Interval := ⟨1, 19693560, 20725751, 0, 0, 37962963, -729072822, [⟨18, 17, 375286, 1⟩]⟩
theorem interval46_ok : interval46.valid := by decide +kernel

def interval47 : Interval := ⟨1, 20725752, 20738191, 0, 0, 37962963, -729072822, [⟨18, 17, 375286, 1⟩]⟩
theorem interval47_ok : interval47.valid := by decide +kernel

def interval48 : Interval := ⟨1, 20738192, 20744411, 0, 0, 37962963, -729072822, [⟨18, 17, 375286, 1⟩]⟩
theorem interval48_ok : interval48.valid := by decide +kernel

def interval49 : Interval := ⟨1, 20744412, 20747521, 0, 0, 37962963, -726443802, [⟨18, 17, 374426, 1⟩]⟩
theorem interval49_ok : interval49.valid := by decide +kernel

def interval50 : Interval := ⟨1, 20747522, 20749076, 0, 0, 37962963, -726443802, [⟨18, 17, 374426, 1⟩]⟩
theorem interval50_ok : interval50.valid := by decide +kernel

def interval51 : Interval := ⟨1, 20749077, 20749854, 0, 0, 37962963, -726443802, [⟨18, 17, 374426, 1⟩]⟩
theorem interval51_ok : interval51.valid := by decide +kernel

def interval52 : Interval := ⟨1, 20749855, 20750243, 0, 0, 37962963, -726443802, [⟨18, 17, 374426, 1⟩]⟩
theorem interval52_ok : interval52.valid := by decide +kernel

def interval53 : Interval := ⟨1, 20750244, 20750437, 0, 0, 37962963, -726443802, [⟨18, 17, 374426, 1⟩]⟩
theorem interval53_ok : interval53.valid := by decide +kernel

def interval54 : Interval := ⟨1, 20750438, 20750534, 0, 0, 37962963, -726443802, [⟨18, 17, 374426, 1⟩]⟩
theorem interval54_ok : interval54.valid := by decide +kernel

def interval55 : Interval := ⟨1, 20750535, 20750583, 0, 0, 37962963, -726443802, [⟨18, 17, 374426, 1⟩]⟩
theorem interval55_ok : interval55.valid := by decide +kernel

def interval56 : Interval := ⟨1, 20750584, 20750607, 0, 0, 37962963, -726443802, [⟨18, 17, 374426, 1⟩]⟩
theorem interval56_ok : interval56.valid := by decide +kernel

def interval57 : Interval := ⟨1, 20750608, 20750619, 0, 0, 37962963, -726443802, [⟨18, 17, 374426, 1⟩]⟩
theorem interval57_ok : interval57.valid := by decide +kernel

def interval58 : Interval := ⟨1, 20750620, 20750625, 0, 0, 37962963, -726443802, [⟨18, 17, 374426, 1⟩]⟩
theorem interval58_ok : interval58.valid := by decide +kernel

def interval59 : Interval := ⟨1, 20750626, 20750628, 0, 0, 37962963, -726443802, [⟨18, 17, 374426, 1⟩]⟩
theorem interval59_ok : interval59.valid := by decide +kernel

def interval60 : Interval := ⟨1, 20750629, 20750630, 0, 0, 37962963, -726443802, [⟨18, 17, 374426, 1⟩]⟩
theorem interval60_ok : interval60.valid := by decide +kernel

def interval61 : Interval := ⟨1, 20750631, 20750631, 0, 0, 37962963, -726443802, [⟨18, 17, 374426, 1⟩]⟩
theorem interval61_ok : interval61.valid := by decide +kernel

def interval62 : Interval := ⟨2, 7340022, 8372213, 0, 0, 7470703125, -34937114310, [⟨32, 17, 461042, 21⟩]⟩
theorem interval62_ok : interval62.valid := by decide +kernel

def interval63 : Interval := ⟨2, 8372214, 9404405, 0, 0, 6364234057, -33492304384, [⟨39, 17, 379647, 17⟩]⟩
theorem interval63_ok : interval63.valid := by decide +kernel

def interval64 : Interval := ⟨2, 9404406, 10436597, 0, 0, 2825000000, -31415202752, [⟨20, 6, 780079, 32⟩]⟩
theorem interval64_ok : interval64.valid := by decide +kernel

def interval65 : Interval := ⟨2, 10436598, 11468789, 0, 0, 625000000, -29653462070, [⟨12, 3, 1319386, 53⟩]⟩
theorem interval65_ok : interval65.valid := by decide +kernel

def interval66 : Interval := ⟨2, 11468790, 12500981, 0, 0, 532544379, -29474229058, [⟨13, 3, 1203379, 49⟩]⟩
theorem interval66_ok : interval66.valid := by decide +kernel

def interval67 : Interval := ⟨2, 12500982, 13533173, 0, 0, 510204082, -29712233554, [⟨14, 3, 1113621, 46⟩]⟩
theorem interval67_ok : interval67.valid := by decide +kernel

def interval68 : Interval := ⟨2, 13533174, 14565365, 0, 0, 250000000, -30680764041, [⟨10, 3, 1410000, 71⟩]⟩
theorem interval68_ok : interval68.valid := by decide +kernel

def interval69 : Interval := ⟨2, 14565366, 15597557, 0, 0, 2469136, -372626999, [⟨9, 3, 1486572, 1⟩]⟩
theorem interval69_ok : interval69.valid := by decide +kernel

def interval70 : Interval := ⟨2, 15597558, 16629749, 0, 0, 6250000, -312490855, [⟨8, 4, 1386136, 1⟩]⟩
theorem interval70_ok : interval70.valid := by decide +kernel

def interval71 : Interval := ⟨2, 16629750, 17661941, 0, 0, 3117283951, -49335241945, [⟨18, 12, 516672, 60⟩]⟩
theorem interval71_ok : interval71.valid := by decide +kernel

def interval72 : Interval := ⟨2, 17661942, 18694133, 0, 0, 3781163435, -59762705485, [⟨19, 17, 397184, 70⟩]⟩
theorem interval72_ok : interval72.valid := by decide +kernel

def interval73 : Interval := ⟨2, 18694134, 19726325, 0, 0, 3781163435, -58955361545, [⟨19, 17, 382313, 72⟩]⟩
theorem interval73_ok : interval73.valid := by decide +kernel

def interval74 : Interval := ⟨2, 19726326, 20734627, 0, 0, 37962963, -804998748, [⟨18, 17, 375286, 1⟩]⟩
theorem interval74_ok : interval74.valid := by decide +kernel

def interval75 : Interval := ⟨2, 20734628, 20742629, 0, 0, 37962963, -804998748, [⟨18, 17, 375286, 1⟩]⟩
theorem interval75_ok : interval75.valid := by decide +kernel

def interval76 : Interval := ⟨2, 20742630, 20746630, 0, 0, 37962963, -802369728, [⟨18, 17, 374426, 1⟩]⟩
theorem interval76_ok : interval76.valid := by decide +kernel

def interval77 : Interval := ⟨2, 20746631, 20748631, 0, 0, 37962963, -802369728, [⟨18, 17, 374426, 1⟩]⟩
theorem interval77_ok : interval77.valid := by decide +kernel

def interval78 : Interval := ⟨2, 20748632, 20749631, 0, 0, 37962963, -802369728, [⟨18, 17, 374426, 1⟩]⟩
theorem interval78_ok : interval78.valid := by decide +kernel

def interval79 : Interval := ⟨2, 20749632, 20750131, 0, 0, 37962963, -802369728, [⟨18, 17, 374426, 1⟩]⟩
theorem interval79_ok : interval79.valid := by decide +kernel

def interval80 : Interval := ⟨2, 20750132, 20750381, 0, 0, 37962963, -802369728, [⟨18, 17, 374426, 1⟩]⟩
theorem interval80_ok : interval80.valid := by decide +kernel

def interval81 : Interval := ⟨2, 20750382, 20750506, 0, 0, 37962963, -802369728, [⟨18, 17, 374426, 1⟩]⟩
theorem interval81_ok : interval81.valid := by decide +kernel

def interval82 : Interval := ⟨2, 20750507, 20750569, 0, 0, 37962963, -802369728, [⟨18, 17, 374426, 1⟩]⟩
theorem interval82_ok : interval82.valid := by decide +kernel

def interval83 : Interval := ⟨2, 20750570, 20750600, 0, 0, 37962963, -802369728, [⟨18, 17, 374426, 1⟩]⟩
theorem interval83_ok : interval83.valid := by decide +kernel

def interval84 : Interval := ⟨2, 20750601, 20750616, 0, 0, 37962963, -802369728, [⟨18, 17, 374426, 1⟩]⟩
theorem interval84_ok : interval84.valid := by decide +kernel

def interval85 : Interval := ⟨2, 20750617, 20750624, 0, 0, 37962963, -802369728, [⟨18, 17, 374426, 1⟩]⟩
theorem interval85_ok : interval85.valid := by decide +kernel

def interval86 : Interval := ⟨2, 20750625, 20750628, 0, 0, 37962963, -802369728, [⟨18, 17, 374426, 1⟩]⟩
theorem interval86_ok : interval86.valid := by decide +kernel

def interval87 : Interval := ⟨2, 20750629, 20750630, 0, 0, 37962963, -802369728, [⟨18, 17, 374426, 1⟩]⟩
theorem interval87_ok : interval87.valid := by decide +kernel

def interval88 : Interval := ⟨2, 20750631, 20750631, 0, 0, 37962963, -802369728, [⟨18, 17, 374426, 1⟩]⟩
theorem interval88_ok : interval88.valid := by decide +kernel

def interval89 : Interval := ⟨3, 9437172, 10469363, 0, 0, 2825000000, -34240202752, [⟨20, 6, 780079, 32⟩]⟩
theorem interval89_ok : interval89.valid := by decide +kernel

def interval90 : Interval := ⟨3, 10469364, 11501555, 0, 0, 625000000, -30278462070, [⟨12, 3, 1319386, 53⟩]⟩
theorem interval90_ok : interval90.valid := by decide +kernel

def interval91 : Interval := ⟨3, 11501556, 12533747, 0, 0, 532544379, -30006773437, [⟨13, 3, 1203379, 49⟩]⟩
theorem interval91_ok : interval91.valid := by decide +kernel

def interval92 : Interval := ⟨3, 12533748, 13565939, 0, 0, 510204082, -30222437636, [⟨14, 3, 1113621, 46⟩]⟩
theorem interval92_ok : interval92.valid := by decide +kernel

def interval93 : Interval := ⟨3, 13565940, 14417907, 0, 0, 473372781, -30248462472, [⟨13, 3, 1160850, 51⟩]⟩
theorem interval93_ok : interval93.valid := by decide +kernel

def interval94 : Interval := ⟨3, 14417908, 15450099, 0, 0, 0, -339252070, [⟨5, 3, 2147356, 2⟩]⟩
theorem interval94_ok : interval94.valid := by decide +kernel

def interval95 : Interval := ⟨3, 15450100, 16482291, 0, 0, 0, -326447908, [⟨5, 3, 2066317, 2⟩]⟩
theorem interval95_ok : interval95.valid := by decide +kernel

def interval96 : Interval := ⟨3, 16482292, 17514483, 0, 0, 0, -436927318, [⟨6, 4, 1571872, 2⟩]⟩
theorem interval96_ok : interval96.valid := by decide +kernel

def interval97 : Interval := ⟨3, 17514484, 18546675, 0, 0, 0, -420814994, [⟨6, 4, 1513914, 2⟩]⟩
theorem interval97_ok : interval97.valid := by decide +kernel

def interval98 : Interval := ⟨3, 18546676, 19578867, 0, 0, 3061224, -521258640, [⟨7, 5, 1203251, 2⟩]⟩
theorem interval98_ok : interval98.valid := by decide +kernel

def interval99 : Interval := ⟨3, 19578868, 20611059, 0, 0, 3125000, -638836120, [⟨8, 6, 986327, 2⟩]⟩
theorem interval99_ok : interval99.valid := by decide +kernel

def interval100 : Interval := ⟨3, 20611060, 20741908, 0, 0, 3407202216, -68488331895, [⟨19, 17, 367682, 75⟩]⟩
theorem interval100_ok : interval100.valid := by decide +kernel

def interval101 : Interval := ⟨3, 20741909, 20746270, 0, 0, 34072022, -1008443882, [⟨19, 17, 367682, 1⟩]⟩
theorem interval101_ok : interval101.valid := by decide +kernel

def interval102 : Interval := ⟨3, 20746271, 20748451, 0, 0, 34072022, -1008443882, [⟨19, 17, 367682, 1⟩]⟩
theorem interval102_ok : interval102.valid := by decide +kernel

def interval103 : Interval := ⟨3, 20748452, 20749541, 0, 0, 34072022, -1008443882, [⟨19, 17, 367682, 1⟩]⟩
theorem interval103_ok : interval103.valid := by decide +kernel

def interval104 : Interval := ⟨3, 20749542, 20750086, 0, 0, 34072022, -1008443882, [⟨19, 17, 367682, 1⟩]⟩
theorem interval104_ok : interval104.valid := by decide +kernel

def interval105 : Interval := ⟨3, 20750087, 20750359, 0, 0, 34072022, -1008443882, [⟨19, 17, 367682, 1⟩]⟩
theorem interval105_ok : interval105.valid := by decide +kernel

def interval106 : Interval := ⟨3, 20750360, 20750495, 0, 0, 34072022, -1008443882, [⟨19, 17, 367682, 1⟩]⟩
theorem interval106_ok : interval106.valid := by decide +kernel

def interval107 : Interval := ⟨3, 20750496, 20750563, 0, 0, 34072022, -1008443882, [⟨19, 17, 367682, 1⟩]⟩
theorem interval107_ok : interval107.valid := by decide +kernel

def interval108 : Interval := ⟨3, 20750564, 20750597, 0, 0, 34072022, -1008443882, [⟨19, 17, 367682, 1⟩]⟩
theorem interval108_ok : interval108.valid := by decide +kernel

def interval109 : Interval := ⟨3, 20750598, 20750614, 0, 0, 34072022, -1008443882, [⟨19, 17, 367682, 1⟩]⟩
theorem interval109_ok : interval109.valid := by decide +kernel

def interval110 : Interval := ⟨3, 20750615, 20750623, 0, 0, 34072022, -1008443882, [⟨19, 17, 367682, 1⟩]⟩
theorem interval110_ok : interval110.valid := by decide +kernel

def interval111 : Interval := ⟨3, 20750624, 20750627, 0, 0, 34072022, -1008443882, [⟨19, 17, 367682, 1⟩]⟩
theorem interval111_ok : interval111.valid := by decide +kernel

def interval112 : Interval := ⟨3, 20750628, 20750629, 0, 0, 34072022, -1008443882, [⟨19, 17, 367682, 1⟩]⟩
theorem interval112_ok : interval112.valid := by decide +kernel

def interval113 : Interval := ⟨3, 20750630, 20750630, 0, 0, 34072022, -1008443882, [⟨19, 17, 367682, 1⟩]⟩
theorem interval113_ok : interval113.valid := by decide +kernel

def interval114 : Interval := ⟨3, 20750631, 20750631, 0, 0, 34072022, -1008443882, [⟨19, 17, 367682, 1⟩]⟩
theorem interval114_ok : interval114.valid := by decide +kernel

def interval115 : Interval := ⟨4, 11534322, 12566513, 0, 0, 532544379, -30539317816, [⟨13, 3, 1203379, 49⟩]⟩
theorem interval115_ok : interval115.valid := by decide +kernel

def interval116 : Interval := ⟨4, 12566514, 13598705, 0, 0, 488888889, -30322797792, [⟨15, 3, 1049568, 42⟩]⟩
theorem interval116_ok : interval116.valid := by decide +kernel

def interval117 : Interval := ⟨4, 13598706, 14434289, 0, 0, 493827160, -31065572368, [⟨9, 3, 1528063, 81⟩]⟩
theorem interval117_ok : interval117.valid := by decide +kernel

def interval118 : Interval := ⟨4, 14434290, 15466481, 0, 0, 0, -339252070, [⟨5, 3, 2147356, 2⟩]⟩
theorem interval118_ok : interval118.valid := by decide +kernel

def interval119 : Interval := ⟨4, 15466482, 16498673, 0, 0, 0, -326447908, [⟨5, 3, 2066317, 2⟩]⟩
theorem interval119_ok : interval119.valid := by decide +kernel

def interval120 : Interval := ⟨4, 16498674, 17530865, 0, 0, 0, -436927318, [⟨6, 4, 1571872, 2⟩]⟩
theorem interval120_ok : interval120.valid := by decide +kernel

def interval121 : Interval := ⟨4, 17530866, 18563057, 0, 0, 0, -420814994, [⟨6, 4, 1513914, 2⟩]⟩
theorem interval121_ok : interval121.valid := by decide +kernel

def interval122 : Interval := ⟨4, 18563058, 19595249, 0, 0, 0, -536564760, [⟨7, 5, 1203251, 2⟩]⟩
theorem interval122_ok : interval122.valid := by decide +kernel

def interval123 : Interval := ⟨4, 19595250, 20627441, 0, 0, 0, -517596826, [⟨7, 5, 1160722, 2⟩]⟩
theorem interval123_ok : interval123.valid := by decide +kernel

def interval124 : Interval := ⟨4, 20627442, 20735233, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval124_ok : interval124.valid := by decide +kernel

def interval125 : Interval := ⟨4, 20735234, 20742932, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval125_ok : interval125.valid := by decide +kernel

def interval126 : Interval := ⟨4, 20742933, 20746782, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval126_ok : interval126.valid := by decide +kernel

def interval127 : Interval := ⟨4, 20746783, 20748707, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval127_ok : interval127.valid := by decide +kernel

def interval128 : Interval := ⟨4, 20748708, 20749669, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval128_ok : interval128.valid := by decide +kernel

def interval129 : Interval := ⟨4, 20749670, 20750150, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval129_ok : interval129.valid := by decide +kernel

def interval130 : Interval := ⟨4, 20750151, 20750391, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval130_ok : interval130.valid := by decide +kernel

def interval131 : Interval := ⟨4, 20750392, 20750511, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval131_ok : interval131.valid := by decide +kernel

def interval132 : Interval := ⟨4, 20750512, 20750571, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval132_ok : interval132.valid := by decide +kernel

def interval133 : Interval := ⟨4, 20750572, 20750601, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval133_ok : interval133.valid := by decide +kernel

def interval134 : Interval := ⟨4, 20750602, 20750616, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval134_ok : interval134.valid := by decide +kernel

def interval135 : Interval := ⟨4, 20750617, 20750624, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval135_ok : interval135.valid := by decide +kernel

def interval136 : Interval := ⟨4, 20750625, 20750628, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval136_ok : interval136.valid := by decide +kernel

def interval137 : Interval := ⟨4, 20750629, 20750630, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval137_ok : interval137.valid := by decide +kernel

def interval138 : Interval := ⟨4, 20750631, 20750631, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval138_ok : interval138.valid := by decide +kernel

def interval139 : Interval := ⟨5, 13631472, 14467055, 0, 0, 493827160, -31559399528, [⟨9, 3, 1528063, 81⟩]⟩
theorem interval139_ok : interval139.valid := by decide +kernel

def interval140 : Interval := ⟨5, 14467056, 15499247, 0, 0, 0, -339252070, [⟨5, 3, 2147356, 2⟩]⟩
theorem interval140_ok : interval140.valid := by decide +kernel

def interval141 : Interval := ⟨5, 15499248, 16531439, 0, 0, 0, -326447908, [⟨5, 3, 2066317, 2⟩]⟩
theorem interval141_ok : interval141.valid := by decide +kernel

def interval142 : Interval := ⟨5, 16531440, 17563631, 0, 0, 0, -436927318, [⟨6, 4, 1571872, 2⟩]⟩
theorem interval142_ok : interval142.valid := by decide +kernel

def interval143 : Interval := ⟨5, 17563632, 18595823, 0, 0, 0, -420814994, [⟨6, 4, 1513914, 2⟩]⟩
theorem interval143_ok : interval143.valid := by decide +kernel

def interval144 : Interval := ⟨5, 18595824, 19628015, 0, 0, 0, -536564760, [⟨7, 5, 1203251, 2⟩]⟩
theorem interval144_ok : interval144.valid := by decide +kernel

def interval145 : Interval := ⟨5, 19628016, 20660207, 0, 0, 0, -517596826, [⟨7, 5, 1160722, 2⟩]⟩
theorem interval145_ok : interval145.valid := by decide +kernel

def interval146 : Interval := ⟨5, 20660208, 20739328, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval146_ok : interval146.valid := by decide +kernel

def interval147 : Interval := ⟨5, 20739329, 20744980, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval147_ok : interval147.valid := by decide +kernel

def interval148 : Interval := ⟨5, 20744981, 20747806, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval148_ok : interval148.valid := by decide +kernel

def interval149 : Interval := ⟨5, 20747807, 20749219, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval149_ok : interval149.valid := by decide +kernel

def interval150 : Interval := ⟨5, 20749220, 20749925, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval150_ok : interval150.valid := by decide +kernel

def interval151 : Interval := ⟨5, 20749926, 20750278, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval151_ok : interval151.valid := by decide +kernel

def interval152 : Interval := ⟨5, 20750279, 20750455, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval152_ok : interval152.valid := by decide +kernel

def interval153 : Interval := ⟨5, 20750456, 20750543, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval153_ok : interval153.valid := by decide +kernel

def interval154 : Interval := ⟨5, 20750544, 20750587, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval154_ok : interval154.valid := by decide +kernel

def interval155 : Interval := ⟨5, 20750588, 20750609, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval155_ok : interval155.valid := by decide +kernel

def interval156 : Interval := ⟨5, 20750610, 20750620, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval156_ok : interval156.valid := by decide +kernel

def interval157 : Interval := ⟨5, 20750621, 20750626, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval157_ok : interval157.valid := by decide +kernel

def interval158 : Interval := ⟨5, 20750627, 20750629, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval158_ok : interval158.valid := by decide +kernel

def interval159 : Interval := ⟨5, 20750630, 20750630, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval159_ok : interval159.valid := by decide +kernel

def interval160 : Interval := ⟨5, 20750631, 20750631, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval160_ok : interval160.valid := by decide +kernel

def interval161 : Interval := ⟨6, 15728622, 16760813, 0, 0, 0, -213436780, [⟨6, 3, 1856163, 1⟩]⟩
theorem interval161_ok : interval161.valid := by decide +kernel

def interval162 : Interval := ⟨6, 16760814, 17793005, 0, 0, 0, -432784840, [⟨6, 4, 1556971, 2⟩]⟩
theorem interval162_ok : interval162.valid := by decide +kernel

def interval163 : Interval := ⟨6, 17793006, 18825197, 0, 0, 0, -416970810, [⟨6, 4, 1500086, 2⟩]⟩
theorem interval163_ok : interval163.valid := by decide +kernel

def interval164 : Interval := ⟨6, 18825198, 19857389, 0, 0, 0, -528813280, [⟨7, 5, 1185871, 2⟩]⟩
theorem interval164_ok : interval164.valid := by decide +kernel

def interval165 : Interval := ⟨6, 19857390, 20736675, 0, 0, 0, -513962818, [⟨7, 5, 1152574, 2⟩]⟩
theorem interval165_ok : interval165.valid := by decide +kernel

def interval166 : Interval := ⟨6, 20736676, 20743653, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval166_ok : interval166.valid := by decide +kernel

def interval167 : Interval := ⟨6, 20743654, 20747142, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval167_ok : interval167.valid := by decide +kernel

def interval168 : Interval := ⟨6, 20747143, 20748887, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval168_ok : interval168.valid := by decide +kernel

def interval169 : Interval := ⟨6, 20748888, 20749759, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval169_ok : interval169.valid := by decide +kernel

def interval170 : Interval := ⟨6, 20749760, 20750195, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval170_ok : interval170.valid := by decide +kernel

def interval171 : Interval := ⟨6, 20750196, 20750413, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval171_ok : interval171.valid := by decide +kernel

def interval172 : Interval := ⟨6, 20750414, 20750522, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval172_ok : interval172.valid := by decide +kernel

def interval173 : Interval := ⟨6, 20750523, 20750577, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval173_ok : interval173.valid := by decide +kernel

def interval174 : Interval := ⟨6, 20750578, 20750604, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval174_ok : interval174.valid := by decide +kernel

def interval175 : Interval := ⟨6, 20750605, 20750618, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval175_ok : interval175.valid := by decide +kernel

def interval176 : Interval := ⟨6, 20750619, 20750625, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval176_ok : interval176.valid := by decide +kernel

def interval177 : Interval := ⟨6, 20750626, 20750628, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval177_ok : interval177.valid := by decide +kernel

def interval178 : Interval := ⟨6, 20750629, 20750630, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval178_ok : interval178.valid := by decide +kernel

def interval179 : Interval := ⟨6, 20750631, 20750631, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval179_ok : interval179.valid := by decide +kernel

def interval180 : Interval := ⟨7, 17825772, 18857963, 0, 0, 0, -416970810, [⟨6, 4, 1500086, 2⟩]⟩
theorem interval180_ok : interval180.valid := by decide +kernel

def interval181 : Interval := ⟨7, 18857964, 19890155, 0, 0, 0, -528813280, [⟨7, 5, 1185871, 2⟩]⟩
theorem interval181_ok : interval181.valid := by decide +kernel

def interval182 : Interval := ⟨7, 19890156, 20737187, 0, 0, 0, -513962818, [⟨7, 5, 1152574, 2⟩]⟩
theorem interval182_ok : interval182.valid := by decide +kernel

def interval183 : Interval := ⟨7, 20737188, 20743909, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval183_ok : interval183.valid := by decide +kernel

def interval184 : Interval := ⟨7, 20743910, 20747270, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval184_ok : interval184.valid := by decide +kernel

def interval185 : Interval := ⟨7, 20747271, 20748951, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval185_ok : interval185.valid := by decide +kernel

def interval186 : Interval := ⟨7, 20748952, 20749791, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval186_ok : interval186.valid := by decide +kernel

def interval187 : Interval := ⟨7, 20749792, 20750211, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval187_ok : interval187.valid := by decide +kernel

def interval188 : Interval := ⟨7, 20750212, 20750421, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval188_ok : interval188.valid := by decide +kernel

def interval189 : Interval := ⟨7, 20750422, 20750526, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval189_ok : interval189.valid := by decide +kernel

def interval190 : Interval := ⟨7, 20750527, 20750579, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval190_ok : interval190.valid := by decide +kernel

def interval191 : Interval := ⟨7, 20750580, 20750605, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval191_ok : interval191.valid := by decide +kernel

def interval192 : Interval := ⟨7, 20750606, 20750618, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval192_ok : interval192.valid := by decide +kernel

def interval193 : Interval := ⟨7, 20750619, 20750625, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval193_ok : interval193.valid := by decide +kernel

def interval194 : Interval := ⟨7, 20750626, 20750628, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval194_ok : interval194.valid := by decide +kernel

def interval195 : Interval := ⟨7, 20750629, 20750630, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval195_ok : interval195.valid := by decide +kernel

def interval196 : Interval := ⟨7, 20750631, 20750631, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval196_ok : interval196.valid := by decide +kernel

def interval197 : Interval := ⟨8, 19922922, 20737699, 0, 0, 0, -513962818, [⟨7, 5, 1152574, 2⟩]⟩
theorem interval197_ok : interval197.valid := by decide +kernel

def interval198 : Interval := ⟨8, 20737700, 20744165, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval198_ok : interval198.valid := by decide +kernel

def interval199 : Interval := ⟨8, 20744166, 20747398, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval199_ok : interval199.valid := by decide +kernel

def interval200 : Interval := ⟨8, 20747399, 20749015, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval200_ok : interval200.valid := by decide +kernel

def interval201 : Interval := ⟨8, 20749016, 20749823, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval201_ok : interval201.valid := by decide +kernel

def interval202 : Interval := ⟨8, 20749824, 20750227, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval202_ok : interval202.valid := by decide +kernel

def interval203 : Interval := ⟨8, 20750228, 20750429, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval203_ok : interval203.valid := by decide +kernel

def interval204 : Interval := ⟨8, 20750430, 20750530, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval204_ok : interval204.valid := by decide +kernel

def interval205 : Interval := ⟨8, 20750531, 20750581, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval205_ok : interval205.valid := by decide +kernel

def interval206 : Interval := ⟨8, 20750582, 20750606, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval206_ok : interval206.valid := by decide +kernel

def interval207 : Interval := ⟨8, 20750607, 20750619, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval207_ok : interval207.valid := by decide +kernel

def interval208 : Interval := ⟨8, 20750620, 20750625, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval208_ok : interval208.valid := by decide +kernel

def interval209 : Interval := ⟨8, 20750626, 20750628, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval209_ok : interval209.valid := by decide +kernel

def interval210 : Interval := ⟨8, 20750629, 20750630, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval210_ok : interval210.valid := by decide +kernel

def interval211 : Interval := ⟨8, 20750631, 20750631, 40625000, 3125000, 0, -656764150, [⟨8, 6, 980436, 2⟩]⟩
theorem interval211_ok : interval211.valid := by decide +kernel

theorem interval_cover (b W : ℕ) (hb : b ≤ 8)
    (hlo : (3+2*b)*wY-3 ≤ W) (hhi : W ≤ 20750631) :
    ∃ c : Interval, c.valid ∧ c.b = b ∧ c.lower ≤ W ∧ W ≤ c.upper := by
  norm_num [wY] at hlo
  interval_cases b
  · by_cases h19660793 : W ≤ 19660793
    · by_cases h11403257 : W ≤ 11403257
      · by_cases h7274489 : W ≤ 7274489
        · by_cases h5210105 : W ≤ 5210105
          · by_cases h4177913 : W ≤ 4177913
            · exact ⟨interval0, interval0_ok, rfl, by change 3145722 ≤ W; omega, by change W ≤ 4177913; omega⟩
            · exact ⟨interval1, interval1_ok, rfl, by change 4177914 ≤ W; omega, by change W ≤ 5210105; omega⟩
          · by_cases h6242297 : W ≤ 6242297
            · exact ⟨interval2, interval2_ok, rfl, by change 5210106 ≤ W; omega, by change W ≤ 6242297; omega⟩
            · exact ⟨interval3, interval3_ok, rfl, by change 6242298 ≤ W; omega, by change W ≤ 7274489; omega⟩
        · by_cases h9338873 : W ≤ 9338873
          · by_cases h8306681 : W ≤ 8306681
            · exact ⟨interval4, interval4_ok, rfl, by change 7274490 ≤ W; omega, by change W ≤ 8306681; omega⟩
            · exact ⟨interval5, interval5_ok, rfl, by change 8306682 ≤ W; omega, by change W ≤ 9338873; omega⟩
          · by_cases h10371065 : W ≤ 10371065
            · exact ⟨interval6, interval6_ok, rfl, by change 9338874 ≤ W; omega, by change W ≤ 10371065; omega⟩
            · exact ⟨interval7, interval7_ok, rfl, by change 10371066 ≤ W; omega, by change W ≤ 11403257; omega⟩
      · by_cases h15532025 : W ≤ 15532025
        · by_cases h13467641 : W ≤ 13467641
          · by_cases h12435449 : W ≤ 12435449
            · exact ⟨interval8, interval8_ok, rfl, by change 11403258 ≤ W; omega, by change W ≤ 12435449; omega⟩
            · exact ⟨interval9, interval9_ok, rfl, by change 12435450 ≤ W; omega, by change W ≤ 13467641; omega⟩
          · by_cases h14499833 : W ≤ 14499833
            · exact ⟨interval10, interval10_ok, rfl, by change 13467642 ≤ W; omega, by change W ≤ 14499833; omega⟩
            · exact ⟨interval11, interval11_ok, rfl, by change 14499834 ≤ W; omega, by change W ≤ 15532025; omega⟩
        · by_cases h17596409 : W ≤ 17596409
          · by_cases h16564217 : W ≤ 16564217
            · exact ⟨interval12, interval12_ok, rfl, by change 15532026 ≤ W; omega, by change W ≤ 16564217; omega⟩
            · exact ⟨interval13, interval13_ok, rfl, by change 16564218 ≤ W; omega, by change W ≤ 17596409; omega⟩
          · by_cases h18628601 : W ≤ 18628601
            · exact ⟨interval14, interval14_ok, rfl, by change 17596410 ≤ W; omega, by change W ≤ 18628601; omega⟩
            · exact ⟨interval15, interval15_ok, rfl, by change 18628602 ≤ W; omega, by change W ≤ 19660793; omega⟩
    · by_cases h20750406 : W ≤ 20750406
      · by_cases h20747029 : W ≤ 20747029
        · by_cases h20736220 : W ≤ 20736220
          · by_cases h20692985 : W ≤ 20692985
            · exact ⟨interval16, interval16_ok, rfl, by change 19660794 ≤ W; omega, by change W ≤ 20692985; omega⟩
            · exact ⟨interval17, interval17_ok, rfl, by change 20692986 ≤ W; omega, by change W ≤ 20736220; omega⟩
          · by_cases h20743426 : W ≤ 20743426
            · exact ⟨interval18, interval18_ok, rfl, by change 20736221 ≤ W; omega, by change W ≤ 20743426; omega⟩
            · exact ⟨interval19, interval19_ok, rfl, by change 20743427 ≤ W; omega, by change W ≤ 20747029; omega⟩
        · by_cases h20749731 : W ≤ 20749731
          · by_cases h20748830 : W ≤ 20748830
            · exact ⟨interval20, interval20_ok, rfl, by change 20747030 ≤ W; omega, by change W ≤ 20748830; omega⟩
            · exact ⟨interval21, interval21_ok, rfl, by change 20748831 ≤ W; omega, by change W ≤ 20749731; omega⟩
          · by_cases h20750181 : W ≤ 20750181
            · exact ⟨interval22, interval22_ok, rfl, by change 20749732 ≤ W; omega, by change W ≤ 20750181; omega⟩
            · exact ⟨interval23, interval23_ok, rfl, by change 20750182 ≤ W; omega, by change W ≤ 20750406; omega⟩
      · by_cases h20750617 : W ≤ 20750617
        · by_cases h20750575 : W ≤ 20750575
          · by_cases h20750519 : W ≤ 20750519
            · exact ⟨interval24, interval24_ok, rfl, by change 20750407 ≤ W; omega, by change W ≤ 20750519; omega⟩
            · exact ⟨interval25, interval25_ok, rfl, by change 20750520 ≤ W; omega, by change W ≤ 20750575; omega⟩
          · by_cases h20750603 : W ≤ 20750603
            · exact ⟨interval26, interval26_ok, rfl, by change 20750576 ≤ W; omega, by change W ≤ 20750603; omega⟩
            · exact ⟨interval27, interval27_ok, rfl, by change 20750604 ≤ W; omega, by change W ≤ 20750617; omega⟩
        · by_cases h20750628 : W ≤ 20750628
          · by_cases h20750624 : W ≤ 20750624
            · exact ⟨interval28, interval28_ok, rfl, by change 20750618 ≤ W; omega, by change W ≤ 20750624; omega⟩
            · exact ⟨interval29, interval29_ok, rfl, by change 20750625 ≤ W; omega, by change W ≤ 20750628; omega⟩
          · by_cases h20750630 : W ≤ 20750630
            · exact ⟨interval30, interval30_ok, rfl, by change 20750629 ≤ W; omega, by change W ≤ 20750630; omega⟩
            · exact ⟨interval31, interval31_ok, rfl, by change 20750631 ≤ W; omega, by change W ≤ 20750631; omega⟩
  · by_cases h20725751 : W ≤ 20725751
    · by_cases h12468215 : W ≤ 12468215
      · by_cases h8339447 : W ≤ 8339447
        · by_cases h6275063 : W ≤ 6275063
          · exact ⟨interval32, interval32_ok, rfl, by change 5242872 ≤ W; omega, by change W ≤ 6275063; omega⟩
          · by_cases h7307255 : W ≤ 7307255
            · exact ⟨interval33, interval33_ok, rfl, by change 6275064 ≤ W; omega, by change W ≤ 7307255; omega⟩
            · exact ⟨interval34, interval34_ok, rfl, by change 7307256 ≤ W; omega, by change W ≤ 8339447; omega⟩
        · by_cases h10403831 : W ≤ 10403831
          · by_cases h9371639 : W ≤ 9371639
            · exact ⟨interval35, interval35_ok, rfl, by change 8339448 ≤ W; omega, by change W ≤ 9371639; omega⟩
            · exact ⟨interval36, interval36_ok, rfl, by change 9371640 ≤ W; omega, by change W ≤ 10403831; omega⟩
          · by_cases h11436023 : W ≤ 11436023
            · exact ⟨interval37, interval37_ok, rfl, by change 10403832 ≤ W; omega, by change W ≤ 11436023; omega⟩
            · exact ⟨interval38, interval38_ok, rfl, by change 11436024 ≤ W; omega, by change W ≤ 12468215; omega⟩
      · by_cases h16596983 : W ≤ 16596983
        · by_cases h14532599 : W ≤ 14532599
          · by_cases h13500407 : W ≤ 13500407
            · exact ⟨interval39, interval39_ok, rfl, by change 12468216 ≤ W; omega, by change W ≤ 13500407; omega⟩
            · exact ⟨interval40, interval40_ok, rfl, by change 13500408 ≤ W; omega, by change W ≤ 14532599; omega⟩
          · by_cases h15564791 : W ≤ 15564791
            · exact ⟨interval41, interval41_ok, rfl, by change 14532600 ≤ W; omega, by change W ≤ 15564791; omega⟩
            · exact ⟨interval42, interval42_ok, rfl, by change 15564792 ≤ W; omega, by change W ≤ 16596983; omega⟩
        · by_cases h18661367 : W ≤ 18661367
          · by_cases h17629175 : W ≤ 17629175
            · exact ⟨interval43, interval43_ok, rfl, by change 16596984 ≤ W; omega, by change W ≤ 17629175; omega⟩
            · exact ⟨interval44, interval44_ok, rfl, by change 17629176 ≤ W; omega, by change W ≤ 18661367; omega⟩
          · by_cases h19693559 : W ≤ 19693559
            · exact ⟨interval45, interval45_ok, rfl, by change 18661368 ≤ W; omega, by change W ≤ 19693559; omega⟩
            · exact ⟨interval46, interval46_ok, rfl, by change 19693560 ≤ W; omega, by change W ≤ 20725751; omega⟩
    · by_cases h20750437 : W ≤ 20750437
      · by_cases h20747521 : W ≤ 20747521
        · by_cases h20738191 : W ≤ 20738191
          · exact ⟨interval47, interval47_ok, rfl, by change 20725752 ≤ W; omega, by change W ≤ 20738191; omega⟩
          · by_cases h20744411 : W ≤ 20744411
            · exact ⟨interval48, interval48_ok, rfl, by change 20738192 ≤ W; omega, by change W ≤ 20744411; omega⟩
            · exact ⟨interval49, interval49_ok, rfl, by change 20744412 ≤ W; omega, by change W ≤ 20747521; omega⟩
        · by_cases h20749854 : W ≤ 20749854
          · by_cases h20749076 : W ≤ 20749076
            · exact ⟨interval50, interval50_ok, rfl, by change 20747522 ≤ W; omega, by change W ≤ 20749076; omega⟩
            · exact ⟨interval51, interval51_ok, rfl, by change 20749077 ≤ W; omega, by change W ≤ 20749854; omega⟩
          · by_cases h20750243 : W ≤ 20750243
            · exact ⟨interval52, interval52_ok, rfl, by change 20749855 ≤ W; omega, by change W ≤ 20750243; omega⟩
            · exact ⟨interval53, interval53_ok, rfl, by change 20750244 ≤ W; omega, by change W ≤ 20750437; omega⟩
      · by_cases h20750619 : W ≤ 20750619
        · by_cases h20750583 : W ≤ 20750583
          · by_cases h20750534 : W ≤ 20750534
            · exact ⟨interval54, interval54_ok, rfl, by change 20750438 ≤ W; omega, by change W ≤ 20750534; omega⟩
            · exact ⟨interval55, interval55_ok, rfl, by change 20750535 ≤ W; omega, by change W ≤ 20750583; omega⟩
          · by_cases h20750607 : W ≤ 20750607
            · exact ⟨interval56, interval56_ok, rfl, by change 20750584 ≤ W; omega, by change W ≤ 20750607; omega⟩
            · exact ⟨interval57, interval57_ok, rfl, by change 20750608 ≤ W; omega, by change W ≤ 20750619; omega⟩
        · by_cases h20750628 : W ≤ 20750628
          · by_cases h20750625 : W ≤ 20750625
            · exact ⟨interval58, interval58_ok, rfl, by change 20750620 ≤ W; omega, by change W ≤ 20750625; omega⟩
            · exact ⟨interval59, interval59_ok, rfl, by change 20750626 ≤ W; omega, by change W ≤ 20750628; omega⟩
          · by_cases h20750630 : W ≤ 20750630
            · exact ⟨interval60, interval60_ok, rfl, by change 20750629 ≤ W; omega, by change W ≤ 20750630; omega⟩
            · exact ⟨interval61, interval61_ok, rfl, by change 20750631 ≤ W; omega, by change W ≤ 20750631; omega⟩
  · by_cases h20734627 : W ≤ 20734627
    · by_cases h13533173 : W ≤ 13533173
      · by_cases h10436597 : W ≤ 10436597
        · by_cases h8372213 : W ≤ 8372213
          · exact ⟨interval62, interval62_ok, rfl, by change 7340022 ≤ W; omega, by change W ≤ 8372213; omega⟩
          · by_cases h9404405 : W ≤ 9404405
            · exact ⟨interval63, interval63_ok, rfl, by change 8372214 ≤ W; omega, by change W ≤ 9404405; omega⟩
            · exact ⟨interval64, interval64_ok, rfl, by change 9404406 ≤ W; omega, by change W ≤ 10436597; omega⟩
        · by_cases h11468789 : W ≤ 11468789
          · exact ⟨interval65, interval65_ok, rfl, by change 10436598 ≤ W; omega, by change W ≤ 11468789; omega⟩
          · by_cases h12500981 : W ≤ 12500981
            · exact ⟨interval66, interval66_ok, rfl, by change 11468790 ≤ W; omega, by change W ≤ 12500981; omega⟩
            · exact ⟨interval67, interval67_ok, rfl, by change 12500982 ≤ W; omega, by change W ≤ 13533173; omega⟩
      · by_cases h16629749 : W ≤ 16629749
        · by_cases h14565365 : W ≤ 14565365
          · exact ⟨interval68, interval68_ok, rfl, by change 13533174 ≤ W; omega, by change W ≤ 14565365; omega⟩
          · by_cases h15597557 : W ≤ 15597557
            · exact ⟨interval69, interval69_ok, rfl, by change 14565366 ≤ W; omega, by change W ≤ 15597557; omega⟩
            · exact ⟨interval70, interval70_ok, rfl, by change 15597558 ≤ W; omega, by change W ≤ 16629749; omega⟩
        · by_cases h18694133 : W ≤ 18694133
          · by_cases h17661941 : W ≤ 17661941
            · exact ⟨interval71, interval71_ok, rfl, by change 16629750 ≤ W; omega, by change W ≤ 17661941; omega⟩
            · exact ⟨interval72, interval72_ok, rfl, by change 17661942 ≤ W; omega, by change W ≤ 18694133; omega⟩
          · by_cases h19726325 : W ≤ 19726325
            · exact ⟨interval73, interval73_ok, rfl, by change 18694134 ≤ W; omega, by change W ≤ 19726325; omega⟩
            · exact ⟨interval74, interval74_ok, rfl, by change 19726326 ≤ W; omega, by change W ≤ 20734627; omega⟩
    · by_cases h20750506 : W ≤ 20750506
      · by_cases h20748631 : W ≤ 20748631
        · by_cases h20742629 : W ≤ 20742629
          · exact ⟨interval75, interval75_ok, rfl, by change 20734628 ≤ W; omega, by change W ≤ 20742629; omega⟩
          · by_cases h20746630 : W ≤ 20746630
            · exact ⟨interval76, interval76_ok, rfl, by change 20742630 ≤ W; omega, by change W ≤ 20746630; omega⟩
            · exact ⟨interval77, interval77_ok, rfl, by change 20746631 ≤ W; omega, by change W ≤ 20748631; omega⟩
        · by_cases h20750131 : W ≤ 20750131
          · by_cases h20749631 : W ≤ 20749631
            · exact ⟨interval78, interval78_ok, rfl, by change 20748632 ≤ W; omega, by change W ≤ 20749631; omega⟩
            · exact ⟨interval79, interval79_ok, rfl, by change 20749632 ≤ W; omega, by change W ≤ 20750131; omega⟩
          · by_cases h20750381 : W ≤ 20750381
            · exact ⟨interval80, interval80_ok, rfl, by change 20750132 ≤ W; omega, by change W ≤ 20750381; omega⟩
            · exact ⟨interval81, interval81_ok, rfl, by change 20750382 ≤ W; omega, by change W ≤ 20750506; omega⟩
      · by_cases h20750616 : W ≤ 20750616
        · by_cases h20750569 : W ≤ 20750569
          · exact ⟨interval82, interval82_ok, rfl, by change 20750507 ≤ W; omega, by change W ≤ 20750569; omega⟩
          · by_cases h20750600 : W ≤ 20750600
            · exact ⟨interval83, interval83_ok, rfl, by change 20750570 ≤ W; omega, by change W ≤ 20750600; omega⟩
            · exact ⟨interval84, interval84_ok, rfl, by change 20750601 ≤ W; omega, by change W ≤ 20750616; omega⟩
        · by_cases h20750628 : W ≤ 20750628
          · by_cases h20750624 : W ≤ 20750624
            · exact ⟨interval85, interval85_ok, rfl, by change 20750617 ≤ W; omega, by change W ≤ 20750624; omega⟩
            · exact ⟨interval86, interval86_ok, rfl, by change 20750625 ≤ W; omega, by change W ≤ 20750628; omega⟩
          · by_cases h20750630 : W ≤ 20750630
            · exact ⟨interval87, interval87_ok, rfl, by change 20750629 ≤ W; omega, by change W ≤ 20750630; omega⟩
            · exact ⟨interval88, interval88_ok, rfl, by change 20750631 ≤ W; omega, by change W ≤ 20750631; omega⟩
  · by_cases h20746270 : W ≤ 20746270
    · by_cases h15450099 : W ≤ 15450099
      · by_cases h12533747 : W ≤ 12533747
        · by_cases h10469363 : W ≤ 10469363
          · exact ⟨interval89, interval89_ok, rfl, by change 9437172 ≤ W; omega, by change W ≤ 10469363; omega⟩
          · by_cases h11501555 : W ≤ 11501555
            · exact ⟨interval90, interval90_ok, rfl, by change 10469364 ≤ W; omega, by change W ≤ 11501555; omega⟩
            · exact ⟨interval91, interval91_ok, rfl, by change 11501556 ≤ W; omega, by change W ≤ 12533747; omega⟩
        · by_cases h13565939 : W ≤ 13565939
          · exact ⟨interval92, interval92_ok, rfl, by change 12533748 ≤ W; omega, by change W ≤ 13565939; omega⟩
          · by_cases h14417907 : W ≤ 14417907
            · exact ⟨interval93, interval93_ok, rfl, by change 13565940 ≤ W; omega, by change W ≤ 14417907; omega⟩
            · exact ⟨interval94, interval94_ok, rfl, by change 14417908 ≤ W; omega, by change W ≤ 15450099; omega⟩
      · by_cases h18546675 : W ≤ 18546675
        · by_cases h16482291 : W ≤ 16482291
          · exact ⟨interval95, interval95_ok, rfl, by change 15450100 ≤ W; omega, by change W ≤ 16482291; omega⟩
          · by_cases h17514483 : W ≤ 17514483
            · exact ⟨interval96, interval96_ok, rfl, by change 16482292 ≤ W; omega, by change W ≤ 17514483; omega⟩
            · exact ⟨interval97, interval97_ok, rfl, by change 17514484 ≤ W; omega, by change W ≤ 18546675; omega⟩
        · by_cases h20611059 : W ≤ 20611059
          · by_cases h19578867 : W ≤ 19578867
            · exact ⟨interval98, interval98_ok, rfl, by change 18546676 ≤ W; omega, by change W ≤ 19578867; omega⟩
            · exact ⟨interval99, interval99_ok, rfl, by change 19578868 ≤ W; omega, by change W ≤ 20611059; omega⟩
          · by_cases h20741908 : W ≤ 20741908
            · exact ⟨interval100, interval100_ok, rfl, by change 20611060 ≤ W; omega, by change W ≤ 20741908; omega⟩
            · exact ⟨interval101, interval101_ok, rfl, by change 20741909 ≤ W; omega, by change W ≤ 20746270; omega⟩
    · by_cases h20750563 : W ≤ 20750563
      · by_cases h20750086 : W ≤ 20750086
        · by_cases h20748451 : W ≤ 20748451
          · exact ⟨interval102, interval102_ok, rfl, by change 20746271 ≤ W; omega, by change W ≤ 20748451; omega⟩
          · by_cases h20749541 : W ≤ 20749541
            · exact ⟨interval103, interval103_ok, rfl, by change 20748452 ≤ W; omega, by change W ≤ 20749541; omega⟩
            · exact ⟨interval104, interval104_ok, rfl, by change 20749542 ≤ W; omega, by change W ≤ 20750086; omega⟩
        · by_cases h20750359 : W ≤ 20750359
          · exact ⟨interval105, interval105_ok, rfl, by change 20750087 ≤ W; omega, by change W ≤ 20750359; omega⟩
          · by_cases h20750495 : W ≤ 20750495
            · exact ⟨interval106, interval106_ok, rfl, by change 20750360 ≤ W; omega, by change W ≤ 20750495; omega⟩
            · exact ⟨interval107, interval107_ok, rfl, by change 20750496 ≤ W; omega, by change W ≤ 20750563; omega⟩
      · by_cases h20750623 : W ≤ 20750623
        · by_cases h20750597 : W ≤ 20750597
          · exact ⟨interval108, interval108_ok, rfl, by change 20750564 ≤ W; omega, by change W ≤ 20750597; omega⟩
          · by_cases h20750614 : W ≤ 20750614
            · exact ⟨interval109, interval109_ok, rfl, by change 20750598 ≤ W; omega, by change W ≤ 20750614; omega⟩
            · exact ⟨interval110, interval110_ok, rfl, by change 20750615 ≤ W; omega, by change W ≤ 20750623; omega⟩
        · by_cases h20750629 : W ≤ 20750629
          · by_cases h20750627 : W ≤ 20750627
            · exact ⟨interval111, interval111_ok, rfl, by change 20750624 ≤ W; omega, by change W ≤ 20750627; omega⟩
            · exact ⟨interval112, interval112_ok, rfl, by change 20750628 ≤ W; omega, by change W ≤ 20750629; omega⟩
          · by_cases h20750630 : W ≤ 20750630
            · exact ⟨interval113, interval113_ok, rfl, by change 20750630 ≤ W; omega, by change W ≤ 20750630; omega⟩
            · exact ⟨interval114, interval114_ok, rfl, by change 20750631 ≤ W; omega, by change W ≤ 20750631; omega⟩
  · by_cases h20746782 : W ≤ 20746782
    · by_cases h17530865 : W ≤ 17530865
      · by_cases h14434289 : W ≤ 14434289
        · by_cases h12566513 : W ≤ 12566513
          · exact ⟨interval115, interval115_ok, rfl, by change 11534322 ≤ W; omega, by change W ≤ 12566513; omega⟩
          · by_cases h13598705 : W ≤ 13598705
            · exact ⟨interval116, interval116_ok, rfl, by change 12566514 ≤ W; omega, by change W ≤ 13598705; omega⟩
            · exact ⟨interval117, interval117_ok, rfl, by change 13598706 ≤ W; omega, by change W ≤ 14434289; omega⟩
        · by_cases h15466481 : W ≤ 15466481
          · exact ⟨interval118, interval118_ok, rfl, by change 14434290 ≤ W; omega, by change W ≤ 15466481; omega⟩
          · by_cases h16498673 : W ≤ 16498673
            · exact ⟨interval119, interval119_ok, rfl, by change 15466482 ≤ W; omega, by change W ≤ 16498673; omega⟩
            · exact ⟨interval120, interval120_ok, rfl, by change 16498674 ≤ W; omega, by change W ≤ 17530865; omega⟩
      · by_cases h20627441 : W ≤ 20627441
        · by_cases h18563057 : W ≤ 18563057
          · exact ⟨interval121, interval121_ok, rfl, by change 17530866 ≤ W; omega, by change W ≤ 18563057; omega⟩
          · by_cases h19595249 : W ≤ 19595249
            · exact ⟨interval122, interval122_ok, rfl, by change 18563058 ≤ W; omega, by change W ≤ 19595249; omega⟩
            · exact ⟨interval123, interval123_ok, rfl, by change 19595250 ≤ W; omega, by change W ≤ 20627441; omega⟩
        · by_cases h20735233 : W ≤ 20735233
          · exact ⟨interval124, interval124_ok, rfl, by change 20627442 ≤ W; omega, by change W ≤ 20735233; omega⟩
          · by_cases h20742932 : W ≤ 20742932
            · exact ⟨interval125, interval125_ok, rfl, by change 20735234 ≤ W; omega, by change W ≤ 20742932; omega⟩
            · exact ⟨interval126, interval126_ok, rfl, by change 20742933 ≤ W; omega, by change W ≤ 20746782; omega⟩
    · by_cases h20750571 : W ≤ 20750571
      · by_cases h20750150 : W ≤ 20750150
        · by_cases h20748707 : W ≤ 20748707
          · exact ⟨interval127, interval127_ok, rfl, by change 20746783 ≤ W; omega, by change W ≤ 20748707; omega⟩
          · by_cases h20749669 : W ≤ 20749669
            · exact ⟨interval128, interval128_ok, rfl, by change 20748708 ≤ W; omega, by change W ≤ 20749669; omega⟩
            · exact ⟨interval129, interval129_ok, rfl, by change 20749670 ≤ W; omega, by change W ≤ 20750150; omega⟩
        · by_cases h20750391 : W ≤ 20750391
          · exact ⟨interval130, interval130_ok, rfl, by change 20750151 ≤ W; omega, by change W ≤ 20750391; omega⟩
          · by_cases h20750511 : W ≤ 20750511
            · exact ⟨interval131, interval131_ok, rfl, by change 20750392 ≤ W; omega, by change W ≤ 20750511; omega⟩
            · exact ⟨interval132, interval132_ok, rfl, by change 20750512 ≤ W; omega, by change W ≤ 20750571; omega⟩
      · by_cases h20750624 : W ≤ 20750624
        · by_cases h20750601 : W ≤ 20750601
          · exact ⟨interval133, interval133_ok, rfl, by change 20750572 ≤ W; omega, by change W ≤ 20750601; omega⟩
          · by_cases h20750616 : W ≤ 20750616
            · exact ⟨interval134, interval134_ok, rfl, by change 20750602 ≤ W; omega, by change W ≤ 20750616; omega⟩
            · exact ⟨interval135, interval135_ok, rfl, by change 20750617 ≤ W; omega, by change W ≤ 20750624; omega⟩
        · by_cases h20750628 : W ≤ 20750628
          · exact ⟨interval136, interval136_ok, rfl, by change 20750625 ≤ W; omega, by change W ≤ 20750628; omega⟩
          · by_cases h20750630 : W ≤ 20750630
            · exact ⟨interval137, interval137_ok, rfl, by change 20750629 ≤ W; omega, by change W ≤ 20750630; omega⟩
            · exact ⟨interval138, interval138_ok, rfl, by change 20750631 ≤ W; omega, by change W ≤ 20750631; omega⟩
  · by_cases h20749219 : W ≤ 20749219
    · by_cases h18595823 : W ≤ 18595823
      · by_cases h15499247 : W ≤ 15499247
        · by_cases h14467055 : W ≤ 14467055
          · exact ⟨interval139, interval139_ok, rfl, by change 13631472 ≤ W; omega, by change W ≤ 14467055; omega⟩
          · exact ⟨interval140, interval140_ok, rfl, by change 14467056 ≤ W; omega, by change W ≤ 15499247; omega⟩
        · by_cases h16531439 : W ≤ 16531439
          · exact ⟨interval141, interval141_ok, rfl, by change 15499248 ≤ W; omega, by change W ≤ 16531439; omega⟩
          · by_cases h17563631 : W ≤ 17563631
            · exact ⟨interval142, interval142_ok, rfl, by change 16531440 ≤ W; omega, by change W ≤ 17563631; omega⟩
            · exact ⟨interval143, interval143_ok, rfl, by change 17563632 ≤ W; omega, by change W ≤ 18595823; omega⟩
      · by_cases h20739328 : W ≤ 20739328
        · by_cases h19628015 : W ≤ 19628015
          · exact ⟨interval144, interval144_ok, rfl, by change 18595824 ≤ W; omega, by change W ≤ 19628015; omega⟩
          · by_cases h20660207 : W ≤ 20660207
            · exact ⟨interval145, interval145_ok, rfl, by change 19628016 ≤ W; omega, by change W ≤ 20660207; omega⟩
            · exact ⟨interval146, interval146_ok, rfl, by change 20660208 ≤ W; omega, by change W ≤ 20739328; omega⟩
        · by_cases h20744980 : W ≤ 20744980
          · exact ⟨interval147, interval147_ok, rfl, by change 20739329 ≤ W; omega, by change W ≤ 20744980; omega⟩
          · by_cases h20747806 : W ≤ 20747806
            · exact ⟨interval148, interval148_ok, rfl, by change 20744981 ≤ W; omega, by change W ≤ 20747806; omega⟩
            · exact ⟨interval149, interval149_ok, rfl, by change 20747807 ≤ W; omega, by change W ≤ 20749219; omega⟩
    · by_cases h20750587 : W ≤ 20750587
      · by_cases h20750278 : W ≤ 20750278
        · by_cases h20749925 : W ≤ 20749925
          · exact ⟨interval150, interval150_ok, rfl, by change 20749220 ≤ W; omega, by change W ≤ 20749925; omega⟩
          · exact ⟨interval151, interval151_ok, rfl, by change 20749926 ≤ W; omega, by change W ≤ 20750278; omega⟩
        · by_cases h20750455 : W ≤ 20750455
          · exact ⟨interval152, interval152_ok, rfl, by change 20750279 ≤ W; omega, by change W ≤ 20750455; omega⟩
          · by_cases h20750543 : W ≤ 20750543
            · exact ⟨interval153, interval153_ok, rfl, by change 20750456 ≤ W; omega, by change W ≤ 20750543; omega⟩
            · exact ⟨interval154, interval154_ok, rfl, by change 20750544 ≤ W; omega, by change W ≤ 20750587; omega⟩
      · by_cases h20750626 : W ≤ 20750626
        · by_cases h20750609 : W ≤ 20750609
          · exact ⟨interval155, interval155_ok, rfl, by change 20750588 ≤ W; omega, by change W ≤ 20750609; omega⟩
          · by_cases h20750620 : W ≤ 20750620
            · exact ⟨interval156, interval156_ok, rfl, by change 20750610 ≤ W; omega, by change W ≤ 20750620; omega⟩
            · exact ⟨interval157, interval157_ok, rfl, by change 20750621 ≤ W; omega, by change W ≤ 20750626; omega⟩
        · by_cases h20750629 : W ≤ 20750629
          · exact ⟨interval158, interval158_ok, rfl, by change 20750627 ≤ W; omega, by change W ≤ 20750629; omega⟩
          · by_cases h20750630 : W ≤ 20750630
            · exact ⟨interval159, interval159_ok, rfl, by change 20750630 ≤ W; omega, by change W ≤ 20750630; omega⟩
            · exact ⟨interval160, interval160_ok, rfl, by change 20750631 ≤ W; omega, by change W ≤ 20750631; omega⟩
  · by_cases h20749759 : W ≤ 20749759
    · by_cases h19857389 : W ≤ 19857389
      · by_cases h17793005 : W ≤ 17793005
        · by_cases h16760813 : W ≤ 16760813
          · exact ⟨interval161, interval161_ok, rfl, by change 15728622 ≤ W; omega, by change W ≤ 16760813; omega⟩
          · exact ⟨interval162, interval162_ok, rfl, by change 16760814 ≤ W; omega, by change W ≤ 17793005; omega⟩
        · by_cases h18825197 : W ≤ 18825197
          · exact ⟨interval163, interval163_ok, rfl, by change 17793006 ≤ W; omega, by change W ≤ 18825197; omega⟩
          · exact ⟨interval164, interval164_ok, rfl, by change 18825198 ≤ W; omega, by change W ≤ 19857389; omega⟩
      · by_cases h20743653 : W ≤ 20743653
        · by_cases h20736675 : W ≤ 20736675
          · exact ⟨interval165, interval165_ok, rfl, by change 19857390 ≤ W; omega, by change W ≤ 20736675; omega⟩
          · exact ⟨interval166, interval166_ok, rfl, by change 20736676 ≤ W; omega, by change W ≤ 20743653; omega⟩
        · by_cases h20747142 : W ≤ 20747142
          · exact ⟨interval167, interval167_ok, rfl, by change 20743654 ≤ W; omega, by change W ≤ 20747142; omega⟩
          · by_cases h20748887 : W ≤ 20748887
            · exact ⟨interval168, interval168_ok, rfl, by change 20747143 ≤ W; omega, by change W ≤ 20748887; omega⟩
            · exact ⟨interval169, interval169_ok, rfl, by change 20748888 ≤ W; omega, by change W ≤ 20749759; omega⟩
    · by_cases h20750604 : W ≤ 20750604
      · by_cases h20750413 : W ≤ 20750413
        · by_cases h20750195 : W ≤ 20750195
          · exact ⟨interval170, interval170_ok, rfl, by change 20749760 ≤ W; omega, by change W ≤ 20750195; omega⟩
          · exact ⟨interval171, interval171_ok, rfl, by change 20750196 ≤ W; omega, by change W ≤ 20750413; omega⟩
        · by_cases h20750522 : W ≤ 20750522
          · exact ⟨interval172, interval172_ok, rfl, by change 20750414 ≤ W; omega, by change W ≤ 20750522; omega⟩
          · by_cases h20750577 : W ≤ 20750577
            · exact ⟨interval173, interval173_ok, rfl, by change 20750523 ≤ W; omega, by change W ≤ 20750577; omega⟩
            · exact ⟨interval174, interval174_ok, rfl, by change 20750578 ≤ W; omega, by change W ≤ 20750604; omega⟩
      · by_cases h20750625 : W ≤ 20750625
        · by_cases h20750618 : W ≤ 20750618
          · exact ⟨interval175, interval175_ok, rfl, by change 20750605 ≤ W; omega, by change W ≤ 20750618; omega⟩
          · exact ⟨interval176, interval176_ok, rfl, by change 20750619 ≤ W; omega, by change W ≤ 20750625; omega⟩
        · by_cases h20750628 : W ≤ 20750628
          · exact ⟨interval177, interval177_ok, rfl, by change 20750626 ≤ W; omega, by change W ≤ 20750628; omega⟩
          · by_cases h20750630 : W ≤ 20750630
            · exact ⟨interval178, interval178_ok, rfl, by change 20750629 ≤ W; omega, by change W ≤ 20750630; omega⟩
            · exact ⟨interval179, interval179_ok, rfl, by change 20750631 ≤ W; omega, by change W ≤ 20750631; omega⟩
  · by_cases h20750211 : W ≤ 20750211
    · by_cases h20743909 : W ≤ 20743909
      · by_cases h19890155 : W ≤ 19890155
        · by_cases h18857963 : W ≤ 18857963
          · exact ⟨interval180, interval180_ok, rfl, by change 17825772 ≤ W; omega, by change W ≤ 18857963; omega⟩
          · exact ⟨interval181, interval181_ok, rfl, by change 18857964 ≤ W; omega, by change W ≤ 19890155; omega⟩
        · by_cases h20737187 : W ≤ 20737187
          · exact ⟨interval182, interval182_ok, rfl, by change 19890156 ≤ W; omega, by change W ≤ 20737187; omega⟩
          · exact ⟨interval183, interval183_ok, rfl, by change 20737188 ≤ W; omega, by change W ≤ 20743909; omega⟩
      · by_cases h20748951 : W ≤ 20748951
        · by_cases h20747270 : W ≤ 20747270
          · exact ⟨interval184, interval184_ok, rfl, by change 20743910 ≤ W; omega, by change W ≤ 20747270; omega⟩
          · exact ⟨interval185, interval185_ok, rfl, by change 20747271 ≤ W; omega, by change W ≤ 20748951; omega⟩
        · by_cases h20749791 : W ≤ 20749791
          · exact ⟨interval186, interval186_ok, rfl, by change 20748952 ≤ W; omega, by change W ≤ 20749791; omega⟩
          · exact ⟨interval187, interval187_ok, rfl, by change 20749792 ≤ W; omega, by change W ≤ 20750211; omega⟩
    · by_cases h20750605 : W ≤ 20750605
      · by_cases h20750526 : W ≤ 20750526
        · by_cases h20750421 : W ≤ 20750421
          · exact ⟨interval188, interval188_ok, rfl, by change 20750212 ≤ W; omega, by change W ≤ 20750421; omega⟩
          · exact ⟨interval189, interval189_ok, rfl, by change 20750422 ≤ W; omega, by change W ≤ 20750526; omega⟩
        · by_cases h20750579 : W ≤ 20750579
          · exact ⟨interval190, interval190_ok, rfl, by change 20750527 ≤ W; omega, by change W ≤ 20750579; omega⟩
          · exact ⟨interval191, interval191_ok, rfl, by change 20750580 ≤ W; omega, by change W ≤ 20750605; omega⟩
      · by_cases h20750625 : W ≤ 20750625
        · by_cases h20750618 : W ≤ 20750618
          · exact ⟨interval192, interval192_ok, rfl, by change 20750606 ≤ W; omega, by change W ≤ 20750618; omega⟩
          · exact ⟨interval193, interval193_ok, rfl, by change 20750619 ≤ W; omega, by change W ≤ 20750625; omega⟩
        · by_cases h20750628 : W ≤ 20750628
          · exact ⟨interval194, interval194_ok, rfl, by change 20750626 ≤ W; omega, by change W ≤ 20750628; omega⟩
          · by_cases h20750630 : W ≤ 20750630
            · exact ⟨interval195, interval195_ok, rfl, by change 20750629 ≤ W; omega, by change W ≤ 20750630; omega⟩
            · exact ⟨interval196, interval196_ok, rfl, by change 20750631 ≤ W; omega, by change W ≤ 20750631; omega⟩
  · by_cases h20750429 : W ≤ 20750429
    · by_cases h20747398 : W ≤ 20747398
      · by_cases h20737699 : W ≤ 20737699
        · exact ⟨interval197, interval197_ok, rfl, by change 19922922 ≤ W; omega, by change W ≤ 20737699; omega⟩
        · by_cases h20744165 : W ≤ 20744165
          · exact ⟨interval198, interval198_ok, rfl, by change 20737700 ≤ W; omega, by change W ≤ 20744165; omega⟩
          · exact ⟨interval199, interval199_ok, rfl, by change 20744166 ≤ W; omega, by change W ≤ 20747398; omega⟩
      · by_cases h20749823 : W ≤ 20749823
        · by_cases h20749015 : W ≤ 20749015
          · exact ⟨interval200, interval200_ok, rfl, by change 20747399 ≤ W; omega, by change W ≤ 20749015; omega⟩
          · exact ⟨interval201, interval201_ok, rfl, by change 20749016 ≤ W; omega, by change W ≤ 20749823; omega⟩
        · by_cases h20750227 : W ≤ 20750227
          · exact ⟨interval202, interval202_ok, rfl, by change 20749824 ≤ W; omega, by change W ≤ 20750227; omega⟩
          · exact ⟨interval203, interval203_ok, rfl, by change 20750228 ≤ W; omega, by change W ≤ 20750429; omega⟩
    · by_cases h20750619 : W ≤ 20750619
      · by_cases h20750581 : W ≤ 20750581
        · by_cases h20750530 : W ≤ 20750530
          · exact ⟨interval204, interval204_ok, rfl, by change 20750430 ≤ W; omega, by change W ≤ 20750530; omega⟩
          · exact ⟨interval205, interval205_ok, rfl, by change 20750531 ≤ W; omega, by change W ≤ 20750581; omega⟩
        · by_cases h20750606 : W ≤ 20750606
          · exact ⟨interval206, interval206_ok, rfl, by change 20750582 ≤ W; omega, by change W ≤ 20750606; omega⟩
          · exact ⟨interval207, interval207_ok, rfl, by change 20750607 ≤ W; omega, by change W ≤ 20750619; omega⟩
      · by_cases h20750628 : W ≤ 20750628
        · by_cases h20750625 : W ≤ 20750625
          · exact ⟨interval208, interval208_ok, rfl, by change 20750620 ≤ W; omega, by change W ≤ 20750625; omega⟩
          · exact ⟨interval209, interval209_ok, rfl, by change 20750626 ≤ W; omega, by change W ≤ 20750628; omega⟩
        · by_cases h20750630 : W ≤ 20750630
          · exact ⟨interval210, interval210_ok, rfl, by change 20750629 ≤ W; omega, by change W ≤ 20750630; omega⟩
          · exact ⟨interval211, interval211_ok, rfl, by change 20750631 ≤ W; omega, by change W ≤ 20750631; omega⟩

theorem quotient_surplus {ι : Type*} [Fintype ι] (t : Ticket) {lower upper W : ℕ} {k : ι → ℕ}
    (ht : t.valid upper = true) (hlo : lower ≤ W) (hN : Fintype.card ι = N)
    (h : (↑(∑ i, t.orderCost (k i)) : ℤ) < t.base lower) :
    let V := varsKerDExact wY t.weight t.s - varsKerDExact wY (t.weight-W) (t.s-3)
    N * rankKerD t.m t.s * (t.height+1) + V * (t.weight/wY) <
      V * (t.height+1) + (∑ i : ι, rankKerD (t.m - min (k i) t.m) (t.s-3))*(t.height-192+1) := by
  classical
  dsimp only
  unfold Ticket.valid at ht
  obtain ⟨_,_,hH,hwidth,_⟩ := of_decide_eq_true ht
  let R := rankKerD t.m t.s
  let V := varsKerDExact wY t.weight t.s - varsKerDExact wY (t.weight-W) (t.s-3)
  let U := ∑ i : ι, rankKerD (t.m - min (k i) t.m) (t.s-3)
  let cost := t.height - 192 + 1
  have hcost : t.height - 191 = cost := by dsimp [cost]; omega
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
  have hbase : t.base lower ≤ (V : ℤ)*↑(t.height+1-t.weight/wY) - N*(R : ℤ)*192 := by
    unfold Ticket.base
    rw [← fmR_eq]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hV) (by positivity)) _
  rw [hsum] at h
  have he : (↑(t.height+1-t.weight/wY) : ℤ) = (t.height : ℤ)+1-(t.weight/wY : ℕ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast <;> rfl
  rw [he] at hbase
  have hd : (cost : ℤ)+192 = (t.height : ℤ)+1 := by
    change (↑(t.height - 192) : ℤ) + 1 + 192 = (t.height : ℤ) + 1
    rw [Nat.cast_sub hH]
    ring
  have hbase' : t.base lower ≤ (V : ℤ)*((cost : ℤ)+192-(t.weight/wY : ℕ)) - N*(R : ℤ)*192 := by
    rw [hd]
    exact hbase
  change N*R*(t.height+1)+V*(t.weight/wY) < V*(t.height+1)+U*cost
  have hfin : (N : ℤ)*(R : ℤ)*((t.height:ℤ)+1)+(V : ℤ)*(t.weight/wY : ℕ) <
      (V : ℤ)*((t.height:ℤ)+1)+(U : ℤ)*(cost : ℤ) := by
    let common : ℤ := (N : ℤ)*(R : ℤ)*192 + (V : ℤ)*(t.weight/wY : ℕ) + (U : ℤ)*(cost : ℤ)
    have hs : (cost : ℤ)*(N*(R : ℤ)-(U : ℤ))+common <
        (V : ℤ)*((cost : ℤ)+192-(t.weight/wY : ℕ)) - N*(R : ℤ)*192+common :=
      add_lt_add_of_lt_of_le (lt_of_lt_of_le h hbase') le_rfl
    rw [← hd]
    convert hs using 1 <;> dsimp [common] <;> ring
  exact_mod_cast hfin


end ProximityPrize.SubmissionBinaryLower.B6409CubicCase
