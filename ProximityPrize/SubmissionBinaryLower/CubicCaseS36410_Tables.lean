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

abbrev A : ℕ := 1479542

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

abbrev quotCap : ℕ := 4_999_900_000_000_000

structure Ticket where
  m : ℕ
  s : ℕ
  height : ℕ
  multiplier : ℕ

def Ticket.weight (t : Ticket) : ℕ := 2 * A * t.m - 1

def Ticket.degree (t : Ticket) (upper : ℕ) : ℕ :=
  (3 * t.weight + t.s * (upper - 3 * (wY - 1))) / wY

def Ticket.resultantHeight (t : Ticket) : ℕ := 3 * t.height + t.s * 305

def Ticket.columns (t : Ticket) (lower : ℕ) : ℕ :=
  fmE wY t.weight t.s - fmE wY (t.weight - lower) (t.s - 3)

def Ticket.orderCost (t : Ticket) (k : ℕ) : ℕ :=
  (t.height - 304) * (fmR t.m t.s - fmR (t.m-k) (t.s-3))

def Ticket.base (t : Ticket) (lower : ℕ) : ℤ :=
  (t.columns lower : ℤ) * (t.height + 1 - (t.weight/wY) : ℕ) - N * fmR t.m t.s * 305

def Ticket.valid (upper : ℕ) (t : Ticket) : Bool :=
  decide (0 < t.m ∧ 3 ≤ t.s ∧ 305 ≤ t.height ∧ t.weight / wY ≤ t.height ∧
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

def interval0 : Interval := ⟨0, 3145722, 4177913, 0, 0, 21217668947, -31110754550, [⟨21, 17, 842273, 50⟩]⟩
theorem interval0_ok : interval0.valid := by decide +kernel
def interval1 : Interval := ⟨0, 4177914, 5210105, 0, 0, 20114935111, -32677730800, [⟨23, 17, 716136, 50⟩]⟩
theorem interval1_ok : interval1.valid := by decide +kernel
def interval2 : Interval := ⟨0, 5210106, 6242297, 0, 0, 18465676715, -35618898985, [⟨25, 17, 625198, 50⟩]⟩
theorem interval2_ok : interval2.valid := by decide +kernel
def interval3 : Interval := ⟨0, 6242298, 7274489, 0, 0, 18233148755, -39854543245, [⟨28, 17, 538153, 50⟩]⟩
theorem interval3_ok : interval3.valid := by decide +kernel
def interval4 : Interval := ⟨0, 7274490, 8306681, 0, 0, 17320250788, -45559451224, [⟨31, 17, 470961, 50⟩]⟩
theorem interval4_ok : interval4.valid := by decide +kernel
def interval5 : Interval := ⟨0, 8306682, 9338873, 0, 0, 18305460451, -61572395098, [⟨39, 17, 378514, 50⟩]⟩
theorem interval5_ok : interval5.valid := by decide +kernel
def interval6 : Interval := ⟨0, 9338874, 10371065, 0, 0, 7717438188, -68596685436, [⟨32, 17, 419728, 50⟩]⟩
theorem interval6_ok : interval6.valid := by decide +kernel
def interval7 : Interval := ⟨0, 10371066, 11403257, 0, 0, 6480871521, -51569901937, [⟨26, 17, 461574, 50⟩]⟩
theorem interval7_ok : interval7.valid := by decide +kernel
def interval8 : Interval := ⟨0, 11403258, 12435449, 0, 0, 5812027130, -44720051110, [⟨24, 17, 461574, 50⟩]⟩
theorem interval8_ok : interval8.valid := by decide +kernel
def interval9 : Interval := ⟨0, 12435450, 13467641, 0, 0, 4920923058, -36310768626, [⟨21, 17, 472333, 50⟩]⟩
theorem interval9_ok : interval9.valid := by decide +kernel
def interval10 : Interval := ⟨0, 13467642, 14499833, 0, 0, 4139916099, -34352994005, [⟨20, 17, 461574, 50⟩]⟩
theorem interval10_ok : interval10.valid := by decide +kernel
def interval11 : Interval := ⟨0, 14499834, 15532025, 0, 0, 3720675657, -30982862265, [⟨19, 17, 451293, 50⟩]⟩
theorem interval11_ok : interval11.valid := by decide +kernel
def interval12 : Interval := ⟨0, 15532026, 16564217, 0, 0, 3319698855, -27891886625, [⟨18, 17, 441458, 50⟩]⟩
theorem interval12_ok : interval12.valid := by decide +kernel
def interval13 : Interval := ⟨0, 16564218, 17596409, 0, 0, 3172630213, -26656217435, [⟨18, 17, 421914, 50⟩]⟩
theorem interval13_ok : interval13.valid := by decide +kernel
def interval14 : Interval := ⟨0, 17596410, 18628601, 0, 0, 2755382096, -27503125628, [⟨18, 17, 404021, 50⟩]⟩
theorem interval14_ok : interval14.valid := by decide +kernel
def interval15 : Interval := ⟨0, 18628602, 19660793, 0, 0, 2643158620, -26382946260, [⟨18, 17, 387578, 50⟩]⟩
theorem interval15_ok : interval15.valid := by decide +kernel
def interval16 : Interval := ⟨0, 19660794, 20692985, 0, 0, 2545540675, -25408554175, [⟨18, 17, 373275, 50⟩]⟩
theorem interval16_ok : interval16.valid := by decide +kernel
def interval17 : Interval := ⟨0, 20692986, 20713587, 0, 0, 2539677969, -25350035017, [⟨18, 17, 372416, 50⟩]⟩
theorem interval17_ok : interval17.valid := by decide +kernel
def interval18 : Interval := ⟨1, 5242872, 6275063, 0, 0, 18394815588, -53877028800, [⟨25, 17, 622800, 50⟩]⟩
theorem interval18_ok : interval18.valid := by decide +kernel
def interval19 : Interval := ⟨1, 6275064, 7307255, 0, 0, 18172840431, -57895560000, [⟨28, 17, 536374, 50⟩]⟩
theorem interval19_ok : interval19.valid := by decide +kernel
def interval20 : Interval := ⟨1, 7307256, 8339447, 0, 0, 17543668069, -65243739931, [⟨32, 17, 458960, 50⟩]⟩
theorem interval20_ok : interval20.valid := by decide +kernel
def interval21 : Interval := ⟨1, 8339448, 9371639, 0, 0, 18262723026, -79691366174, [⟨39, 17, 377631, 50⟩]⟩
theorem interval21_ok : interval21.valid := by decide +kernel
def interval22 : Interval := ⟨1, 9371640, 10403831, 0, 0, 5825903965, -53604626320, [⟨24, 7, 651241, 50⟩]⟩
theorem interval22_ok : interval22.valid := by decide +kernel
def interval23 : Interval := ⟨1, 10403832, 11436023, 0, 0, 590019296, -27206402208, [⟨12, 3, 1311456, 50⟩]⟩
theorem interval23_ok : interval23.valid := by decide +kernel
def interval24 : Interval := ⟨1, 11436024, 12468215, 0, 0, 221602649, -22086366653, [⟨10, 3, 1477653, 50⟩]⟩
theorem interval24_ok : interval24.valid := by decide +kernel
def interval25 : Interval := ⟨1, 12468216, 13500407, 0, 0, 5525139052, -70933227144, [⟨30, 14, 415726, 50⟩]⟩
theorem interval25_ok : interval25.valid := by decide +kernel
def interval26 : Interval := ⟨1, 13500408, 14532599, 0, 0, 5669296631, -65060583207, [⟨29, 16, 388610, 50⟩]⟩
theorem interval26_ok : interval26.valid := by decide +kernel
def interval27 : Interval := ⟨1, 14532600, 15564791, 0, 0, 4782228612, -50067098564, [⟨24, 17, 403016, 50⟩]⟩
theorem interval27_ok : interval27.valid := by decide +kernel
def interval28 : Interval := ⟨1, 15564792, 16596983, 0, 0, 3469256905, -40390287675, [⟨20, 17, 420818, 50⟩]⟩
theorem interval28_ok : interval28.valid := by decide +kernel
def interval29 : Interval := ⟨1, 16596984, 17629175, 0, 0, 3099901088, -36590939810, [⟨19, 17, 412249, 50⟩]⟩
theorem interval29_ok : interval29.valid := by decide +kernel
def interval30 : Interval := ⟨1, 17629176, 18661367, 0, 0, 4163532634, -44741311530, [⟨24, 20, 325578, 50⟩]⟩
theorem interval30_ok : interval30.valid := by decide +kernel
def interval31 : Interval := ⟨1, 18661368, 19693559, 0, 0, 2643158620, -31669263500, [⟨18, 17, 387578, 50⟩]⟩
theorem interval31_ok : interval31.valid := by decide +kernel
def interval32 : Interval := ⟨1, 19693560, 20713587, 0, 0, 2288501027, -32187602411, [⟨18, 17, 372416, 50⟩]⟩
theorem interval32_ok : interval32.valid := by decide +kernel
def interval33 : Interval := ⟨2, 7340022, 8372213, 0, 0, 17543668069, -82787408000, [⟨32, 17, 458960, 50⟩]⟩
theorem interval33_ok : interval33.valid := by decide +kernel
def interval34 : Interval := ⟨2, 8372214, 9404405, 0, 0, 18262723251, -97954089200, [⟨39, 17, 377631, 50⟩]⟩
theorem interval34_ok : interval34.valid := by decide +kernel
def interval35 : Interval := ⟨2, 9404406, 10436597, 0, 0, 4378343148, -48781580452, [⟨20, 6, 775230, 50⟩]⟩
theorem interval35_ok : interval35.valid := by decide +kernel
def interval36 : Interval := ⟨2, 10436598, 11468789, 0, 0, 590019296, -27796421504, [⟨12, 3, 1311456, 50⟩]⟩
theorem interval36_ok : interval36.valid := by decide +kernel
def interval37 : Interval := ⟨2, 11468790, 11984885, 0, 0, 546131703, -30340598194, [⟨13, 3, 1213928, 50⟩]⟩
theorem interval37_ok : interval37.valid := by decide +kernel
def interval38 : Interval := ⟨2, 11984886, 12500981, 0, 0, 542099246, -30116573208, [⟨13, 3, 1204967, 50⟩]⟩
theorem interval38_ok : interval38.valid := by decide +kernel
def interval39 : Interval := ⟨2, 12500982, 13017077, 0, 0, 560913996, -32532952008, [⟨14, 3, 1122130, 50⟩]⟩
theorem interval39_ok : interval39.valid := by decide +kernel
def interval40 : Interval := ⟨2, 13017078, 13275125, 0, 0, 557083002, -32310753996, [⟨14, 3, 1114468, 50⟩]⟩
theorem interval40_ok : interval40.valid := by decide +kernel
def interval41 : Interval := ⟨2, 13275126, 13533173, 0, 0, 553303996, -32091572008, [⟨14, 3, 1106910, 50⟩]⟩
theorem interval41_ok : interval41.valid := by decide +kernel
def interval42 : Interval := ⟨2, 13533174, 14049269, 0, 0, 178214878, -21849112266, [⟨10, 3, 1426021, 50⟩]⟩
theorem interval42_ok : interval42.valid := by decide +kernel
def interval43 : Interval := ⟨2, 14049270, 14565365, 0, 0, 175153999, -21473849003, [⟨10, 3, 1401534, 50⟩]⟩
theorem interval43_ok : interval43.valid := by decide +kernel
def interval44 : Interval := ⟨2, 14565366, 15597557, 0, 0, 147735099, -18392994453, [⟨9, 3, 1477653, 50⟩]⟩
theorem interval44_ok : interval44.valid := by decide +kernel
def interval45 : Interval := ⟨2, 15597558, 16629749, 0, 0, 275494198, -15634271956, [⟨8, 4, 1377773, 50⟩]⟩
theorem interval45_ok : interval45.valid := by decide +kernel
def interval46 : Interval := ⟨2, 16629750, 17661941, 0, 0, 2589907598, -40771624356, [⟨18, 12, 513155, 50⟩]⟩
theorem interval46_ok : interval46.valid := by decide +kernel
def interval47 : Interval := ⟨2, 17661942, 18694133, 0, 0, 2694817078, -42396199110, [⟨19, 17, 395147, 50⟩]⟩
theorem interval47_ok : interval47.valid := by decide +kernel
def interval48 : Interval := ⟨2, 18694134, 19726325, 0, 0, 2587357419, -40705579905, [⟨19, 17, 379402, 50⟩]⟩
theorem interval48_ok : interval48.valid := by decide +kernel
def interval49 : Interval := ⟨2, 19726326, 20713587, 0, 0, 4790621415, -60692049675, [⟨29, 27, 231733, 50⟩]⟩
theorem interval49_ok : interval49.valid := by decide +kernel
def interval50 : Interval := ⟨3, 9437172, 10469363, 0, 0, 4378343148, -53159923600, [⟨20, 6, 775230, 50⟩]⟩
theorem interval50_ok : interval50.valid := by decide +kernel
def interval51 : Interval := ⟨3, 10469364, 11501555, 0, 0, 590019296, -28386440800, [⟨12, 3, 1311456, 50⟩]⟩
theorem interval51_ok : interval51.valid := by decide +kernel
def interval52 : Interval := ⟨3, 11501556, 12017651, 0, 0, 546131709, -30886729891, [⟨13, 3, 1213928, 50⟩]⟩
theorem interval52_ok : interval52.valid := by decide +kernel
def interval53 : Interval := ⟨3, 12017652, 12533747, 0, 0, 542099253, -30658672447, [⟨13, 3, 1204967, 50⟩]⟩
theorem interval53_ok : interval53.valid := by decide +kernel
def interval54 : Interval := ⟨3, 12533748, 13049843, 0, 0, 560914002, -33093865998, [⟨14, 3, 1122130, 50⟩]⟩
theorem interval54_ok : interval54.valid := by decide +kernel
def interval55 : Interval := ⟨3, 13049844, 13307891, 0, 0, 557083002, -32867836998, [⟨14, 3, 1114468, 50⟩]⟩
theorem interval55_ok : interval55.valid := by decide +kernel
def interval56 : Interval := ⟨3, 13307892, 13565939, 0, 0, 553303996, -32644876004, [⟨14, 3, 1106910, 50⟩]⟩
theorem interval56_ok : interval56.valid := by decide +kernel
def interval57 : Interval := ⟨3, 13565940, 13774835, 0, 0, 468042002, -29896130046, [⟨13, 3, 1170407, 50⟩]⟩
theorem interval57_ok : interval57.valid := by decide +kernel
def interval58 : Interval := ⟨3, 13774836, 13983731, 0, 0, 464708796, -29683221908, [⟨13, 3, 1162074, 50⟩]⟩
theorem interval58_ok : interval58.valid := by decide +kernel
def interval59 : Interval := ⟨3, 13983732, 14192627, 0, 0, 464708802, -29683221896, [⟨13, 3, 1162074, 50⟩]⟩
theorem interval59_ok : interval59.valid := by decide +kernel
def interval60 : Interval := ⟨3, 14192628, 14401523, 0, 0, 461423196, -29473354208, [⟨13, 3, 1153860, 50⟩]⟩
theorem interval60_ok : interval60.valid := by decide +kernel
def interval61 : Interval := ⟨3, 14401524, 14530547, 0, 0, 180397104, -13619965542, [⟨7, 3, 1804273, 50⟩]⟩
theorem interval61_ok : interval61.valid := by decide +kernel
def interval62 : Interval := ⟨3, 14530548, 14659571, 0, 0, 178424901, -13471064448, [⟨7, 3, 1784551, 50⟩]⟩
theorem interval62_ok : interval62.valid := by decide +kernel
def interval63 : Interval := ⟨3, 14659572, 14788595, 0, 0, 178424901, -13471064448, [⟨7, 3, 1784551, 50⟩]⟩
theorem interval63_ok : interval63.valid := by decide +kernel
def interval64 : Interval := ⟨3, 14788596, 14917619, 0, 0, 243661350, -15919208200, [⟨8, 3, 1624713, 50⟩]⟩
theorem interval64_ok : interval64.valid := by decide +kernel
def interval65 : Interval := ⟨3, 14917620, 15046643, 730984050, 81220450, 81220450, -16406530900, [⟨8, 3, 1624713, 50⟩]⟩
theorem interval65_ok : interval65.valid := by decide +kernel
def interval66 : Interval := ⟨3, 15046644, 15175667, 723779550, 80419950, 80419950, -16244829900, [⟨8, 3, 1608703, 50⟩]⟩
theorem interval66_ok : interval66.valid := by decide +kernel
def interval67 : Interval := ⟨3, 15175668, 15304691, 723779550, 80419950, 80419950, -16244829900, [⟨8, 3, 1608703, 50⟩]⟩
theorem interval67_ok : interval67.valid := by decide +kernel
def interval68 : Interval := ⟨3, 15304692, 15433715, 589297950, 65477550, 43651700, -13575678700, [⟨7, 3, 1746372, 50⟩]⟩
theorem interval68_ok : interval68.valid := by decide +kernel
def interval69 : Interval := ⟨3, 15433716, 15562739, 589297950, 65477550, 43651700, -13575678700, [⟨7, 3, 1746372, 50⟩]⟩
theorem interval69_ok : interval69.valid := by decide +kernel
def interval70 : Interval := ⟨3, 15562740, 15691763, 583059938, 64784438, 43189625, -13431973375, [⟨7, 3, 1727889, 50⟩]⟩
theorem interval70_ok : interval70.valid := by decide +kernel
def interval71 : Interval := ⟨3, 15691764, 15820787, 583059938, 64784438, 43189625, -13431973375, [⟨7, 3, 1727889, 50⟩]⟩
theorem interval71_ok : interval71.valid := by decide +kernel
def interval72 : Interval := ⟨3, 15820788, 15949811, 583059938, 64784438, 43189625, -13431973375, [⟨7, 3, 1727889, 50⟩]⟩
theorem interval72_ok : interval72.valid := by decide +kernel
def interval73 : Interval := ⟨3, 15949812, 16078835, 576952538, 64105838, 42737225, -13291276975, [⟨7, 3, 1709793, 50⟩]⟩
theorem interval73_ok : interval73.valid := by decide +kernel
def interval74 : Interval := ⟨3, 16078836, 16207859, 0, 0, 42737225, -13291276975, [⟨7, 3, 1709793, 50⟩]⟩
theorem interval74_ok : interval74.valid := by decide +kernel
def interval75 : Interval := ⟨3, 16207860, 16465907, 0, 0, 42294175, -13153488425, [⟨7, 3, 1692071, 50⟩]⟩
theorem interval75_ok : interval75.valid := by decide +kernel
def interval76 : Interval := ⟨3, 16465908, 17498099, 0, 0, 0, -10856636700, [⟨6, 4, 1562410, 50⟩]⟩
theorem interval76_ok : interval76.valid := by decide +kernel
def interval77 : Interval := ⟨3, 17498100, 18530291, 0, 0, 0, -10456205500, [⟨6, 4, 1504794, 50⟩]⟩
theorem interval77_ok : interval77.valid := by decide +kernel
def interval78 : Interval := ⟨3, 18530292, 19562483, 0, 0, 89672324, -12882902028, [⟨7, 5, 1195933, 50⟩]⟩
theorem interval78_ok : interval78.valid := by decide +kernel
def interval79 : Interval := ⟨3, 19562484, 20594675, 0, 0, 97995499, -15728244655, [⟨8, 6, 980257, 50⟩]⟩
theorem interval79_ok : interval79.valid := by decide +kernel
def interval80 : Interval := ⟨3, 20594676, 20713587, 0, 0, 2247093104, -45453086330, [⟨19, 17, 365683, 50⟩]⟩
theorem interval80_ok : interval80.valid := by decide +kernel
def interval81 : Interval := ⟨4, 11534322, 12050417, 0, 0, 546131709, -31432861600, [⟨13, 3, 1213928, 50⟩]⟩
theorem interval81_ok : interval81.valid := by decide +kernel
def interval82 : Interval := ⟨4, 12050418, 12566513, 0, 0, 538125746, -30972074700, [⟨13, 3, 1196137, 50⟩]⟩
theorem interval82_ok : interval82.valid := by decide +kernel
def interval83 : Interval := ⟨4, 12566514, 13082609, 0, 0, 581043645, -36341570400, [⟨15, 3, 1056745, 50⟩]⟩
theorem interval83_ok : interval83.valid := by decide +kernel
def interval84 : Interval := ⟨4, 13082610, 13340657, 0, 0, 577305302, -36107753600, [⟨15, 3, 1049948, 50⟩]⟩
theorem interval84_ok : interval84.valid := by decide +kernel
def interval85 : Interval := ⟨4, 13340658, 13598705, 0, 0, 577305302, -36107753600, [⟨15, 3, 1049948, 50⟩]⟩
theorem interval85_ok : interval85.valid := by decide +kernel
def interval86 : Interval := ⟨4, 13598706, 13807601, 0, 0, 494618396, -33029456604, [⟨14, 3, 1099454, 50⟩]⟩
theorem interval86_ok : interval86.valid := by decide +kernel
def interval87 : Interval := ⟨4, 13807602, 14016497, 0, 0, 494618396, -33029456604, [⟨14, 3, 1099454, 50⟩]⟩
theorem interval87_ok : interval87.valid := by decide +kernel
def interval88 : Interval := ⟨4, 14016498, 14225393, 0, 0, 491308196, -32808408804, [⟨14, 3, 1092098, 50⟩]⟩
theorem interval88_ok : interval88.valid := by decide +kernel
def interval89 : Interval := ⟨4, 14225394, 14434289, 0, 0, 246111150, -16325372950, [⟨8, 3, 1641045, 50⟩]⟩
theorem interval89_ok : interval89.valid := by decide +kernel
def interval90 : Interval := ⟨4, 14434290, 14563313, 0, 0, 180397104, -13800362646, [⟨7, 3, 1804273, 50⟩]⟩
theorem interval90_ok : interval90.valid := by decide +kernel
def interval91 : Interval := ⟨4, 14563314, 14692337, 0, 0, 178424901, -13649489349, [⟨7, 3, 1784551, 50⟩]⟩
theorem interval91_ok : interval91.valid := by decide +kernel
def interval92 : Interval := ⟨4, 14692338, 14821361, 0, 0, 243661350, -16162869550, [⟨8, 3, 1624713, 50⟩]⟩
theorem interval92_ok : interval92.valid := by decide +kernel
def interval93 : Interval := ⟨4, 14821362, 14950385, 0, 0, 243661350, -16162869550, [⟨8, 3, 1624713, 50⟩]⟩
theorem interval93_ok : interval93.valid := by decide +kernel
def interval94 : Interval := ⟨4, 14950386, 15014897, 397114428, 44123825, 88247651, -13678370252, [⟨7, 3, 1765255, 50⟩]⟩
theorem interval94_ok : interval94.valid := by decide +kernel
def interval95 : Interval := ⟨4, 15014898, 15079409, 397114428, 44123825, 88247651, -13678370252, [⟨7, 3, 1765255, 50⟩]⟩
theorem interval95_ok : interval95.valid := by decide +kernel
def interval96 : Interval := ⟨4, 15079410, 15143921, 397114428, 44123825, 88247651, -13678370252, [⟨7, 3, 1765255, 50⟩]⟩
theorem interval96_ok : interval96.valid := by decide +kernel
def interval97 : Interval := ⟨4, 15143922, 15208433, 397114428, 44123825, 88247651, -13678370252, [⟨7, 3, 1765255, 50⟩]⟩
theorem interval97_ok : interval97.valid := by decide +kernel
def interval98 : Interval := ⟨4, 15208434, 15272945, 397114428, 44123825, 88247651, -13678370252, [⟨7, 3, 1765255, 50⟩]⟩
theorem interval98_ok : interval98.valid := by decide +kernel
def interval99 : Interval := ⟨4, 15272946, 15337457, 392865748, 43651750, 87303500, -13532026998, [⟨7, 3, 1746372, 50⟩]⟩
theorem interval99_ok : interval99.valid := by decide +kernel
def interval100 : Interval := ⟨4, 15337458, 15401969, 392865748, 43651750, 87303500, -13532026998, [⟨7, 3, 1746372, 50⟩]⟩
theorem interval100_ok : interval100.valid := by decide +kernel
def interval101 : Interval := ⟨4, 15401970, 15466481, 392865748, 43651750, 87303500, -13532026998, [⟨7, 3, 1746372, 50⟩]⟩
theorem interval101_ok : interval101.valid := by decide +kernel
def interval102 : Interval := ⟨4, 15466482, 15530993, 392865300, 43651700, 87303400, -13532027000, [⟨7, 3, 1746372, 50⟩]⟩
theorem interval102_ok : interval102.valid := by decide +kernel
def interval103 : Interval := ⟨4, 15530994, 15595505, 392865300, 43651700, 87303400, -13532027000, [⟨7, 3, 1746372, 50⟩]⟩
theorem interval103_ok : interval103.valid := by decide +kernel
def interval104 : Interval := ⟨4, 15595506, 15660017, 388706625, 43189625, 86379250, -13388783750, [⟨7, 3, 1727889, 50⟩]⟩
theorem interval104_ok : interval104.valid := by decide +kernel
def interval105 : Interval := ⟨4, 15660018, 15724529, 388706625, 43189625, 86379250, -13388783750, [⟨7, 3, 1727889, 50⟩]⟩
theorem interval105_ok : interval105.valid := by decide +kernel
def interval106 : Interval := ⟨4, 15724530, 15789041, 388706625, 43189625, 86379250, -13388783750, [⟨7, 3, 1727889, 50⟩]⟩
theorem interval106_ok : interval106.valid := by decide +kernel
def interval107 : Interval := ⟨4, 15789042, 15853553, 388706625, 43189625, 86379250, -13388783750, [⟨7, 3, 1727889, 50⟩]⟩
theorem interval107_ok : interval107.valid := by decide +kernel
def interval108 : Interval := ⟨4, 15853554, 15918065, 388706625, 43189625, 86379250, -13388783750, [⟨7, 3, 1727889, 50⟩]⟩
theorem interval108_ok : interval108.valid := by decide +kernel
def interval109 : Interval := ⟨4, 15918066, 15982577, 388706625, 43189625, 86379250, -13388783750, [⟨7, 3, 1727889, 50⟩]⟩
theorem interval109_ok : interval109.valid := by decide +kernel
def interval110 : Interval := ⟨4, 15982578, 16047089, 738287550, 82031950, 0, -11402441050, [⟨6, 4, 1640943, 50⟩]⟩
theorem interval110_ok : interval110.valid := by decide +kernel
def interval111 : Interval := ⟨4, 16047090, 16111601, 738287550, 82031950, 0, -11402441050, [⟨6, 4, 1640943, 50⟩]⟩
theorem interval111_ok : interval111.valid := by decide +kernel
def interval112 : Interval := ⟨4, 16111602, 16240625, 738287550, 82031950, 0, -11402441050, [⟨6, 4, 1640943, 50⟩]⟩
theorem interval112_ok : interval112.valid := by decide +kernel
def interval113 : Interval := ⟨4, 16240626, 16369649, 730938150, 81215350, 0, -11288933650, [⟨6, 4, 1624611, 50⟩]⟩
theorem interval113_ok : interval113.valid := by decide +kernel
def interval114 : Interval := ⟨4, 16369650, 16498673, 0, 0, 0, -11288933650, [⟨6, 4, 1624611, 50⟩]⟩
theorem interval114_ok : interval114.valid := by decide +kernel
def interval115 : Interval := ⟨4, 16498674, 17530865, 0, 0, 0, -10856636700, [⟨6, 4, 1562410, 50⟩]⟩
theorem interval115_ok : interval115.valid := by decide +kernel
def interval116 : Interval := ⟨4, 17530866, 18563057, 0, 0, 0, -10456205500, [⟨6, 4, 1504794, 50⟩]⟩
theorem interval116_ok : interval116.valid := by decide +kernel
def interval117 : Interval := ⟨4, 18563058, 19595249, 0, 0, 0, -13331263350, [⟨7, 5, 1195933, 50⟩]⟩
theorem interval117_ok : interval117.valid := by decide +kernel
def interval118 : Interval := ⟨4, 19595250, 20627441, 0, 0, 0, -12859874800, [⟨7, 5, 1153656, 50⟩]⟩
theorem interval118_ok : interval118.valid := by decide +kernel
def interval119 : Interval := ⟨4, 20627442, 20713587, 1266328688, 97409899, 0, -16316125149, [⟨8, 6, 974401, 50⟩]⟩
theorem interval119_ok : interval119.valid := by decide +kernel
def interval120 : Interval := ⟨5, 13631472, 13836271, 0, 0, 309479202, -19729273500, [⟨9, 3, 1547698, 50⟩]⟩
theorem interval120_ok : interval120.valid := by decide +kernel
def interval121 : Interval := ⟨5, 13836272, 14041071, 0, 0, 306572198, -19543952250, [⟨9, 3, 1533163, 50⟩]⟩
theorem interval121_ok : interval121.valid := by decide +kernel
def interval122 : Interval := ⟨5, 14041072, 14245871, 0, 0, 306572202, -19543952250, [⟨9, 3, 1533163, 50⟩]⟩
theorem interval122_ok : interval122.valid := by decide +kernel
def interval123 : Interval := ⟨5, 14245872, 14450671, 0, 0, 303719198, -19362073500, [⟨9, 3, 1518898, 50⟩]⟩
theorem interval123_ok : interval123.valid := by decide +kernel
def interval124 : Interval := ⟨5, 14450672, 14579695, 0, 0, 180397104, -13980759750, [⟨7, 3, 1804273, 50⟩]⟩
theorem interval124_ok : interval124.valid := by decide +kernel
def interval125 : Interval := ⟨5, 14579696, 14708719, 0, 0, 178424901, -13827914250, [⟨7, 3, 1784551, 50⟩]⟩
theorem interval125_ok : interval125.valid := by decide +kernel
def interval126 : Interval := ⟨5, 14708720, 14837743, 0, 0, 243661350, -16406530900, [⟨8, 3, 1624713, 50⟩]⟩
theorem interval126_ok : interval126.valid := by decide +kernel
def interval127 : Interval := ⟨5, 14837744, 14966767, 0, 0, 347325000, -21812010000, [⟨10, 3, 1389604, 50⟩]⟩
theorem interval127_ok : interval127.valid := by decide +kernel
def interval128 : Interval := ⟨5, 14966768, 15031279, 397114428, 44123825, 88247651, -13766617903, [⟨7, 3, 1765255, 50⟩]⟩
theorem interval128_ok : interval128.valid := by decide +kernel
def interval129 : Interval := ⟨5, 15031280, 15095791, 397114428, 44123825, 88247651, -13766617903, [⟨7, 3, 1765255, 50⟩]⟩
theorem interval129_ok : interval129.valid := by decide +kernel
def interval130 : Interval := ⟨5, 15095792, 15160303, 397114428, 44123825, 88247651, -13766617903, [⟨7, 3, 1765255, 50⟩]⟩
theorem interval130_ok : interval130.valid := by decide +kernel
def interval131 : Interval := ⟨5, 15160304, 15224815, 397114428, 44123825, 88247651, -13766617903, [⟨7, 3, 1765255, 50⟩]⟩
theorem interval131_ok : interval131.valid := by decide +kernel
def interval132 : Interval := ⟨5, 15224816, 15289327, 392865748, 43651750, 87303500, -13619330498, [⟨7, 3, 1746372, 50⟩]⟩
theorem interval132_ok : interval132.valid := by decide +kernel
def interval133 : Interval := ⟨5, 15289328, 15353839, 392865748, 43651750, 87303500, -13619330498, [⟨7, 3, 1746372, 50⟩]⟩
theorem interval133_ok : interval133.valid := by decide +kernel
def interval134 : Interval := ⟨5, 15353840, 15418351, 392865748, 43651750, 87303500, -13619330498, [⟨7, 3, 1746372, 50⟩]⟩
theorem interval134_ok : interval134.valid := by decide +kernel
def interval135 : Interval := ⟨5, 15418352, 15482863, 392865748, 43651750, 87303500, -13619330498, [⟨7, 3, 1746372, 50⟩]⟩
theorem interval135_ok : interval135.valid := by decide +kernel
def interval136 : Interval := ⟨5, 15482864, 15547375, 392865300, 43651700, 87303400, -13619330400, [⟨7, 3, 1746372, 50⟩]⟩
theorem interval136_ok : interval136.valid := by decide +kernel
def interval137 : Interval := ⟨5, 15547376, 15611887, 392865300, 43651700, 87303400, -13619330400, [⟨7, 3, 1746372, 50⟩]⟩
theorem interval137_ok : interval137.valid := by decide +kernel
def interval138 : Interval := ⟨5, 15611888, 15676399, 388706625, 43189625, 86379250, -13475163000, [⟨7, 3, 1727889, 50⟩]⟩
theorem interval138_ok : interval138.valid := by decide +kernel
def interval139 : Interval := ⟨5, 15676400, 15740911, 388706625, 43189625, 86379250, -13475163000, [⟨7, 3, 1727889, 50⟩]⟩
theorem interval139_ok : interval139.valid := by decide +kernel
def interval140 : Interval := ⟨5, 15740912, 15805423, 388706625, 43189625, 86379250, -13475163000, [⟨7, 3, 1727889, 50⟩]⟩
theorem interval140_ok : interval140.valid := by decide +kernel
def interval141 : Interval := ⟨5, 15805424, 15869935, 388706625, 43189625, 86379250, -13475163000, [⟨7, 3, 1727889, 50⟩]⟩
theorem interval141_ok : interval141.valid := by decide +kernel
def interval142 : Interval := ⟨5, 15869936, 15934447, 388706625, 43189625, 86379250, -13475163000, [⟨7, 3, 1727889, 50⟩]⟩
theorem interval142_ok : interval142.valid := by decide +kernel
def interval143 : Interval := ⟨5, 15934448, 15998959, 384635025, 42737225, 85474450, -13334014200, [⟨7, 3, 1709793, 50⟩]⟩
theorem interval143_ok : interval143.valid := by decide +kernel
def interval144 : Interval := ⟨5, 15998960, 16063471, 738287550, 82031950, 0, -11402441050, [⟨6, 4, 1640943, 50⟩]⟩
theorem interval144_ok : interval144.valid := by decide +kernel
def interval145 : Interval := ⟨5, 16063472, 16127983, 738287550, 82031950, 0, -11402441050, [⟨6, 4, 1640943, 50⟩]⟩
theorem interval145_ok : interval145.valid := by decide +kernel
def interval146 : Interval := ⟨5, 16127984, 16257007, 738287550, 82031950, 0, -11402441050, [⟨6, 4, 1640943, 50⟩]⟩
theorem interval146_ok : interval146.valid := by decide +kernel
def interval147 : Interval := ⟨5, 16257008, 16515055, 0, 0, 0, -11288933650, [⟨6, 4, 1624611, 50⟩]⟩
theorem interval147_ok : interval147.valid := by decide +kernel
def interval148 : Interval := ⟨5, 16515056, 17547247, 0, 0, 0, -10856636700, [⟨6, 4, 1562410, 50⟩]⟩
theorem interval148_ok : interval148.valid := by decide +kernel
def interval149 : Interval := ⟨5, 17547248, 18579439, 0, 0, 0, -10456205500, [⟨6, 4, 1504794, 50⟩]⟩
theorem interval149_ok : interval149.valid := by decide +kernel
def interval150 : Interval := ⟨5, 18579440, 19611631, 0, 0, 0, -13331263350, [⟨7, 5, 1195933, 50⟩]⟩
theorem interval150_ok : interval150.valid := by decide +kernel
def interval151 : Interval := ⟨5, 19611632, 20643823, 0, 0, 0, -12859874800, [⟨7, 5, 1153656, 50⟩]⟩
theorem interval151_ok : interval151.valid := by decide +kernel
def interval152 : Interval := ⟨5, 20643824, 20713587, 1266328688, 97409899, 0, -16316125149, [⟨8, 6, 974401, 50⟩]⟩
theorem interval152_ok : interval152.valid := by decide +kernel
def interval153 : Interval := ⟨6, 15728622, 15857645, 777413250, 86379250, 86379250, -13561542250, [⟨7, 3, 1727889, 50⟩]⟩
theorem interval153_ok : interval153.valid := by decide +kernel
def interval154 : Interval := ⟨6, 15857646, 15986669, 769270050, 85474450, 85474450, -13419488650, [⟨7, 3, 1709793, 50⟩]⟩
theorem interval154_ok : interval154.valid := by decide +kernel
def interval155 : Interval := ⟨6, 15986670, 16115693, 769270050, 85474450, 85474450, -13419488650, [⟨7, 3, 1709793, 50⟩]⟩
theorem interval155_ok : interval155.valid := by decide +kernel
def interval156 : Interval := ⟨6, 16115694, 16244717, 738287550, 82031950, 0, -11402441050, [⟨6, 4, 1640943, 50⟩]⟩
theorem interval156_ok : interval156.valid := by decide +kernel
def interval157 : Interval := ⟨6, 16244718, 16373741, 730938150, 81215350, 0, -11288933650, [⟨6, 4, 1624611, 50⟩]⟩
theorem interval157_ok : interval157.valid := by decide +kernel
def interval158 : Interval := ⟨6, 16373742, 16502765, 0, 0, 0, -11288933650, [⟨6, 4, 1624611, 50⟩]⟩
theorem interval158_ok : interval158.valid := by decide +kernel
def interval159 : Interval := ⟨6, 16502766, 16760813, 0, 0, 0, -10607318250, [⟨6, 3, 1845055, 50⟩]⟩
theorem interval159_ok : interval159.valid := by decide +kernel
def interval160 : Interval := ⟨6, 16760814, 17793005, 0, 0, 0, -10753679400, [⟨6, 4, 1547596, 50⟩]⟩
theorem interval160_ok : interval160.valid := by decide +kernel
def interval161 : Interval := ⟨6, 17793006, 18825197, 0, 0, 0, -10360670800, [⟨6, 4, 1491048, 50⟩]⟩
theorem interval161_ok : interval161.valid := by decide +kernel
def interval162 : Interval := ⟨6, 18825198, 19857389, 0, 0, 0, -13234247200, [⟨7, 5, 1187232, 50⟩]⟩
theorem interval162_ok : interval162.valid := by decide +kernel
def interval163 : Interval := ⟨6, 19857390, 20713587, 0, 0, 0, -12769570950, [⟨7, 5, 1145557, 50⟩]⟩
theorem interval163_ok : interval163.valid := by decide +kernel
def interval164 : Interval := ⟨7, 17825772, 18857963, 0, 0, 0, -10360670800, [⟨6, 4, 1491048, 50⟩]⟩
theorem interval164_ok : interval164.valid := by decide +kernel
def interval165 : Interval := ⟨7, 18857964, 19890155, 0, 0, 0, -13138624800, [⟨7, 5, 1178656, 50⟩]⟩
theorem interval165_ok : interval165.valid := by decide +kernel
def interval166 : Interval := ⟨7, 19890156, 20713587, 0, 0, 0, -12769570950, [⟨7, 5, 1145557, 50⟩]⟩
theorem interval166_ok : interval166.valid := by decide +kernel
def interval167 : Interval := ⟨8, 19922922, 20713587, 0, 0, 0, -12769570950, [⟨7, 5, 1145557, 50⟩]⟩
theorem interval167_ok : interval167.valid := by decide +kernel

theorem interval_cover (b W : ℕ) (hb : b ≤ 8)
    (hlo : (3+2*b)*wY-3 ≤ W) (hhi : W ≤ 20713587) :
    ∃ c : Interval, c.valid ∧ c.b = b ∧ c.lower ≤ W ∧ W ≤ c.upper := by
  norm_num [wY] at hlo
  interval_cases b
  · by_cases split12435449 : W ≤ 12435449
    · by_cases split7274489 : W ≤ 7274489
      · by_cases split5210105 : W ≤ 5210105
        · by_cases split4177913 : W ≤ 4177913
          · exact ⟨interval0, interval0_ok, rfl, by change 3145722 ≤ W; omega, by change W ≤ 4177913; omega⟩
          · exact ⟨interval1, interval1_ok, rfl, by change 4177914 ≤ W; omega, by change W ≤ 5210105; omega⟩
        · by_cases split6242297 : W ≤ 6242297
          · exact ⟨interval2, interval2_ok, rfl, by change 5210106 ≤ W; omega, by change W ≤ 6242297; omega⟩
          · exact ⟨interval3, interval3_ok, rfl, by change 6242298 ≤ W; omega, by change W ≤ 7274489; omega⟩
      · by_cases split9338873 : W ≤ 9338873
        · by_cases split8306681 : W ≤ 8306681
          · exact ⟨interval4, interval4_ok, rfl, by change 7274490 ≤ W; omega, by change W ≤ 8306681; omega⟩
          · exact ⟨interval5, interval5_ok, rfl, by change 8306682 ≤ W; omega, by change W ≤ 9338873; omega⟩
        · by_cases split10371065 : W ≤ 10371065
          · exact ⟨interval6, interval6_ok, rfl, by change 9338874 ≤ W; omega, by change W ≤ 10371065; omega⟩
          · by_cases split11403257 : W ≤ 11403257
            · exact ⟨interval7, interval7_ok, rfl, by change 10371066 ≤ W; omega, by change W ≤ 11403257; omega⟩
            · exact ⟨interval8, interval8_ok, rfl, by change 11403258 ≤ W; omega, by change W ≤ 12435449; omega⟩
    · by_cases split16564217 : W ≤ 16564217
      · by_cases split14499833 : W ≤ 14499833
        · by_cases split13467641 : W ≤ 13467641
          · exact ⟨interval9, interval9_ok, rfl, by change 12435450 ≤ W; omega, by change W ≤ 13467641; omega⟩
          · exact ⟨interval10, interval10_ok, rfl, by change 13467642 ≤ W; omega, by change W ≤ 14499833; omega⟩
        · by_cases split15532025 : W ≤ 15532025
          · exact ⟨interval11, interval11_ok, rfl, by change 14499834 ≤ W; omega, by change W ≤ 15532025; omega⟩
          · exact ⟨interval12, interval12_ok, rfl, by change 15532026 ≤ W; omega, by change W ≤ 16564217; omega⟩
      · by_cases split18628601 : W ≤ 18628601
        · by_cases split17596409 : W ≤ 17596409
          · exact ⟨interval13, interval13_ok, rfl, by change 16564218 ≤ W; omega, by change W ≤ 17596409; omega⟩
          · exact ⟨interval14, interval14_ok, rfl, by change 17596410 ≤ W; omega, by change W ≤ 18628601; omega⟩
        · by_cases split19660793 : W ≤ 19660793
          · exact ⟨interval15, interval15_ok, rfl, by change 18628602 ≤ W; omega, by change W ≤ 19660793; omega⟩
          · by_cases split20692985 : W ≤ 20692985
            · exact ⟨interval16, interval16_ok, rfl, by change 19660794 ≤ W; omega, by change W ≤ 20692985; omega⟩
            · exact ⟨interval17, interval17_ok, rfl, by change 20692986 ≤ W; omega, by change W ≤ 20713587; omega⟩
  · by_cases split12468215 : W ≤ 12468215
    · by_cases split8339447 : W ≤ 8339447
      · by_cases split6275063 : W ≤ 6275063
        · exact ⟨interval18, interval18_ok, rfl, by change 5242872 ≤ W; omega, by change W ≤ 6275063; omega⟩
        · by_cases split7307255 : W ≤ 7307255
          · exact ⟨interval19, interval19_ok, rfl, by change 6275064 ≤ W; omega, by change W ≤ 7307255; omega⟩
          · exact ⟨interval20, interval20_ok, rfl, by change 7307256 ≤ W; omega, by change W ≤ 8339447; omega⟩
      · by_cases split10403831 : W ≤ 10403831
        · by_cases split9371639 : W ≤ 9371639
          · exact ⟨interval21, interval21_ok, rfl, by change 8339448 ≤ W; omega, by change W ≤ 9371639; omega⟩
          · exact ⟨interval22, interval22_ok, rfl, by change 9371640 ≤ W; omega, by change W ≤ 10403831; omega⟩
        · by_cases split11436023 : W ≤ 11436023
          · exact ⟨interval23, interval23_ok, rfl, by change 10403832 ≤ W; omega, by change W ≤ 11436023; omega⟩
          · exact ⟨interval24, interval24_ok, rfl, by change 11436024 ≤ W; omega, by change W ≤ 12468215; omega⟩
    · by_cases split16596983 : W ≤ 16596983
      · by_cases split14532599 : W ≤ 14532599
        · by_cases split13500407 : W ≤ 13500407
          · exact ⟨interval25, interval25_ok, rfl, by change 12468216 ≤ W; omega, by change W ≤ 13500407; omega⟩
          · exact ⟨interval26, interval26_ok, rfl, by change 13500408 ≤ W; omega, by change W ≤ 14532599; omega⟩
        · by_cases split15564791 : W ≤ 15564791
          · exact ⟨interval27, interval27_ok, rfl, by change 14532600 ≤ W; omega, by change W ≤ 15564791; omega⟩
          · exact ⟨interval28, interval28_ok, rfl, by change 15564792 ≤ W; omega, by change W ≤ 16596983; omega⟩
      · by_cases split18661367 : W ≤ 18661367
        · by_cases split17629175 : W ≤ 17629175
          · exact ⟨interval29, interval29_ok, rfl, by change 16596984 ≤ W; omega, by change W ≤ 17629175; omega⟩
          · exact ⟨interval30, interval30_ok, rfl, by change 17629176 ≤ W; omega, by change W ≤ 18661367; omega⟩
        · by_cases split19693559 : W ≤ 19693559
          · exact ⟨interval31, interval31_ok, rfl, by change 18661368 ≤ W; omega, by change W ≤ 19693559; omega⟩
          · exact ⟨interval32, interval32_ok, rfl, by change 19693560 ≤ W; omega, by change W ≤ 20713587; omega⟩
  · by_cases split13275125 : W ≤ 13275125
    · by_cases split11468789 : W ≤ 11468789
      · by_cases split9404405 : W ≤ 9404405
        · by_cases split8372213 : W ≤ 8372213
          · exact ⟨interval33, interval33_ok, rfl, by change 7340022 ≤ W; omega, by change W ≤ 8372213; omega⟩
          · exact ⟨interval34, interval34_ok, rfl, by change 8372214 ≤ W; omega, by change W ≤ 9404405; omega⟩
        · by_cases split10436597 : W ≤ 10436597
          · exact ⟨interval35, interval35_ok, rfl, by change 9404406 ≤ W; omega, by change W ≤ 10436597; omega⟩
          · exact ⟨interval36, interval36_ok, rfl, by change 10436598 ≤ W; omega, by change W ≤ 11468789; omega⟩
      · by_cases split12500981 : W ≤ 12500981
        · by_cases split11984885 : W ≤ 11984885
          · exact ⟨interval37, interval37_ok, rfl, by change 11468790 ≤ W; omega, by change W ≤ 11984885; omega⟩
          · exact ⟨interval38, interval38_ok, rfl, by change 11984886 ≤ W; omega, by change W ≤ 12500981; omega⟩
        · by_cases split13017077 : W ≤ 13017077
          · exact ⟨interval39, interval39_ok, rfl, by change 12500982 ≤ W; omega, by change W ≤ 13017077; omega⟩
          · exact ⟨interval40, interval40_ok, rfl, by change 13017078 ≤ W; omega, by change W ≤ 13275125; omega⟩
    · by_cases split15597557 : W ≤ 15597557
      · by_cases split14049269 : W ≤ 14049269
        · by_cases split13533173 : W ≤ 13533173
          · exact ⟨interval41, interval41_ok, rfl, by change 13275126 ≤ W; omega, by change W ≤ 13533173; omega⟩
          · exact ⟨interval42, interval42_ok, rfl, by change 13533174 ≤ W; omega, by change W ≤ 14049269; omega⟩
        · by_cases split14565365 : W ≤ 14565365
          · exact ⟨interval43, interval43_ok, rfl, by change 14049270 ≤ W; omega, by change W ≤ 14565365; omega⟩
          · exact ⟨interval44, interval44_ok, rfl, by change 14565366 ≤ W; omega, by change W ≤ 15597557; omega⟩
      · by_cases split17661941 : W ≤ 17661941
        · by_cases split16629749 : W ≤ 16629749
          · exact ⟨interval45, interval45_ok, rfl, by change 15597558 ≤ W; omega, by change W ≤ 16629749; omega⟩
          · exact ⟨interval46, interval46_ok, rfl, by change 16629750 ≤ W; omega, by change W ≤ 17661941; omega⟩
        · by_cases split18694133 : W ≤ 18694133
          · exact ⟨interval47, interval47_ok, rfl, by change 17661942 ≤ W; omega, by change W ≤ 18694133; omega⟩
          · by_cases split19726325 : W ≤ 19726325
            · exact ⟨interval48, interval48_ok, rfl, by change 18694134 ≤ W; omega, by change W ≤ 19726325; omega⟩
            · exact ⟨interval49, interval49_ok, rfl, by change 19726326 ≤ W; omega, by change W ≤ 20713587; omega⟩
  · by_cases split14917619 : W ≤ 14917619
    · by_cases split13565939 : W ≤ 13565939
      · by_cases split12017651 : W ≤ 12017651
        · by_cases split10469363 : W ≤ 10469363
          · exact ⟨interval50, interval50_ok, rfl, by change 9437172 ≤ W; omega, by change W ≤ 10469363; omega⟩
          · by_cases split11501555 : W ≤ 11501555
            · exact ⟨interval51, interval51_ok, rfl, by change 10469364 ≤ W; omega, by change W ≤ 11501555; omega⟩
            · exact ⟨interval52, interval52_ok, rfl, by change 11501556 ≤ W; omega, by change W ≤ 12017651; omega⟩
        · by_cases split13049843 : W ≤ 13049843
          · by_cases split12533747 : W ≤ 12533747
            · exact ⟨interval53, interval53_ok, rfl, by change 12017652 ≤ W; omega, by change W ≤ 12533747; omega⟩
            · exact ⟨interval54, interval54_ok, rfl, by change 12533748 ≤ W; omega, by change W ≤ 13049843; omega⟩
          · by_cases split13307891 : W ≤ 13307891
            · exact ⟨interval55, interval55_ok, rfl, by change 13049844 ≤ W; omega, by change W ≤ 13307891; omega⟩
            · exact ⟨interval56, interval56_ok, rfl, by change 13307892 ≤ W; omega, by change W ≤ 13565939; omega⟩
      · by_cases split14401523 : W ≤ 14401523
        · by_cases split13983731 : W ≤ 13983731
          · by_cases split13774835 : W ≤ 13774835
            · exact ⟨interval57, interval57_ok, rfl, by change 13565940 ≤ W; omega, by change W ≤ 13774835; omega⟩
            · exact ⟨interval58, interval58_ok, rfl, by change 13774836 ≤ W; omega, by change W ≤ 13983731; omega⟩
          · by_cases split14192627 : W ≤ 14192627
            · exact ⟨interval59, interval59_ok, rfl, by change 13983732 ≤ W; omega, by change W ≤ 14192627; omega⟩
            · exact ⟨interval60, interval60_ok, rfl, by change 14192628 ≤ W; omega, by change W ≤ 14401523; omega⟩
        · by_cases split14659571 : W ≤ 14659571
          · by_cases split14530547 : W ≤ 14530547
            · exact ⟨interval61, interval61_ok, rfl, by change 14401524 ≤ W; omega, by change W ≤ 14530547; omega⟩
            · exact ⟨interval62, interval62_ok, rfl, by change 14530548 ≤ W; omega, by change W ≤ 14659571; omega⟩
          · by_cases split14788595 : W ≤ 14788595
            · exact ⟨interval63, interval63_ok, rfl, by change 14659572 ≤ W; omega, by change W ≤ 14788595; omega⟩
            · exact ⟨interval64, interval64_ok, rfl, by change 14788596 ≤ W; omega, by change W ≤ 14917619; omega⟩
    · by_cases split15949811 : W ≤ 15949811
      · by_cases split15433715 : W ≤ 15433715
        · by_cases split15175667 : W ≤ 15175667
          · by_cases split15046643 : W ≤ 15046643
            · exact ⟨interval65, interval65_ok, rfl, by change 14917620 ≤ W; omega, by change W ≤ 15046643; omega⟩
            · exact ⟨interval66, interval66_ok, rfl, by change 15046644 ≤ W; omega, by change W ≤ 15175667; omega⟩
          · by_cases split15304691 : W ≤ 15304691
            · exact ⟨interval67, interval67_ok, rfl, by change 15175668 ≤ W; omega, by change W ≤ 15304691; omega⟩
            · exact ⟨interval68, interval68_ok, rfl, by change 15304692 ≤ W; omega, by change W ≤ 15433715; omega⟩
        · by_cases split15691763 : W ≤ 15691763
          · by_cases split15562739 : W ≤ 15562739
            · exact ⟨interval69, interval69_ok, rfl, by change 15433716 ≤ W; omega, by change W ≤ 15562739; omega⟩
            · exact ⟨interval70, interval70_ok, rfl, by change 15562740 ≤ W; omega, by change W ≤ 15691763; omega⟩
          · by_cases split15820787 : W ≤ 15820787
            · exact ⟨interval71, interval71_ok, rfl, by change 15691764 ≤ W; omega, by change W ≤ 15820787; omega⟩
            · exact ⟨interval72, interval72_ok, rfl, by change 15820788 ≤ W; omega, by change W ≤ 15949811; omega⟩
      · by_cases split17498099 : W ≤ 17498099
        · by_cases split16207859 : W ≤ 16207859
          · by_cases split16078835 : W ≤ 16078835
            · exact ⟨interval73, interval73_ok, rfl, by change 15949812 ≤ W; omega, by change W ≤ 16078835; omega⟩
            · exact ⟨interval74, interval74_ok, rfl, by change 16078836 ≤ W; omega, by change W ≤ 16207859; omega⟩
          · by_cases split16465907 : W ≤ 16465907
            · exact ⟨interval75, interval75_ok, rfl, by change 16207860 ≤ W; omega, by change W ≤ 16465907; omega⟩
            · exact ⟨interval76, interval76_ok, rfl, by change 16465908 ≤ W; omega, by change W ≤ 17498099; omega⟩
        · by_cases split19562483 : W ≤ 19562483
          · by_cases split18530291 : W ≤ 18530291
            · exact ⟨interval77, interval77_ok, rfl, by change 17498100 ≤ W; omega, by change W ≤ 18530291; omega⟩
            · exact ⟨interval78, interval78_ok, rfl, by change 18530292 ≤ W; omega, by change W ≤ 19562483; omega⟩
          · by_cases split20594675 : W ≤ 20594675
            · exact ⟨interval79, interval79_ok, rfl, by change 19562484 ≤ W; omega, by change W ≤ 20594675; omega⟩
            · exact ⟨interval80, interval80_ok, rfl, by change 20594676 ≤ W; omega, by change W ≤ 20713587; omega⟩
  · by_cases split15337457 : W ≤ 15337457
    · by_cases split14434289 : W ≤ 14434289
      · by_cases split13340657 : W ≤ 13340657
        · by_cases split12566513 : W ≤ 12566513
          · by_cases split12050417 : W ≤ 12050417
            · exact ⟨interval81, interval81_ok, rfl, by change 11534322 ≤ W; omega, by change W ≤ 12050417; omega⟩
            · exact ⟨interval82, interval82_ok, rfl, by change 12050418 ≤ W; omega, by change W ≤ 12566513; omega⟩
          · by_cases split13082609 : W ≤ 13082609
            · exact ⟨interval83, interval83_ok, rfl, by change 12566514 ≤ W; omega, by change W ≤ 13082609; omega⟩
            · exact ⟨interval84, interval84_ok, rfl, by change 13082610 ≤ W; omega, by change W ≤ 13340657; omega⟩
        · by_cases split13807601 : W ≤ 13807601
          · by_cases split13598705 : W ≤ 13598705
            · exact ⟨interval85, interval85_ok, rfl, by change 13340658 ≤ W; omega, by change W ≤ 13598705; omega⟩
            · exact ⟨interval86, interval86_ok, rfl, by change 13598706 ≤ W; omega, by change W ≤ 13807601; omega⟩
          · by_cases split14016497 : W ≤ 14016497
            · exact ⟨interval87, interval87_ok, rfl, by change 13807602 ≤ W; omega, by change W ≤ 14016497; omega⟩
            · by_cases split14225393 : W ≤ 14225393
              · exact ⟨interval88, interval88_ok, rfl, by change 14016498 ≤ W; omega, by change W ≤ 14225393; omega⟩
              · exact ⟨interval89, interval89_ok, rfl, by change 14225394 ≤ W; omega, by change W ≤ 14434289; omega⟩
      · by_cases split15014897 : W ≤ 15014897
        · by_cases split14692337 : W ≤ 14692337
          · by_cases split14563313 : W ≤ 14563313
            · exact ⟨interval90, interval90_ok, rfl, by change 14434290 ≤ W; omega, by change W ≤ 14563313; omega⟩
            · exact ⟨interval91, interval91_ok, rfl, by change 14563314 ≤ W; omega, by change W ≤ 14692337; omega⟩
          · by_cases split14821361 : W ≤ 14821361
            · exact ⟨interval92, interval92_ok, rfl, by change 14692338 ≤ W; omega, by change W ≤ 14821361; omega⟩
            · by_cases split14950385 : W ≤ 14950385
              · exact ⟨interval93, interval93_ok, rfl, by change 14821362 ≤ W; omega, by change W ≤ 14950385; omega⟩
              · exact ⟨interval94, interval94_ok, rfl, by change 14950386 ≤ W; omega, by change W ≤ 15014897; omega⟩
        · by_cases split15143921 : W ≤ 15143921
          · by_cases split15079409 : W ≤ 15079409
            · exact ⟨interval95, interval95_ok, rfl, by change 15014898 ≤ W; omega, by change W ≤ 15079409; omega⟩
            · exact ⟨interval96, interval96_ok, rfl, by change 15079410 ≤ W; omega, by change W ≤ 15143921; omega⟩
          · by_cases split15208433 : W ≤ 15208433
            · exact ⟨interval97, interval97_ok, rfl, by change 15143922 ≤ W; omega, by change W ≤ 15208433; omega⟩
            · by_cases split15272945 : W ≤ 15272945
              · exact ⟨interval98, interval98_ok, rfl, by change 15208434 ≤ W; omega, by change W ≤ 15272945; omega⟩
              · exact ⟨interval99, interval99_ok, rfl, by change 15272946 ≤ W; omega, by change W ≤ 15337457; omega⟩
    · by_cases split15982577 : W ≤ 15982577
      · by_cases split15660017 : W ≤ 15660017
        · by_cases split15466481 : W ≤ 15466481
          · by_cases split15401969 : W ≤ 15401969
            · exact ⟨interval100, interval100_ok, rfl, by change 15337458 ≤ W; omega, by change W ≤ 15401969; omega⟩
            · exact ⟨interval101, interval101_ok, rfl, by change 15401970 ≤ W; omega, by change W ≤ 15466481; omega⟩
          · by_cases split15530993 : W ≤ 15530993
            · exact ⟨interval102, interval102_ok, rfl, by change 15466482 ≤ W; omega, by change W ≤ 15530993; omega⟩
            · by_cases split15595505 : W ≤ 15595505
              · exact ⟨interval103, interval103_ok, rfl, by change 15530994 ≤ W; omega, by change W ≤ 15595505; omega⟩
              · exact ⟨interval104, interval104_ok, rfl, by change 15595506 ≤ W; omega, by change W ≤ 15660017; omega⟩
        · by_cases split15789041 : W ≤ 15789041
          · by_cases split15724529 : W ≤ 15724529
            · exact ⟨interval105, interval105_ok, rfl, by change 15660018 ≤ W; omega, by change W ≤ 15724529; omega⟩
            · exact ⟨interval106, interval106_ok, rfl, by change 15724530 ≤ W; omega, by change W ≤ 15789041; omega⟩
          · by_cases split15853553 : W ≤ 15853553
            · exact ⟨interval107, interval107_ok, rfl, by change 15789042 ≤ W; omega, by change W ≤ 15853553; omega⟩
            · by_cases split15918065 : W ≤ 15918065
              · exact ⟨interval108, interval108_ok, rfl, by change 15853554 ≤ W; omega, by change W ≤ 15918065; omega⟩
              · exact ⟨interval109, interval109_ok, rfl, by change 15918066 ≤ W; omega, by change W ≤ 15982577; omega⟩
      · by_cases split16498673 : W ≤ 16498673
        · by_cases split16111601 : W ≤ 16111601
          · by_cases split16047089 : W ≤ 16047089
            · exact ⟨interval110, interval110_ok, rfl, by change 15982578 ≤ W; omega, by change W ≤ 16047089; omega⟩
            · exact ⟨interval111, interval111_ok, rfl, by change 16047090 ≤ W; omega, by change W ≤ 16111601; omega⟩
          · by_cases split16240625 : W ≤ 16240625
            · exact ⟨interval112, interval112_ok, rfl, by change 16111602 ≤ W; omega, by change W ≤ 16240625; omega⟩
            · by_cases split16369649 : W ≤ 16369649
              · exact ⟨interval113, interval113_ok, rfl, by change 16240626 ≤ W; omega, by change W ≤ 16369649; omega⟩
              · exact ⟨interval114, interval114_ok, rfl, by change 16369650 ≤ W; omega, by change W ≤ 16498673; omega⟩
        · by_cases split18563057 : W ≤ 18563057
          · by_cases split17530865 : W ≤ 17530865
            · exact ⟨interval115, interval115_ok, rfl, by change 16498674 ≤ W; omega, by change W ≤ 17530865; omega⟩
            · exact ⟨interval116, interval116_ok, rfl, by change 17530866 ≤ W; omega, by change W ≤ 18563057; omega⟩
          · by_cases split19595249 : W ≤ 19595249
            · exact ⟨interval117, interval117_ok, rfl, by change 18563058 ≤ W; omega, by change W ≤ 19595249; omega⟩
            · by_cases split20627441 : W ≤ 20627441
              · exact ⟨interval118, interval118_ok, rfl, by change 19595250 ≤ W; omega, by change W ≤ 20627441; omega⟩
              · exact ⟨interval119, interval119_ok, rfl, by change 20627442 ≤ W; omega, by change W ≤ 20713587; omega⟩
  · by_cases split15482863 : W ≤ 15482863
    · by_cases split14966767 : W ≤ 14966767
      · by_cases split14450671 : W ≤ 14450671
        · by_cases split14041071 : W ≤ 14041071
          · by_cases split13836271 : W ≤ 13836271
            · exact ⟨interval120, interval120_ok, rfl, by change 13631472 ≤ W; omega, by change W ≤ 13836271; omega⟩
            · exact ⟨interval121, interval121_ok, rfl, by change 13836272 ≤ W; omega, by change W ≤ 14041071; omega⟩
          · by_cases split14245871 : W ≤ 14245871
            · exact ⟨interval122, interval122_ok, rfl, by change 14041072 ≤ W; omega, by change W ≤ 14245871; omega⟩
            · exact ⟨interval123, interval123_ok, rfl, by change 14245872 ≤ W; omega, by change W ≤ 14450671; omega⟩
        · by_cases split14708719 : W ≤ 14708719
          · by_cases split14579695 : W ≤ 14579695
            · exact ⟨interval124, interval124_ok, rfl, by change 14450672 ≤ W; omega, by change W ≤ 14579695; omega⟩
            · exact ⟨interval125, interval125_ok, rfl, by change 14579696 ≤ W; omega, by change W ≤ 14708719; omega⟩
          · by_cases split14837743 : W ≤ 14837743
            · exact ⟨interval126, interval126_ok, rfl, by change 14708720 ≤ W; omega, by change W ≤ 14837743; omega⟩
            · exact ⟨interval127, interval127_ok, rfl, by change 14837744 ≤ W; omega, by change W ≤ 14966767; omega⟩
      · by_cases split15224815 : W ≤ 15224815
        · by_cases split15095791 : W ≤ 15095791
          · by_cases split15031279 : W ≤ 15031279
            · exact ⟨interval128, interval128_ok, rfl, by change 14966768 ≤ W; omega, by change W ≤ 15031279; omega⟩
            · exact ⟨interval129, interval129_ok, rfl, by change 15031280 ≤ W; omega, by change W ≤ 15095791; omega⟩
          · by_cases split15160303 : W ≤ 15160303
            · exact ⟨interval130, interval130_ok, rfl, by change 15095792 ≤ W; omega, by change W ≤ 15160303; omega⟩
            · exact ⟨interval131, interval131_ok, rfl, by change 15160304 ≤ W; omega, by change W ≤ 15224815; omega⟩
        · by_cases split15353839 : W ≤ 15353839
          · by_cases split15289327 : W ≤ 15289327
            · exact ⟨interval132, interval132_ok, rfl, by change 15224816 ≤ W; omega, by change W ≤ 15289327; omega⟩
            · exact ⟨interval133, interval133_ok, rfl, by change 15289328 ≤ W; omega, by change W ≤ 15353839; omega⟩
          · by_cases split15418351 : W ≤ 15418351
            · exact ⟨interval134, interval134_ok, rfl, by change 15353840 ≤ W; omega, by change W ≤ 15418351; omega⟩
            · exact ⟨interval135, interval135_ok, rfl, by change 15418352 ≤ W; omega, by change W ≤ 15482863; omega⟩
    · by_cases split15998959 : W ≤ 15998959
      · by_cases split15740911 : W ≤ 15740911
        · by_cases split15611887 : W ≤ 15611887
          · by_cases split15547375 : W ≤ 15547375
            · exact ⟨interval136, interval136_ok, rfl, by change 15482864 ≤ W; omega, by change W ≤ 15547375; omega⟩
            · exact ⟨interval137, interval137_ok, rfl, by change 15547376 ≤ W; omega, by change W ≤ 15611887; omega⟩
          · by_cases split15676399 : W ≤ 15676399
            · exact ⟨interval138, interval138_ok, rfl, by change 15611888 ≤ W; omega, by change W ≤ 15676399; omega⟩
            · exact ⟨interval139, interval139_ok, rfl, by change 15676400 ≤ W; omega, by change W ≤ 15740911; omega⟩
        · by_cases split15869935 : W ≤ 15869935
          · by_cases split15805423 : W ≤ 15805423
            · exact ⟨interval140, interval140_ok, rfl, by change 15740912 ≤ W; omega, by change W ≤ 15805423; omega⟩
            · exact ⟨interval141, interval141_ok, rfl, by change 15805424 ≤ W; omega, by change W ≤ 15869935; omega⟩
          · by_cases split15934447 : W ≤ 15934447
            · exact ⟨interval142, interval142_ok, rfl, by change 15869936 ≤ W; omega, by change W ≤ 15934447; omega⟩
            · exact ⟨interval143, interval143_ok, rfl, by change 15934448 ≤ W; omega, by change W ≤ 15998959; omega⟩
      · by_cases split16515055 : W ≤ 16515055
        · by_cases split16127983 : W ≤ 16127983
          · by_cases split16063471 : W ≤ 16063471
            · exact ⟨interval144, interval144_ok, rfl, by change 15998960 ≤ W; omega, by change W ≤ 16063471; omega⟩
            · exact ⟨interval145, interval145_ok, rfl, by change 16063472 ≤ W; omega, by change W ≤ 16127983; omega⟩
          · by_cases split16257007 : W ≤ 16257007
            · exact ⟨interval146, interval146_ok, rfl, by change 16127984 ≤ W; omega, by change W ≤ 16257007; omega⟩
            · exact ⟨interval147, interval147_ok, rfl, by change 16257008 ≤ W; omega, by change W ≤ 16515055; omega⟩
        · by_cases split18579439 : W ≤ 18579439
          · by_cases split17547247 : W ≤ 17547247
            · exact ⟨interval148, interval148_ok, rfl, by change 16515056 ≤ W; omega, by change W ≤ 17547247; omega⟩
            · exact ⟨interval149, interval149_ok, rfl, by change 17547248 ≤ W; omega, by change W ≤ 18579439; omega⟩
          · by_cases split19611631 : W ≤ 19611631
            · exact ⟨interval150, interval150_ok, rfl, by change 18579440 ≤ W; omega, by change W ≤ 19611631; omega⟩
            · by_cases split20643823 : W ≤ 20643823
              · exact ⟨interval151, interval151_ok, rfl, by change 19611632 ≤ W; omega, by change W ≤ 20643823; omega⟩
              · exact ⟨interval152, interval152_ok, rfl, by change 20643824 ≤ W; omega, by change W ≤ 20713587; omega⟩
  · by_cases split16373741 : W ≤ 16373741
    · by_cases split15986669 : W ≤ 15986669
      · by_cases split15857645 : W ≤ 15857645
        · exact ⟨interval153, interval153_ok, rfl, by change 15728622 ≤ W; omega, by change W ≤ 15857645; omega⟩
        · exact ⟨interval154, interval154_ok, rfl, by change 15857646 ≤ W; omega, by change W ≤ 15986669; omega⟩
      · by_cases split16115693 : W ≤ 16115693
        · exact ⟨interval155, interval155_ok, rfl, by change 15986670 ≤ W; omega, by change W ≤ 16115693; omega⟩
        · by_cases split16244717 : W ≤ 16244717
          · exact ⟨interval156, interval156_ok, rfl, by change 16115694 ≤ W; omega, by change W ≤ 16244717; omega⟩
          · exact ⟨interval157, interval157_ok, rfl, by change 16244718 ≤ W; omega, by change W ≤ 16373741; omega⟩
    · by_cases split17793005 : W ≤ 17793005
      · by_cases split16502765 : W ≤ 16502765
        · exact ⟨interval158, interval158_ok, rfl, by change 16373742 ≤ W; omega, by change W ≤ 16502765; omega⟩
        · by_cases split16760813 : W ≤ 16760813
          · exact ⟨interval159, interval159_ok, rfl, by change 16502766 ≤ W; omega, by change W ≤ 16760813; omega⟩
          · exact ⟨interval160, interval160_ok, rfl, by change 16760814 ≤ W; omega, by change W ≤ 17793005; omega⟩
      · by_cases split18825197 : W ≤ 18825197
        · exact ⟨interval161, interval161_ok, rfl, by change 17793006 ≤ W; omega, by change W ≤ 18825197; omega⟩
        · by_cases split19857389 : W ≤ 19857389
          · exact ⟨interval162, interval162_ok, rfl, by change 18825198 ≤ W; omega, by change W ≤ 19857389; omega⟩
          · exact ⟨interval163, interval163_ok, rfl, by change 19857390 ≤ W; omega, by change W ≤ 20713587; omega⟩
  · by_cases split18857963 : W ≤ 18857963
    · exact ⟨interval164, interval164_ok, rfl, by change 17825772 ≤ W; omega, by change W ≤ 18857963; omega⟩
    · by_cases split19890155 : W ≤ 19890155
      · exact ⟨interval165, interval165_ok, rfl, by change 18857964 ≤ W; omega, by change W ≤ 19890155; omega⟩
      · exact ⟨interval166, interval166_ok, rfl, by change 19890156 ≤ W; omega, by change W ≤ 20713587; omega⟩
  · exact ⟨interval167, interval167_ok, rfl, by change 19922922 ≤ W; omega, by change W ≤ 20713587; omega⟩

theorem quotient_surplus {ι : Type*} [Fintype ι] (t : Ticket) {lower upper W : ℕ} {k : ι → ℕ}
    (ht : t.valid upper = true) (hlo : lower ≤ W) (hN : Fintype.card ι = N)
    (h : (↑(∑ i, t.orderCost (k i)) : ℤ) < t.base lower) :
    let V := varsKerDExact wY t.weight t.s - varsKerDExact wY (t.weight-W) (t.s-3)
    N * rankKerD t.m t.s * (t.height+1) + V * (t.weight/wY) <
      V * (t.height+1) + (∑ i : ι, rankKerD (t.m - min (k i) t.m) (t.s-3))*(t.height-305+1) := by
  classical
  dsimp only
  unfold Ticket.valid at ht
  obtain ⟨_,_,hH,hwidth,_⟩ := of_decide_eq_true ht
  let R := rankKerD t.m t.s
  let V := varsKerDExact wY t.weight t.s - varsKerDExact wY (t.weight-W) (t.s-3)
  let U := ∑ i : ι, rankKerD (t.m - min (k i) t.m) (t.s-3)
  let cost := t.height - 305 + 1
  have hcost : t.height - 304 = cost := by dsimp [cost]; omega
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
  have hbase : t.base lower ≤ (V : ℤ)*↑(t.height+1-t.weight/wY) - N*(R : ℤ)*305 := by
    unfold Ticket.base
    rw [← fmR_eq]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hV) (by positivity)) _
  rw [hsum] at h
  have he : (↑(t.height+1-t.weight/wY) : ℤ) = (t.height : ℤ)+1-(t.weight/wY : ℕ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast <;> rfl
  rw [he] at hbase
  have hd : (cost : ℤ)+305 = (t.height : ℤ)+1 := by
    change (↑(t.height - 305) : ℤ) + 1 + 305 = (t.height : ℤ) + 1
    rw [Nat.cast_sub hH]
    ring
  have hbase' : t.base lower ≤ (V : ℤ)*((cost : ℤ)+305-(t.weight/wY : ℕ)) - N*(R : ℤ)*305 := by
    rw [hd]
    exact hbase
  change N*R*(t.height+1)+V*(t.weight/wY) < V*(t.height+1)+U*cost
  have hfin : (N : ℤ)*(R : ℤ)*((t.height:ℤ)+1)+(V : ℤ)*(t.weight/wY : ℕ) <
      (V : ℤ)*((t.height:ℤ)+1)+(U : ℤ)*(cost : ℤ) := by
    let common : ℤ := (N : ℤ)*(R : ℤ)*305 + (V : ℤ)*(t.weight/wY : ℕ) + (U : ℤ)*(cost : ℤ)
    have hs : (cost : ℤ)*(N*(R : ℤ)-(U : ℤ))+common <
        (V : ℤ)*((cost : ℤ)+305-(t.weight/wY : ℕ)) - N*(R : ℤ)*305+common :=
      add_lt_add_of_lt_of_le (lt_of_lt_of_le h hbase') le_rfl
    rw [← hd]
    convert hs using 1 <;> dsimp [common] <;> ring
  exact_mod_cast hfin


end ProximityPrize.SubmissionBinaryLower.B6410CubicCase
