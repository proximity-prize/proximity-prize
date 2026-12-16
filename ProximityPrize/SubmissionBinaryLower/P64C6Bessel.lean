import ProximityPrize.SubmissionBinaryLower.P64C6Finite
set_option Elab.async false

-- merged module P64C6Scale
section Merged_P64C6Scale
set_option Elab.async false

/-!
# Integer scaling for the auxiliary count

These lemmas separate the leading quadratic term from the finite lower-order
costs. They also allow zero line weights, used for a single-line application.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Scale

open P64C6Boxes P64C6Counts

theorem net_count_le_all (s q d μ e : ℕ) (he : q * s + d ≤ e) :
    6 * ((conditions s q e).card : ℤ) -
      6 * ((conditions (s - μ) q (e - d)).card : ℤ) ≤ netUpper6 s q d μ e := by
  by_cases hμ : μ ≤ s
  · exact net_count_le s q d μ e hμ he
  have hsm : s ≤ μ := by omega
  have hb := net_count_le s q d s e le_rfl he
  have hzero : (conditions (s - μ) q (e - d)).card = 0 := by
    simp [conditions, box, Nat.sub_eq_zero_of_le hsm]
  have hz : (conditions (s - s) q (e - d)).card = 0 := by simp [conditions, box]
  rw [hzero, Nat.cast_zero, mul_zero, sub_zero]
  rw [hz, Nat.cast_zero, mul_zero, sub_zero] at hb
  apply hb.trans
  apply le_of_sub_nonneg
  have hp : (0 : ℤ) ≤ ((μ : ℤ) - s) *
      (6 * s * e + 3 * d * (μ + s) + 3 * q * s * μ + 6 * s) :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hsm)) (by positivity)
  convert hp using 1 <;> unfold netUpper6 <;> ring

def quadraticCost (q d E σ μ : ℕ) : ℤ :=
  6 * μ * σ * E + 3 * ((d : ℤ) - q * μ) * σ ^ 2

def linearCost (q d σ μ : ℕ) : ℕ :=
  6 * μ * σ + 3 * d * σ + 3 * q * σ * μ ^ 2

def constantCost (d μ : ℕ) : ℕ := 3 * d * μ ^ 2

theorem netUpper6_scaled (T q d E σ μ : ℕ) :
    netUpper6 (T * σ) q d μ (T * E) =
      (T : ℤ) ^ 2 * quadraticCost q d E σ μ + T * linearCost q d σ μ + constantCost d μ := by
  unfold netUpper6 quadraticCost linearCost constantCost
  push_cast
  ring

/-- An integral positive leading gap dominates every fixed linear and constant cost. -/
theorem exists_large_scale (A : ℤ) (L B C T₀ : ℕ) (hAL : A < L) :
    ∃ T : ℕ, T₀ ≤ T ∧ 0 < T ∧
      (T : ℤ) ^ 2 * A + T * B + C < (T : ℤ) ^ 2 * L := by
  let T := T₀ + B + C + 1
  have hT : (0 : ℤ) < T := by dsimp [T]; positivity
  have hBC : (B : ℤ) + C < T := by dsimp [T]; push_cast; omega
  have hC : (C : ℤ) ≤ T * C := by
    have hone : (1 : ℤ) ≤ T := by omega
    simpa using mul_le_mul_of_nonneg_right hone (Nat.cast_nonneg C)
  have hlower : (T : ℤ) * B + C < T ^ 2 := by
    have hm := mul_lt_mul_of_pos_left hBC hT
    nlinarith
  have hlead : A + 1 ≤ (L : ℤ) := by omega
  refine ⟨T, by dsimp [T]; omega, by dsimp [T]; omega, ?_⟩
  calc (T : ℤ) ^ 2 * A + T * B + C < T ^ 2 * A + T ^ 2 := by linarith
    _ = T ^ 2 * (A + 1) := by ring
    _ ≤ T ^ 2 * L := mul_le_mul_of_nonneg_left hlead (sq_nonneg _)

/-- A positive leading dimension surplus gives arbitrarily large valid integral scales. -/
theorem exists_dimension_scale {ι : Type*} [Fintype ι]
    (D q d h U E T₀ : ℕ) (σ μ : ι → ℕ) (hU : 0 < U) (hE : 0 < E)
    (hσ : ∀ i, q * σ i < E)
    (hlead : (∑ i, quadraticCost q d E (σ i) (μ i)) < 6 * (h : ℤ) * U * E) :
    ∃ T : ℕ, T₀ ≤ T ∧ 0 < T ∧ d ≤ T * E ∧
      (∑ i, (conditions (T * σ i) q (T * E)).card) <
        (auxiliary D (T * U) q (T * E) h).card +
          ∑ i, (conditions (T * σ i - μ i) q (T * E - d)).card := by
  classical
  let A : ℤ := ∑ i, quadraticCost q d E (σ i) (μ i)
  let L : ℕ := 6 * h * U * E
  let B : ℕ := ∑ i, linearCost q d (σ i) (μ i)
  let C : ℕ := ∑ i, constantCost d (μ i)
  let K : ℕ := 6 * h * h * (D * E + q * U)
  have hAL : A < (L : ℤ) := by simpa [A, L] using hlead
  obtain ⟨T, hT, hTpos, hgap⟩ := exists_large_scale A L (B + K) C
    (T₀ + h * D + q * h + d + 1) hAL
  have hTU : h * D ≤ T * U := by
    have hm := Nat.mul_le_mul_left T (Nat.succ_le_of_lt hU)
    omega
  have hTE : q * h ≤ T * E := by
    have hm := Nat.mul_le_mul_left T (Nat.succ_le_of_lt hE)
    omega
  have hde : d ≤ T * E := by
    have hm := Nat.mul_le_mul_left T (Nat.succ_le_of_lt hE)
    omega
  have he : ∀ i, q * (T * σ i) + d ≤ T * E := by
    intro i
    calc q * (T * σ i) + d ≤ q * (T * σ i) + T := Nat.add_le_add_left (by omega) _
      _ = T * (q * σ i + 1) := by ring
      _ ≤ T * E := Nat.mul_le_mul_left T (Nat.succ_le_of_lt (hσ i))
  have hsum : (∑ i, netUpper6 (T * σ i) q d (μ i) (T * E)) =
      (T : ℤ) ^ 2 * A + T * B + C := by
    simp only [netUpper6_scaled, Finset.sum_add_distrib, ← Finset.mul_sum, A, B, C,
      Nat.cast_sum]
  have hrect : 6 * (h : ℤ) * (T * U - h * D : ℕ) * (T * E - q * h : ℕ) =
      (T : ℤ) ^ 2 * L - T * K + 6 * q * (h : ℤ) ^ 3 * D := by
    rw [Nat.cast_sub hTU, Nat.cast_sub hTE]
    dsimp [L, K]
    push_cast
    ring
  have hnum : (∑ i, netUpper6 (T * σ i) q d (μ i) (T * E)) <
      6 * (h : ℤ) * (T * U - h * D : ℕ) * (T * E - q * h : ℕ) := by
    rw [hsum, hrect]
    have hp : (0 : ℤ) ≤ 6 * q * (h : ℤ) ^ 3 * D := by positivity
    push_cast at hgap
    nlinarith
  refine ⟨T, by omega, hTpos, hde, ?_⟩
  have hn := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    net_count_le_all (T * σ i) q d (μ i) (T * E) (he i)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hn
  have hl : (h : ℤ) * (T * U - h * D : ℕ) * (T * E - q * h : ℕ) ≤
      (auxiliary D (T * U) q (T * E) h).card := by
    exact_mod_cast auxiliary_lower D (T * U) q (T * E) h
  have hx : (∑ i, ((conditions (T * σ i) q (T * E)).card : ℤ)) <
      (auxiliary D (T * U) q (T * E) h).card +
        ∑ i, ((conditions (T * σ i - μ i) q (T * E - d)).card : ℤ) := by
    linarith
  exact_mod_cast hx

end P64C6Scale
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Scale

-- merged module P64C6Bessel
section Merged_P64C6Bessel
set_option Elab.async false

/-!
# An integral weighted order bound

Clearing denominators in the line weights and forced orders turns the final
comparison into a finite integer contradiction. No analytic limit is needed.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace P64C6Bessel

open Polynomial P64Found P64LineOrder P64C6Coordinates P64C6Finite P64C6Scale
  BCHKSSubstitutionVanish

lemma scaled_forcing (n b : ℤ) (C T a ρ : ℕ) (hn : 0 ≤ n) (hb : 0 < b)
    (hC : 0 < C) (hT : 0 < T) (ha : 2 * (a : ℤ) * n ≤ C * b) (hρ : ρ < T * a) :
    2 * (ρ : ℤ) * n < T * C * b := by
  by_cases hn0 : n = 0
  · rw [hn0, mul_zero]
    positivity
  have hn' : 0 < n := by omega
  have hρ' : (ρ : ℤ) < T * a := by exact_mod_cast hρ
  have hm := mul_lt_mul_of_pos_right hρ' (show 0 < 2 * n by positivity)
  have hl := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg T)
  nlinarith

variable {F ι : Type*} [Field F] [Fintype ι]

local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree

noncomputable def normalDefect (R : Tri) (ω : ι ↪ F) (y : ι → F[X])
    (A : Finset ι) (w D : ℕ) : ℤ :=
  (w : ℤ) - D - ∑ i ∈ A, ((lineOrd R (ω i) (y i) - 1 : ℕ) : ℤ)

def bias (σ : ι → ℕ) (A : Finset ι) (U : ℕ) : ℤ := (∑ i ∈ A, (σ i : ℤ)) - U

/-- Integer weights whose order slopes fit the biases have bounded total weight. -/
theorem weighted_orders_le (R : Tri) (hirr : Irreducible R)
    (D w q d U E C : ℕ) (hRw : wd R D ≤ w) (hRyz : WtLE 0 q 1 d R)
    (ω : ι ↪ F) (y : ι → F[X]) (hy : ∀ i, (y i).natDegree ≤ q) (σ : ι → ℕ)
    (hU : 0 < U) (hE : 0 < E) (hC : 0 < C) (hσ : ∀ i, q * σ i < E)
    (hlead : (∑ i, quadraticCost q d E (σ i) (lineOrd R (ω i) (y i))) <
      6 * (R.natDegree : ℤ) * U * E)
    (S : Finset F) (P : F → F[X]) (A : F → Finset ι) (a : F → ℕ)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ D)
    (hcurve : ∀ z ∈ S, triEval R z (P z) = 0)
    (hderiv : ∀ z ∈ S, derivativeAlong R (P z) z ≠ 0)
    (hμ : ∀ z ∈ S, ∀ i ∈ A z, 1 ≤ lineOrd R (ω i) (y i))
    (hmatch : ∀ z ∈ S, ∀ i ∈ A z, (P z).eval (ω i) = (y i).eval z)
    (hb : ∀ z ∈ S, 0 < bias σ (A z) U)
    (hslope : ∀ z ∈ S, 2 * (a z : ℤ) * normalDefect R ω y (A z) w D ≤
      C * bias σ (A z) U) :
    ∑ z ∈ S, a z ≤ R.natDegree * C * E := by
  classical
  let μ : ι → ℕ := fun i => lineOrd R (ω i) (y i)
  have hqC : ∀ i, q * (C * σ i) < C * E := by
    intro i
    simpa [Nat.mul_left_comm] using Nat.mul_lt_mul_of_pos_left (hσ i) hC
  have hscaled : (∑ i, quadraticCost q d (C * E) (C * σ i) (μ i)) <
      6 * (R.natDegree : ℤ) * (C * U) * (C * E) := by
    have heq : ∀ i, quadraticCost q d (C * E) (C * σ i) (μ i) =
        (C : ℤ) ^ 2 * quadraticCost q d E (σ i) (μ i) := by
      intro i
      unfold quadraticCost
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun i _ => heq i), ← Finset.mul_sum]
    have hh := mul_lt_mul_of_pos_left hlead (show 0 < (C : ℤ) ^ 2 by positivity)
    convert hh using 1 <;> push_cast <;> ring
  let B := (R.natDegree - 1) * d
  obtain ⟨T, hTB, hT, hde, hdim⟩ := exists_dimension_scale D q d R.natDegree
    (C * U) (C * E) (B + 1) (fun i => C * σ i) μ
    (Nat.mul_pos hC hU) (Nat.mul_pos hC hE) hqC hscaled
  let m := T * ∑ z ∈ S, a z
  have hN : ∀ z ∈ S, 0 ≤ normalDefect R ω y (A z) w D := by
    intro z hz
    exact normal_defect_nonneg R (P z) z D w hRw (hP z hz) (hderiv z hz) ω y (A z) μ
      (fun i _ => ordGE_lineOrd R (ω i) (y i)) (hmatch z hz)
  have hc := forced_orders_of_dimension R hirr D w (T * (C * U)) q (T * (C * E)) d m
    hRw hRyz hde ω y hy (fun i => T * (C * σ i)) hdim S P A (fun z => T * a z)
    hP hcurve hderiv (fun z hz => ?_) hμ hmatch (fun z hz ρ hρ => ?_)
  · rw [← Finset.mul_sum] at hc
    change T * (∑ z ∈ S, a z) ≤ B + R.natDegree * (T * (C * E)) at hc
    rw [show R.natDegree * (T * (C * E)) = T * (R.natDegree * C * E) by ring] at hc
    by_contra hn
    have hstep : R.natDegree * C * E + 1 ≤ ∑ z ∈ S, a z := by omega
    have hmul := Nat.mul_le_mul_left T hstep
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · have hsingle : a z ≤ ∑ z ∈ S, a z := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hz
    have hh := Nat.mul_le_mul_left T hsingle
    dsimp [m]
    omega
  · have heq : (∑ i ∈ A z, ((T * (C * σ i) : ℕ) : ℤ)) - (T * (C * U) : ℕ) =
        (T : ℤ) * C * bias σ (A z) U := by
      unfold bias
      simp only [Nat.cast_mul, ← Finset.mul_sum]
      ring
    rw [heq]
    exact scaled_forcing (normalDefect R ω y (A z) w D) (bias σ (A z) U)
      C T (a z) ρ (hN z hz) (hb z hz) hC hT (hslope z hz) hρ

end P64C6Bessel
end ProximityPrize.SubmissionBinaryLower

end Merged_P64C6Bessel
