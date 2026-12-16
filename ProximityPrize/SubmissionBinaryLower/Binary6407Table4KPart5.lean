import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4NonK
set_option Elab.async false

-- merged module Binary6407Table4KPart0
section Merged_Binary6407Table4KPart0

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6407T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6407Table4K

open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6407IntFarkas B6407T4Rows B6401Char2ODE B6407Table4Common B6407Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index



/-! ### Part 1: Shared Local Helpers (`rootMultiplicity_comp_X_sq_map`, `minimal_fourth_pow_denom`, `mbad` STEP, Wronskian & Triangle) -/














/-! ### Part 2: Exact `K ≠ 0` Structural Package (`KerD45KData`) -/

/-- Exact algebraic decomposition for `S.P0 = 0 ∧ S.M21 ≠ 0` (works for BOTH `S.R ≠ 0` and `S.R = 0`). -/
structure KerD45KData {D : KerD45Data} (S : KerD45Syzygy D) where
  p1 : Fld[X]
  q1 : Fld[X]
  K1 : Fld[X]
  Lam1 : Fld[X]
  P1s : Fld[X]
  C1s : Fld[X]
  B1s : Fld[X]
  M20s : Fld[X]
  M0s : Fld[X]
  g2t : Fld[X]
  R1 : Fld[X]
  hp_fac : S.p = S.D2 * p1
  hq_fac : S.q = S.D2 * q1
  hp1_ne : p1 ≠ 0
  hp1_q1_cop : IsCoprime p1 q1
  hD2_q1_cop : IsCoprime S.D2 q1
  hK1_ne : K1 ≠ 0
  hLam1_ne : Lam1 ≠ 0
  hP1s : D.Pj 1 = K1 * P1s
  hC1s : D.Cj 1 = K1 * C1s
  hB1s : D.Bj 1 = K1 * B1s
  hstar_cop : ∀ d : Fld[X], d ∣ P1s → d ∣ C1s → d ∣ B1s → IsUnit d
  hM21_fac : S.M21 = S.D2 ^ 2 * p1 ^ 4 * K1 * Lam1
  hM10_fac : S.M10 = q1 ^ 2 * K1 * Lam1
  hM20_fac : S.M20 = Lam1 * M20s
  hM0s_def : M0s = M20s + S.D2 * p1 ^ 2 * q1 * K1
  hM0s_ne : M0s ≠ 0
  hg2t_def : g2t = C1s.comp (X ^ 2) + X * B1s.comp (X ^ 2)
  hg1_fac : D.gj 1 = K1.comp (X ^ 2) * g2t
  hQ2_fac : S.Q2 = (Lam1 * M0s) ^ 2
  hR_fac : S.R = S.D1 * R1
  hR1_sq : R1 ^ 2 = q1.comp (X ^ 2)
  hr21_p : D.Cj 2 * B1s + C1s * D.Bj 2 = S.p * (S.D2 ^ 2 * p1 ^ 4 * Lam1)
  hplucker : S.D2.comp (X ^ 2) ^ 2 * p1.comp (X ^ 2) ^ 4 * D.gj 0 +
      M20s.comp (X ^ 2) * g2t + q1.comp (X ^ 2) ^ 2 * D.gj 2 = 0
  hH1_fac : S.H1 = S.D1 ^ 4 * M0s.comp (X ^ 2) * g2t
  hg2t_ne : g2t ≠ 0
  hg1_ne : D.gj 1 ≠ 0
  hResY_fac : D.ResY = S.D1 ^ 4 * Lam1.comp (X ^ 2) ^ 4 * M0s.comp (X ^ 2) ^ 5 * g2t
  hD1_dvd_g2t : S.D1 ∣ g2t
  hwr_g2t_g2 : (g2t * D.gj 2).derivative = S.D1 ^ 6 * p1.comp (X ^ 2) ^ 5 * Lam1.comp (X ^ 2)
  h4term_y0 : ∀ y0 : Fld,
      let Uy0 := S.p.comp (X ^ 2) * C y0 + S.R
      let U1_y0 := S.D1 * p1.comp (X ^ 2) * C y0 + R1
      M0s.comp (X ^ 2) * g2t +
        S.D1 ^ 4 * p1.comp (X ^ 2) ^ 4 * (D.gj 0 + C (y0 ^ 2) * D.gj 1 + C (y0 ^ 4) * D.gj 2) +
        p1.comp (X ^ 2) ^ 2 * Uy0 ^ 2 * D.gj 1 = D.gj 2 * U1_y0 ^ 4
  hLam1_d2_id : ∀ y0 : Fld,
      S.c * (q1 + C (y0 ^ 2) * S.D2 * p1 ^ 2) ^ 2 * Lam1 =
        D.A0sh y0 0 * B1s + (P1s + C y0 * B1s) * D.Bsh y0 0

/-- Construct `KerD45KData S` from `S.P0 = 0` and `S.M21 ≠ 0`! -/
noncomputable def mkKerD45KData {D : KerD45Data} (S : KerD45Syzygy D)
    (hP0 : S.P0 = 0) (hM21 : S.M21 ≠ 0) : KerD45KData S := by
  let p1 : Fld[X] := S.p / S.D2
  let q1 : Fld[X] := S.q / S.D2
  have hp_fac : S.p = S.D2 * p1 := (EuclideanDomain.mul_div_cancel' S.D2_ne_zero S.D2_dvd_p).symm
  have hq_fac : S.q = S.D2 * q1 := (EuclideanDomain.mul_div_cancel' S.D2_ne_zero S.D2_dvd_q).symm
  have hp1_ne : p1 ≠ 0 := by intro h0; rw [h0, mul_zero] at hp_fac; exact S.hp hp_fac
  have hp1_q1_cop : IsCoprime p1 q1 := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab S.p S.q
    refine ⟨EuclideanDomain.gcdA S.p S.q, EuclideanDomain.gcdB S.p S.q, ?_⟩
    apply mul_left_cancel₀ S.D2_ne_zero
    calc S.D2 * (EuclideanDomain.gcdA S.p S.q * p1 + EuclideanDomain.gcdB S.p S.q * q1)
        = (S.D2 * p1) * EuclideanDomain.gcdA S.p S.q + (S.D2 * q1) * EuclideanDomain.gcdB S.p S.q := by ring
      _ = S.p * EuclideanDomain.gcdA S.p S.q + S.q * EuclideanDomain.gcdB S.p S.q := by rw [← hp_fac, ← hq_fac]
      _ = S.D2 := hbez.symm
      _ = S.D2 * 1 := (mul_one S.D2).symm
  have hD2_q1_cop : IsCoprime S.D2 q1 := S.D2_coprime_q_div_D2
  have hD2p1_q1_cop : IsCoprime (S.D2 ^ 2 * p1 ^ 4) (q1 ^ 2) :=
    (hD2_q1_cop.pow_left.mul_left hp1_q1_cop.pow_left).pow_right
  have hP0_red : S.D2 ^ 2 * p1 ^ 4 * S.M10 = q1 ^ 2 * S.M21 := by
    have h := hP0; unfold KerD45Syzygy.P0 at h
    have hadd := congrArg (· + S.q ^ 2 * S.M21) h
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add, hp_fac, hq_fac] at hadd
    apply mul_left_cancel₀ (pow_ne_zero 2 S.D2_ne_zero)
    calc S.D2 ^ 2 * (S.D2 ^ 2 * p1 ^ 4 * S.M10) = (S.D2 * p1) ^ 4 * S.M10 := by ring
      _ = (S.D2 * q1) ^ 2 * S.M21 := hadd
      _ = S.D2 ^ 2 * (q1 ^ 2 * S.M21) := by ring
  have hK_ex : ∃ K : Fld[X], S.M21 = S.D2 ^ 2 * p1 ^ 4 * K :=
    hD2p1_q1_cop.dvd_of_dvd_mul_left ⟨S.M10, hP0_red.symm⟩
  let K : Fld[X] := Classical.choose hK_ex
  have hM21_K : S.M21 = S.D2 ^ 2 * p1 ^ 4 * K := Classical.choose_spec hK_ex
  have hK_ne : K ≠ 0 := by intro h0; rw [h0, mul_zero] at hM21_K; exact hM21 hM21_K
  have hM10_K : S.M10 = q1 ^ 2 * K := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 S.D2_ne_zero) (pow_ne_zero 4 hp1_ne))
    rw [hP0_red, hM21_K]; ring
  let K1 : Fld[X] := EuclideanDomain.gcd (D.Pj 1) (EuclideanDomain.gcd (D.Cj 1) (D.Bj 1))
  have hK1_eq : K1 = EuclideanDomain.gcd (D.Pj 1) (EuclideanDomain.gcd (D.Cj 1) (D.Bj 1)) := rfl
  have hK1_ne : K1 ≠ 0 := by
    intro h0; rw [hK1_eq] at h0
    have h1 := EuclideanDomain.gcd_eq_zero_iff.mp h0
    have h2 := EuclideanDomain.gcd_eq_zero_iff.mp h1.2
    have hm := S.p_mul_M21; rw [h2.1, h2.2, mul_zero, zero_mul, add_zero] at hm
    exact mul_ne_zero S.hp hM21 hm
  have hP1s_ex : K1 ∣ D.Pj 1 := by rw [hK1_eq]; exact EuclideanDomain.gcd_dvd_left (D.Pj 1) (EuclideanDomain.gcd (D.Cj 1) (D.Bj 1))
  have hC1s_ex : K1 ∣ D.Cj 1 := by rw [hK1_eq]; exact (EuclideanDomain.gcd_dvd_right (D.Pj 1) (EuclideanDomain.gcd (D.Cj 1) (D.Bj 1))).trans (EuclideanDomain.gcd_dvd_left (D.Cj 1) (D.Bj 1))
  have hB1s_ex : K1 ∣ D.Bj 1 := by rw [hK1_eq]; exact (EuclideanDomain.gcd_dvd_right (D.Pj 1) (EuclideanDomain.gcd (D.Cj 1) (D.Bj 1))).trans (EuclideanDomain.gcd_dvd_right (D.Cj 1) (D.Bj 1))
  let P1s := Classical.choose hP1s_ex
  let C1s := Classical.choose hC1s_ex
  let B1s := Classical.choose hB1s_ex
  have hP1s : D.Pj 1 = K1 * P1s := Classical.choose_spec hP1s_ex
  have hC1s : D.Cj 1 = K1 * C1s := Classical.choose_spec hC1s_ex
  have hB1s : D.Bj 1 = K1 * B1s := Classical.choose_spec hB1s_ex
  have hstar_cop : ∀ d : Fld[X], d ∣ P1s → d ∣ C1s → d ∣ B1s → IsUnit d := by
    intro d h1 h2 h3
    have hd : K1 * d ∣ K1 := by
      conv_rhs => rw [hK1_eq]
      apply EuclideanDomain.dvd_gcd
      · rw [hP1s]; exact mul_dvd_mul_left K1 h1
      · apply EuclideanDomain.dvd_gcd
        · rw [hC1s]; exact mul_dvd_mul_left K1 h2
        · rw [hB1s]; exact mul_dvd_mul_left K1 h3
    rcases hd with ⟨u, hu⟩
    exact isUnit_iff_exists_inv.mpr ⟨u, mul_left_cancel₀ hK1_ne (by calc K1 * (d * u) = K1 * d * u := by ring
      _ = K1 := hu.symm
      _ = K1 * 1 := (mul_one K1).symm)⟩
  have hdvd_of_pcb : ∀ {a W : Fld[X]}, a ∣ S.p * W → a ∣ S.c * W → a ∣ S.b * W → a ∣ W := by
    intro a W h1 h2 h3
    by_cases ha : a = 0
    · subst ha; simp at h1; exact ⟨0, by rw [mul_zero]; exact h1.resolve_left S.hp⟩
    · obtain ⟨g, hg_eq⟩ : ∃ g : Fld[X], g = EuclideanDomain.gcd a W := ⟨_, rfl⟩
      have hg_ne : g ≠ 0 := fun h0 => ha (EuclideanDomain.gcd_eq_zero_iff.mp (hg_eq ▸ h0)).1
      rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_left a W) with ⟨a', ha'⟩
      rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_right a W) with ⟨W', hW'⟩
      have hcop : IsCoprime a' W' := by
        have hbez : g = a * EuclideanDomain.gcdA a W + W * EuclideanDomain.gcdB a W :=
          hg_eq.trans (EuclideanDomain.gcd_eq_gcd_ab a W)
        refine ⟨EuclideanDomain.gcdA a W, EuclideanDomain.gcdB a W, ?_⟩
        apply mul_left_cancel₀ hg_ne
        calc g * (EuclideanDomain.gcdA a W * a' + EuclideanDomain.gcdB a W * W')
            = (g * a') * EuclideanDomain.gcdA a W + (g * W') * EuclideanDomain.gcdB a W := by ring
          _ = a * EuclideanDomain.gcdA a W + W * EuclideanDomain.gcdB a W := by rw [← ha', ← hW']
          _ = g := hbez.symm
          _ = g * 1 := (mul_one g).symm
      have hd_one : ∀ {y : Fld[X]}, a ∣ y * W → a' ∣ y := fun {y} hy => by
        rcases hy with ⟨w, hw⟩
        exact hcop.dvd_of_dvd_mul_right ⟨w, mul_left_cancel₀ hg_ne (by calc g * (y * W') = y * (g * W') := by ring
          _ = y * W := by rw [← hW']
          _ = a * w := hw
          _ = g * (a' * w) := by rw [ha']; ring)⟩
      obtain ⟨u, hu'⟩ := S.hcop a' (hd_one h1) (hd_one h2) (hd_one h3)
      refine ⟨(u⁻¹ : Fld[X]ˣ) * W', ?_⟩
      calc W = g * W' := hW'
        _ = g * (↑u * ↑u⁻¹) * W' := by rw [Units.mul_inv, mul_one]
        _ = (g * ↑u) * (↑u⁻¹ * W') := by ring
        _ = a * (↑u⁻¹ * W') := by rw [hu', ← ha']
  have hK1_dvd_M21 : K1 ∣ S.M21 := hdvd_of_pcb
    (by rw [S.p_mul_M21, hC1s, hB1s]; exact ⟨D.Cj 2 * B1s + C1s * D.Bj 2, by ring⟩)
    (by rw [S.c_mul_M21, hP1s, hB1s]; exact ⟨D.Pj 2 * B1s + P1s * D.Bj 2, by ring⟩)
    (by rw [S.b_mul_M21, hP1s, hC1s]; exact ⟨D.Pj 2 * C1s + P1s * D.Cj 2, by ring⟩)
  have hK1_dvd_M10 : K1 ∣ S.M10 := hdvd_of_pcb
    (by rw [S.p_mul_M10, hC1s, hB1s]; exact ⟨C1s * D.Bj 0 + D.Cj 0 * B1s, by ring⟩)
    (by rw [S.c_mul_M10, hP1s, hB1s]; exact ⟨P1s * D.Bj 0 + D.Pj 0 * B1s, by ring⟩)
    (by rw [S.b_mul_M10, hP1s, hC1s]; exact ⟨P1s * D.Cj 0 + D.Pj 0 * C1s, by ring⟩)
  have hK1_dvd_K : K1 ∣ K := by
    rcases hD2p1_q1_cop with ⟨u, v, huv⟩
    have h1 : K1 ∣ u * S.M21 + v * S.M10 := dvd_add (dvd_mul_of_dvd_right hK1_dvd_M21 u) (dvd_mul_of_dvd_right hK1_dvd_M10 v)
    rw [hM21_K, hM10_K, show u * (S.D2 ^ 2 * p1 ^ 4 * K) + v * (q1 ^ 2 * K) =
      (u * (S.D2 ^ 2 * p1 ^ 4) + v * q1 ^ 2) * K by ring, huv, one_mul] at h1
    exact h1
  let Lam1 := Classical.choose hK1_dvd_K
  have hK_fac : K = K1 * Lam1 := Classical.choose_spec hK1_dvd_K
  have hLam1_ne : Lam1 ≠ 0 := by intro h0; rw [h0, mul_zero] at hK_fac; exact hK_ne hK_fac
  have hM21_fac : S.M21 = S.D2 ^ 2 * p1 ^ 4 * K1 * Lam1 := by rw [hM21_K, hK_fac]; ring
  have hM10_fac : S.M10 = q1 ^ 2 * K1 * Lam1 := by rw [hM10_K, hK_fac]; ring
  have hr21_p : D.Cj 2 * B1s + C1s * D.Bj 2 = S.p * (S.D2 ^ 2 * p1 ^ 4 * Lam1) :=
    mul_left_cancel₀ hK1_ne (by calc K1 * (D.Cj 2 * B1s + C1s * D.Bj 2) = D.Cj 2 * (K1 * B1s) + (K1 * C1s) * D.Bj 2 := by ring
      _ = S.p * S.M21 := by rw [← hB1s, ← hC1s, ← S.p_mul_M21]
      _ = K1 * (S.p * (S.D2 ^ 2 * p1 ^ 4 * Lam1)) := by rw [hM21_fac]; ring)
  have hr21_c : D.Pj 2 * B1s + P1s * D.Bj 2 = S.c * (S.D2 ^ 2 * p1 ^ 4 * Lam1) :=
    mul_left_cancel₀ hK1_ne (by calc K1 * (D.Pj 2 * B1s + P1s * D.Bj 2) = D.Pj 2 * (K1 * B1s) + (K1 * P1s) * D.Bj 2 := by ring
      _ = S.c * S.M21 := by rw [← hB1s, ← hP1s, ← S.c_mul_M21]
      _ = K1 * (S.c * (S.D2 ^ 2 * p1 ^ 4 * Lam1)) := by rw [hM21_fac]; ring)
  have hr21_b : D.Pj 2 * C1s + P1s * D.Cj 2 = S.b * (S.D2 ^ 2 * p1 ^ 4 * Lam1) :=
    mul_left_cancel₀ hK1_ne (by calc K1 * (D.Pj 2 * C1s + P1s * D.Cj 2) = D.Pj 2 * (K1 * C1s) + (K1 * P1s) * D.Cj 2 := by ring
      _ = S.b * S.M21 := by rw [← hC1s, ← hP1s, ← S.b_mul_M21]
      _ = K1 * (S.b * (S.D2 ^ 2 * p1 ^ 4 * Lam1)) := by rw [hM21_fac]; ring)
  have hr10_p : C1s * D.Bj 0 + D.Cj 0 * B1s = S.p * (q1 ^ 2 * Lam1) :=
    mul_left_cancel₀ hK1_ne (by calc K1 * (C1s * D.Bj 0 + D.Cj 0 * B1s) = (K1 * C1s) * D.Bj 0 + D.Cj 0 * (K1 * B1s) := by ring
      _ = S.p * S.M10 := by rw [← hB1s, ← hC1s, ← S.p_mul_M10]
      _ = K1 * (S.p * (q1 ^ 2 * Lam1)) := by rw [hM10_fac]; ring)
  have hr10_c : P1s * D.Bj 0 + D.Pj 0 * B1s = S.c * (q1 ^ 2 * Lam1) :=
    mul_left_cancel₀ hK1_ne (by calc K1 * (P1s * D.Bj 0 + D.Pj 0 * B1s) = (K1 * P1s) * D.Bj 0 + D.Pj 0 * (K1 * B1s) := by ring
      _ = S.c * S.M10 := by rw [← hB1s, ← hP1s, ← S.c_mul_M10]
      _ = K1 * (S.c * (q1 ^ 2 * Lam1)) := by rw [hM10_fac]; ring)
  have hr10_b : P1s * D.Cj 0 + D.Pj 0 * C1s = S.b * (q1 ^ 2 * Lam1) :=
    mul_left_cancel₀ hK1_ne (by calc K1 * (P1s * D.Cj 0 + D.Pj 0 * C1s) = (K1 * P1s) * D.Cj 0 + D.Pj 0 * (K1 * C1s) := by ring
      _ = S.b * S.M10 := by rw [← hC1s, ← hP1s, ← S.b_mul_M10]
      _ = K1 * (S.b * (q1 ^ 2 * Lam1)) := by rw [hM10_fac]; ring)
  have hsyz1s : S.p * P1s + S.c * C1s + S.b * B1s = 0 :=
    mul_left_cancel₀ hK1_ne (by calc K1 * (S.p * P1s + S.c * C1s + S.b * B1s)
        = S.p * (K1 * P1s) + S.c * (K1 * C1s) + S.b * (K1 * B1s) := by ring
      _ = 0 := by rw [← hP1s, ← hC1s, ← hB1s]; exact S.hsyz 1
      _ = K1 * 0 := (mul_zero K1).symm)
  have hLam1_dvd_M20 : Lam1 ∣ S.M20 := by
    have hC : Lam1 ∣ C1s * S.M20 := by
      refine ⟨D.Cj 2 * q1 ^ 2 + D.Cj 0 * (S.D2 ^ 2 * p1 ^ 4), mul_left_cancel₀ S.hp ?_⟩
      have hz := CharTwo.add_self_eq_zero (D.Cj 2 * D.Cj 0 * B1s)
      calc S.p * (C1s * S.M20) = C1s * (S.p * S.M20) := by ring
        _ = C1s * (D.Cj 2 * D.Bj 0 + D.Cj 0 * D.Bj 2) := by rw [S.p_mul_M20]
        _ = D.Cj 2 * (C1s * D.Bj 0 + D.Cj 0 * B1s) + D.Cj 0 * (D.Cj 2 * B1s + C1s * D.Bj 2) := by linear_combination -hz
        _ = S.p * (Lam1 * (D.Cj 2 * q1 ^ 2 + D.Cj 0 * (S.D2 ^ 2 * p1 ^ 4))) := by rw [hr10_p, hr21_p]; ring
    have hB : Lam1 ∣ B1s * S.M20 := by
      refine ⟨D.Bj 2 * q1 ^ 2 + D.Bj 0 * (S.D2 ^ 2 * p1 ^ 4), mul_left_cancel₀ S.hp ?_⟩
      have hz := CharTwo.add_self_eq_zero (C1s * D.Bj 2 * D.Bj 0)
      calc S.p * (B1s * S.M20) = B1s * (S.p * S.M20) := by ring
        _ = B1s * (D.Cj 2 * D.Bj 0 + D.Cj 0 * D.Bj 2) := by rw [S.p_mul_M20]
        _ = D.Bj 0 * (D.Cj 2 * B1s + C1s * D.Bj 2) + D.Bj 2 * (C1s * D.Bj 0 + D.Cj 0 * B1s) := by linear_combination -hz
        _ = S.p * (Lam1 * (D.Bj 2 * q1 ^ 2 + D.Bj 0 * (S.D2 ^ 2 * p1 ^ 4))) := by rw [hr10_p, hr21_p]; ring
    have hP : Lam1 ∣ P1s * S.M20 := by
      apply hdvd_of_pcb
      · have hpP : S.p * P1s = S.c * C1s + S.b * B1s := by
          have hadd := congrArg (· + (S.c * C1s + S.b * B1s)) hsyz1s
          have hz := CharTwo.add_self_eq_zero (S.c * C1s + S.b * B1s)
          linear_combination hadd - hz
        rw [← mul_assoc, hpP, add_mul, mul_assoc, mul_assoc]
        exact dvd_add (dvd_mul_of_dvd_right hC S.c) (dvd_mul_of_dvd_right hB S.b)
      · refine ⟨S.c * (D.Pj 2 * q1 ^ 2 + D.Pj 0 * (S.D2 ^ 2 * p1 ^ 4)), ?_⟩
        have hz := CharTwo.add_self_eq_zero (D.Pj 2 * D.Pj 0 * B1s)
        calc S.c * (P1s * S.M20) = P1s * (S.c * S.M20) := by ring
          _ = P1s * (D.Pj 2 * D.Bj 0 + D.Pj 0 * D.Bj 2) := by rw [S.c_mul_M20]
          _ = D.Pj 2 * (P1s * D.Bj 0 + D.Pj 0 * B1s) + D.Pj 0 * (D.Pj 2 * B1s + P1s * D.Bj 2) := by linear_combination -hz
          _ = Lam1 * (S.c * (D.Pj 2 * q1 ^ 2 + D.Pj 0 * (S.D2 ^ 2 * p1 ^ 4))) := by rw [hr10_c, hr21_c]; ring
      · refine ⟨S.b * (D.Pj 2 * q1 ^ 2 + D.Pj 0 * (S.D2 ^ 2 * p1 ^ 4)), ?_⟩
        have hz := CharTwo.add_self_eq_zero (D.Pj 2 * D.Pj 0 * C1s)
        calc S.b * (P1s * S.M20) = P1s * (S.b * S.M20) := by ring
          _ = P1s * (D.Pj 2 * D.Cj 0 + D.Pj 0 * D.Cj 2) := by rw [S.b_mul_M20]
          _ = D.Pj 2 * (P1s * D.Cj 0 + D.Pj 0 * C1s) + D.Pj 0 * (D.Pj 2 * C1s + P1s * D.Cj 2) := by linear_combination -hz
          _ = Lam1 * (S.b * (D.Pj 2 * q1 ^ 2 + D.Pj 0 * (S.D2 ^ 2 * p1 ^ 4))) := by rw [hr10_b, hr21_b]; ring
    obtain ⟨g, hg_eq⟩ : ∃ g : Fld[X], g = EuclideanDomain.gcd Lam1 S.M20 := ⟨_, rfl⟩
    have hg_ne : g ≠ 0 := fun h0 => hLam1_ne (EuclideanDomain.gcd_eq_zero_iff.mp (hg_eq ▸ h0)).1
    rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_left Lam1 S.M20) with ⟨L', hL'⟩
    rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_right Lam1 S.M20) with ⟨M', hM'⟩
    have hcop : IsCoprime L' M' := by
      have hbez : g = Lam1 * EuclideanDomain.gcdA Lam1 S.M20 + S.M20 * EuclideanDomain.gcdB Lam1 S.M20 :=
        hg_eq.trans (EuclideanDomain.gcd_eq_gcd_ab Lam1 S.M20)
      refine ⟨EuclideanDomain.gcdA Lam1 S.M20, EuclideanDomain.gcdB Lam1 S.M20, ?_⟩
      apply mul_left_cancel₀ hg_ne
      calc g * (EuclideanDomain.gcdA Lam1 S.M20 * L' + EuclideanDomain.gcdB Lam1 S.M20 * M')
          = (g * L') * EuclideanDomain.gcdA Lam1 S.M20 + (g * M') * EuclideanDomain.gcdB Lam1 S.M20 := by ring
        _ = Lam1 * EuclideanDomain.gcdA Lam1 S.M20 + S.M20 * EuclideanDomain.gcdB Lam1 S.M20 := by rw [← hL', ← hM']
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    have hd_one : ∀ {y : Fld[X]}, Lam1 ∣ y * S.M20 → L' ∣ y := fun {y} hy => by
      rcases hy with ⟨w, hw⟩
      exact hcop.dvd_of_dvd_mul_right ⟨w, mul_left_cancel₀ hg_ne (by calc g * (y * M') = y * (g * M') := by ring
        _ = y * S.M20 := by rw [← hM']
        _ = Lam1 * w := hw
        _ = g * (L' * w) := by rw [hL']; ring)⟩
    obtain ⟨u, hu⟩ := hstar_cop L' (hd_one hP) (hd_one hC) (hd_one hB)
    refine ⟨(u⁻¹ : Fld[X]ˣ) * M', ?_⟩
    calc S.M20 = g * M' := hM'
      _ = g * (↑u * ↑u⁻¹) * M' := by rw [Units.mul_inv, mul_one]
      _ = (g * ↑u) * (↑u⁻¹ * M') := by ring
      _ = Lam1 * (↑u⁻¹ * M') := by rw [hu, ← hL']
  let M20s := Classical.choose hLam1_dvd_M20
  have hM20_fac : S.M20 = Lam1 * M20s := Classical.choose_spec hLam1_dvd_M20
  let M0s : Fld[X] := M20s + S.D2 * p1 ^ 2 * q1 * K1
  let g2t : Fld[X] := C1s.comp (X ^ 2) + X * B1s.comp (X ^ 2)
  have hg1_fac : D.gj 1 = K1.comp (X ^ 2) * g2t := by
    unfold KerD45Data.gj; dsimp [g2t]; rw [hC1s, hB1s, mul_comp, mul_comp]; ring
  have hQ2_fac : S.Q2 = (Lam1 * M0s) ^ 2 := by
    unfold KerD45Syzygy.Q2; dsimp [M0s]; rw [hM20_fac, hM21_fac, hM10_fac]
    have h2 : (2 : Fld[X]) = 0 := CharTwo.two_eq_zero
    calc (Lam1 * M20s) ^ 2 + S.D2 ^ 2 * p1 ^ 4 * K1 * Lam1 * (q1 ^ 2 * K1 * Lam1)
        = (Lam1 * M20s) ^ 2 + 2 * (Lam1 * M20s) * (Lam1 * (S.D2 * p1 ^ 2 * q1 * K1)) +
            (Lam1 * (S.D2 * p1 ^ 2 * q1 * K1)) ^ 2 := by rw [h2]; ring
      _ = (Lam1 * (M20s + S.D2 * p1 ^ 2 * q1 * K1)) ^ 2 := by ring
  have hM0s_ne : M0s ≠ 0 := by
    intro h0; apply S.Q2_ne_zero; rw [hQ2_fac, h0, mul_zero, zero_pow (by norm_num)]
  let R1 : Fld[X] := Classical.choose S.D1_dvd_R
  have hR_fac : S.R = S.D1 * R1 := Classical.choose_spec S.D1_dvd_R
  have hR1_sq : R1 ^ 2 = q1.comp (X ^ 2) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 S.D1_ne_zero)
    calc S.D1 ^ 2 * R1 ^ 2 = (S.D1 * R1) ^ 2 := by ring
      _ = S.R ^ 2 := by rw [← hR_fac]
      _ = S.q.comp (X ^ 2) := S.q_comp_X_sq.symm
      _ = S.D2.comp (X ^ 2) * q1.comp (X ^ 2) := by rw [hq_fac, mul_comp]
      _ = S.D1 ^ 2 * q1.comp (X ^ 2) := by rw [S.D1_sq]
  have hplucker : S.D2.comp (X ^ 2) ^ 2 * p1.comp (X ^ 2) ^ 4 * D.gj 0 +
      M20s.comp (X ^ 2) * g2t + q1.comp (X ^ 2) ^ 2 * D.gj 2 = 0 := by
    have hC0 : S.D2 ^ 2 * p1 ^ 4 * D.Cj 0 + M20s * C1s + q1 ^ 2 * D.Cj 2 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero S.hp (mul_ne_zero hK1_ne hLam1_ne))
      rw [mul_zero]
      have hz1 := CharTwo.add_self_eq_zero (D.Cj 2 * D.Cj 0 * D.Bj 1)
      have hz2 := CharTwo.add_self_eq_zero (D.Cj 1 * D.Cj 0 * D.Bj 2)
      have hz3 := CharTwo.add_self_eq_zero (D.Cj 2 * D.Cj 1 * D.Bj 0)
      calc S.p * (K1 * Lam1) * (S.D2 ^ 2 * p1 ^ 4 * D.Cj 0 + M20s * C1s + q1 ^ 2 * D.Cj 2)
          = (S.p * (S.D2 ^ 2 * p1 ^ 4 * K1 * Lam1)) * D.Cj 0 +
            (S.p * (Lam1 * M20s)) * (K1 * C1s) + (S.p * (q1 ^ 2 * K1 * Lam1)) * D.Cj 2 := by ring
        _ = (S.p * S.M21) * D.Cj 0 + (S.p * S.M20) * D.Cj 1 + (S.p * S.M10) * D.Cj 2 := by
            rw [← hM21_fac, ← hM20_fac, ← hC1s, ← hM10_fac]
        _ = (D.Cj 2 * D.Bj 1 + D.Cj 1 * D.Bj 2) * D.Cj 0 +
            (D.Cj 2 * D.Bj 0 + D.Cj 0 * D.Bj 2) * D.Cj 1 +
            (D.Cj 1 * D.Bj 0 + D.Cj 0 * D.Bj 1) * D.Cj 2 := by
            rw [S.p_mul_M21, S.p_mul_M20, S.p_mul_M10]
        _ = 0 := by linear_combination hz1 + hz2 + hz3
    have hB0 : S.D2 ^ 2 * p1 ^ 4 * D.Bj 0 + M20s * B1s + q1 ^ 2 * D.Bj 2 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero S.hp (mul_ne_zero hK1_ne hLam1_ne))
      rw [mul_zero]
      have hz1 := CharTwo.add_self_eq_zero (D.Cj 2 * D.Bj 1 * D.Bj 0)
      have hz2 := CharTwo.add_self_eq_zero (D.Cj 1 * D.Bj 2 * D.Bj 0)
      have hz3 := CharTwo.add_self_eq_zero (D.Cj 0 * D.Bj 2 * D.Bj 1)
      calc S.p * (K1 * Lam1) * (S.D2 ^ 2 * p1 ^ 4 * D.Bj 0 + M20s * B1s + q1 ^ 2 * D.Bj 2)
          = (S.p * (S.D2 ^ 2 * p1 ^ 4 * K1 * Lam1)) * D.Bj 0 +
            (S.p * (Lam1 * M20s)) * (K1 * B1s) + (S.p * (q1 ^ 2 * K1 * Lam1)) * D.Bj 2 := by ring
        _ = (S.p * S.M21) * D.Bj 0 + (S.p * S.M20) * D.Bj 1 + (S.p * S.M10) * D.Bj 2 := by
            rw [← hM21_fac, ← hM20_fac, ← hB1s, ← hM10_fac]
        _ = (D.Cj 2 * D.Bj 1 + D.Cj 1 * D.Bj 2) * D.Bj 0 +
            (D.Cj 2 * D.Bj 0 + D.Cj 0 * D.Bj 2) * D.Bj 1 +
            (D.Cj 1 * D.Bj 0 + D.Cj 0 * D.Bj 1) * D.Bj 2 := by
            rw [S.p_mul_M21, S.p_mul_M20, S.p_mul_M10]
        _ = 0 := by linear_combination hz1 + hz2 + hz3
    have hCc := congrArg (fun f : Fld[X] => f.comp (X ^ 2)) hC0
    have hBc := congrArg (fun f : Fld[X] => f.comp (X ^ 2)) hB0
    simp only [add_comp, mul_comp, pow_comp, zero_comp] at hCc hBc
    unfold KerD45Data.gj; dsimp [g2t]
    linear_combination hCc + X * hBc
  have hH1_fac : S.H1 = S.D1 ^ 4 * M0s.comp (X ^ 2) * g2t := by
    unfold KerD45Syzygy.H1
    have hp_c : S.p.comp (X ^ 2) = S.D1 ^ 2 * p1.comp (X ^ 2) := by
      rw [hp_fac, mul_comp, ← S.D1_sq]
    have hR_c : S.R ^ 2 = S.D1 ^ 2 * q1.comp (X ^ 2) := by
      rw [← S.q_comp_X_sq, hq_fac, mul_comp, ← S.D1_sq]
    have hR4_c : S.R ^ 4 = S.D1 ^ 4 * q1.comp (X ^ 2) ^ 2 := by
      calc S.R ^ 4 = (S.R ^ 2) ^ 2 := by ring
        _ = (S.D1 ^ 2 * q1.comp (X ^ 2)) ^ 2 := by rw [hR_c]
        _ = S.D1 ^ 4 * q1.comp (X ^ 2) ^ 2 := by ring
    have hpl' : S.D1 ^ 4 * p1.comp (X ^ 2) ^ 4 * D.gj 0 + q1.comp (X ^ 2) ^ 2 * D.gj 2 =
        M20s.comp (X ^ 2) * g2t := by
      have hpl := hplucker
      rw [← S.D1_sq] at hpl
      have hadd := congrArg (· + M20s.comp (X ^ 2) * g2t) hpl
      have hz := CharTwo.add_self_eq_zero (M20s.comp (X ^ 2) * g2t)
      linear_combination hadd - hz
    rw [hp_c, hR_c, hR4_c, hg1_fac]
    dsimp [M0s]; simp only [add_comp, mul_comp, pow_comp, ← S.D1_sq]
    calc (S.D1 ^ 2 * p1.comp (X ^ 2)) ^ 4 * D.gj 0 +
          (S.D1 ^ 2 * p1.comp (X ^ 2)) ^ 2 * (S.D1 ^ 2 * q1.comp (X ^ 2)) * (K1.comp (X ^ 2) * g2t) +
          S.D1 ^ 4 * q1.comp (X ^ 2) ^ 2 * D.gj 2
        = S.D1 ^ 4 * (S.D1 ^ 4 * p1.comp (X ^ 2) ^ 4 * D.gj 0 + q1.comp (X ^ 2) ^ 2 * D.gj 2) +
          S.D1 ^ 4 * (S.D1 ^ 2 * p1.comp (X ^ 2) ^ 2 * q1.comp (X ^ 2) * K1.comp (X ^ 2)) * g2t := by ring
      _ = S.D1 ^ 4 * (M20s.comp (X ^ 2) * g2t) +
          S.D1 ^ 4 * (S.D1 ^ 2 * p1.comp (X ^ 2) ^ 2 * q1.comp (X ^ 2) * K1.comp (X ^ 2)) * g2t := by rw [hpl']
      _ = S.D1 ^ 4 * (M20s.comp (X ^ 2) + S.D1 ^ 2 * p1.comp (X ^ 2) ^ 2 * q1.comp (X ^ 2) * K1.comp (X ^ 2)) * g2t := by ring
  have hg2t_ne : g2t ≠ 0 := by intro h0; apply S.H1_ne_zero; rw [hH1_fac, h0, mul_zero]
  have hg1_ne : D.gj 1 ≠ 0 := by
    rw [hg1_fac]; exact mul_ne_zero (mt (comp_X_sq_eq_zero_iff K1).mp hK1_ne) hg2t_ne
  have hResY_fac : D.ResY = S.D1 ^ 4 * Lam1.comp (X ^ 2) ^ 4 * M0s.comp (X ^ 2) ^ 5 * g2t := by
    rw [S.ResY_eq_H1_mul_Q2_sq, hH1_fac, hQ2_fac, pow_comp, mul_comp]; ring
  have hD1_dvd_g2t : S.D1 ∣ g2t := by
    have heq : S.c.comp (X ^ 2) * g2t =
        S.p.comp (X ^ 2) * P1s.comp (X ^ 2) + S.R * B1s.comp (X ^ 2) := by
      have hc := congrArg (fun f : Fld[X] => f.comp (X ^ 2)) hsyz1s
      simp only [add_comp, mul_comp, zero_comp] at hc
      have hadd := congrArg (· + S.c.comp (X ^ 2) * C1s.comp (X ^ 2)) hc
      have hz := CharTwo.add_self_eq_zero (S.c.comp (X ^ 2) * C1s.comp (X ^ 2))
      dsimp [g2t]; unfold KerD45Syzygy.R
      linear_combination -hadd + hz
    have hd : S.D1 ∣ S.c.comp (X ^ 2) * g2t := by
      rw [heq]; apply dvd_add
      · exact ⟨S.D1 * p1.comp (X ^ 2) * P1s.comp (X ^ 2), by rw [hp_fac, mul_comp, ← S.D1_sq]; ring⟩
      · exact dvd_mul_of_dvd_left S.D1_dvd_R _
    exact S.D1_coprime_c_comp_X_sq.dvd_of_dvd_mul_left hd
  have hwr_g2t_g2 : (g2t * D.gj 2).derivative = S.D1 ^ 6 * p1.comp (X ^ 2) ^ 5 * Lam1.comp (X ^ 2) := by
    have hg2t' : g2t.derivative = B1s.comp (X ^ 2) := by dsimp [g2t]; exact derivative_even_odd_char2 C1s B1s
    have hg2' : (D.gj 2).derivative = (D.Bj 2).comp (X ^ 2) := by
      unfold KerD45Data.gj; exact derivative_even_odd_char2 (D.Cj 2) (D.Bj 2)
    rw [derivative_mul, hg2t', hg2']
    have hz := CharTwo.add_self_eq_zero (X * B1s.comp (X ^ 2) * (D.Bj 2).comp (X ^ 2))
    have hc := congrArg (fun f : Fld[X] => f.comp (X ^ 2)) hr21_p
    simp only [add_comp, mul_comp, pow_comp] at hc
    rw [hp_fac, mul_comp, ← S.D1_sq] at hc
    calc B1s.comp (X ^ 2) * D.gj 2 + g2t * (D.Bj 2).comp (X ^ 2)
        = (D.Cj 2).comp (X ^ 2) * B1s.comp (X ^ 2) + C1s.comp (X ^ 2) * (D.Bj 2).comp (X ^ 2) := by
          unfold KerD45Data.gj; dsimp [g2t]; linear_combination hz
      _ = S.D1 ^ 2 * p1.comp (X ^ 2) * ((S.D1 ^ 2) ^ 2 * p1.comp (X ^ 2) ^ 4 * Lam1.comp (X ^ 2)) := hc
      _ = S.D1 ^ 6 * p1.comp (X ^ 2) ^ 5 * Lam1.comp (X ^ 2) := by ring
  have h4term_y0 : ∀ y0 : Fld,
      let Uy0 := S.p.comp (X ^ 2) * C y0 + S.R
      let U1_y0 := S.D1 * p1.comp (X ^ 2) * C y0 + R1
      M0s.comp (X ^ 2) * g2t +
        S.D1 ^ 4 * p1.comp (X ^ 2) ^ 4 * (D.gj 0 + C (y0 ^ 2) * D.gj 1 + C (y0 ^ 4) * D.gj 2) +
        p1.comp (X ^ 2) ^ 2 * Uy0 ^ 2 * D.gj 1 = D.gj 2 * U1_y0 ^ 4 := by
    intro y0 Uy0 U1_y0
    have hUfac : Uy0 = S.D1 * U1_y0 := by
      dsimp [Uy0, U1_y0]; rw [hp_fac, mul_comp, ← S.D1_sq, hR_fac]; ring
    have hH1_rew : S.H1 =
        S.p.comp (X ^ 2) ^ 4 * (D.gj 0 + C (y0 ^ 2) * D.gj 1 + C (y0 ^ 4) * D.gj 2) +
        S.p.comp (X ^ 2) ^ 2 * Uy0 ^ 2 * D.gj 1 + Uy0 ^ 4 * D.gj 2 := by
      have h2 : (2 : Fld[X]) = 0 := CharTwo.two_eq_zero
      have hR : S.R = Uy0 + S.p.comp (X ^ 2) * C y0 := by
        dsimp [Uy0]; rw [add_assoc, add_comm S.R, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      have hR2 : S.R ^ 2 = Uy0 ^ 2 + S.p.comp (X ^ 2) ^ 2 * C (y0 ^ 2) := by
        rw [hR]; calc (Uy0 + S.p.comp (X ^ 2) * C y0) ^ 2
            = Uy0 ^ 2 + 2 * Uy0 * (S.p.comp (X ^ 2) * C y0) + S.p.comp (X ^ 2) ^ 2 * C y0 ^ 2 := by ring
          _ = Uy0 ^ 2 + S.p.comp (X ^ 2) ^ 2 * C (y0 ^ 2) := by rw [h2, ← map_pow]; ring
      have hR4 : S.R ^ 4 = Uy0 ^ 4 + S.p.comp (X ^ 2) ^ 4 * C (y0 ^ 4) := by
        calc S.R ^ 4 = (S.R ^ 2) ^ 2 := by ring
          _ = (Uy0 ^ 2 + S.p.comp (X ^ 2) ^ 2 * C (y0 ^ 2)) ^ 2 := by rw [hR2]
          _ = Uy0 ^ 4 + 2 * Uy0 ^ 2 * (S.p.comp (X ^ 2) ^ 2 * C (y0 ^ 2)) +
                S.p.comp (X ^ 2) ^ 4 * C (y0 ^ 2) ^ 2 := by ring
          _ = Uy0 ^ 4 + S.p.comp (X ^ 2) ^ 4 * C (y0 ^ 4) := by
                rw [h2, ← map_pow, show (y0 ^ 2) ^ 2 = y0 ^ 4 by ring]; ring
      unfold KerD45Syzygy.H1; rw [hR2, hR4]; ring
    have hEq := hH1_fac.symm.trans hH1_rew
    have hadd := congrArg (· + (S.p.comp (X ^ 2) ^ 4 * (D.gj 0 + C (y0 ^ 2) * D.gj 1 + C (y0 ^ 4) * D.gj 2) +
        S.p.comp (X ^ 2) ^ 2 * Uy0 ^ 2 * D.gj 1)) hEq
    have hz := CharTwo.add_self_eq_zero
      (S.p.comp (X ^ 2) ^ 4 * (D.gj 0 + C (y0 ^ 2) * D.gj 1 + C (y0 ^ 4) * D.gj 2) +
       S.p.comp (X ^ 2) ^ 2 * Uy0 ^ 2 * D.gj 1)
    have hp_c : S.p.comp (X ^ 2) = S.D1 ^ 2 * p1.comp (X ^ 2) := by
      rw [hp_fac, mul_comp, ← S.D1_sq]
    apply mul_left_cancel₀ (pow_ne_zero 4 S.D1_ne_zero)
    rw [hp_c, hUfac] at hadd hz
    rw [show ((S.D1 ^ 2 * p1.comp (X ^ 2)) ^ 4 * (D.gj 0 + C (y0 ^ 2) * D.gj 1 + C (y0 ^ 4) * D.gj 2) +
      (S.D1 ^ 2 * p1.comp (X ^ 2)) ^ 2 * (S.D1 * U1_y0) ^ 2 * D.gj 1 + (S.D1 * U1_y0) ^ 4 * D.gj 2) +
      ((S.D1 ^ 2 * p1.comp (X ^ 2)) ^ 4 * (D.gj 0 + C (y0 ^ 2) * D.gj 1 + C (y0 ^ 4) * D.gj 2) +
      (S.D1 ^ 2 * p1.comp (X ^ 2)) ^ 2 * (S.D1 * U1_y0) ^ 2 * D.gj 1) =
      (((S.D1 ^ 2 * p1.comp (X ^ 2)) ^ 4 * (D.gj 0 + C (y0 ^ 2) * D.gj 1 + C (y0 ^ 4) * D.gj 2) +
      (S.D1 ^ 2 * p1.comp (X ^ 2)) ^ 2 * (S.D1 * U1_y0) ^ 2 * D.gj 1) +
      ((S.D1 ^ 2 * p1.comp (X ^ 2)) ^ 4 * (D.gj 0 + C (y0 ^ 2) * D.gj 1 + C (y0 ^ 4) * D.gj 2) +
      (S.D1 ^ 2 * p1.comp (X ^ 2)) ^ 2 * (S.D1 * U1_y0) ^ 2 * D.gj 1)) + (S.D1 * U1_y0) ^ 4 * D.gj 2 by ring,
      hz, zero_add] at hadd
    rw [hUfac]
    linear_combination hadd
  have hLam1_d2_id : ∀ y0 : Fld,
      S.c * (q1 + C (y0 ^ 2) * S.D2 * p1 ^ 2) ^ 2 * Lam1 =
        D.A0sh y0 0 * B1s + (P1s + C y0 * B1s) * D.Bsh y0 0 := by
    intro y0
    have hM10sh : S.M10sh y0 = (q1 + C (y0 ^ 2) * S.D2 * p1 ^ 2) ^ 2 * K1 * Lam1 := by
      unfold KerD45Syzygy.M10sh; rw [hM10_fac, hM21_fac]
      have h2 : (2 : Fld[X]) = 0 := CharTwo.two_eq_zero
      have hsq : C (y0 ^ 2) ^ 2 = (C (y0 ^ 4) : Fld[X]) := by rw [← map_pow, show (y0 ^ 2) ^ 2 = y0 ^ 4 by ring]
      calc q1 ^ 2 * K1 * Lam1 + C (y0 ^ 4) * (S.D2 ^ 2 * p1 ^ 4 * K1 * Lam1)
          = (q1 ^ 2 + 2 * q1 * (C (y0 ^ 2) * S.D2 * p1 ^ 2) + C (y0 ^ 2) ^ 2 * S.D2 ^ 2 * p1 ^ 4) * K1 * Lam1 := by
            rw [h2, hsq]; ring
        _ = (q1 + C (y0 ^ 2) * S.D2 * p1 ^ 2) ^ 2 * K1 * Lam1 := by ring
    have hc10 := (S.shifted_minor_identities 0 y0).2.2.2.1
    rw [hM10sh] at hc10
    have hA0_1 : D.A0sh y0 1 = K1 * (P1s + C y0 * B1s) := by
      simp only [KerD45Data.A0sh, KerD45Data.Bsh, Fin.val_one]; rw [hP1s, hB1s]; ring
    have hB_1 : D.Bsh y0 1 = K1 * B1s := by
      simp only [KerD45Data.Bsh, Fin.val_one]; exact hB1s
    rw [hA0_1, hB_1] at hc10
    apply mul_left_cancel₀ hK1_ne
    linear_combination hc10
  exact {
    p1, q1, K1, Lam1, P1s, C1s, B1s, M20s, M0s, g2t, R1,
    hp_fac, hq_fac, hp1_ne, hp1_q1_cop, hD2_q1_cop,
    hK1_ne, hLam1_ne, hP1s, hC1s, hB1s, hstar_cop,
    hM21_fac, hM10_fac, hM20_fac, hM0s_def := rfl, hM0s_ne,
    hg2t_def := rfl, hg1_fac, hQ2_fac, hR_fac, hR1_sq,
    hr21_p, hplucker, hH1_fac, hg2t_ne, hg1_ne, hResY_fac,
    hD1_dvd_g2t, hwr_g2t_g2, h4term_y0, hLam1_d2_id
  }

namespace KerD45KData

variable {D : KerD45Data} {S : KerD45Syzygy D} (K : KerD45KData S)

end KerD45KData
end B6407Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407Table4KPart0

-- merged module Binary6407Table4KPart1
section Merged_Binary6407Table4KPart1

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6407T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6407Table4K

open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6407IntFarkas B6407T4Rows B6401Char2ODE B6407Table4Common B6407Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
namespace KerD45KData
variable {D : KerD45Data} {S : KerD45Syzygy D} (K : KerD45KData S)

/-! #### Local orders, domain subset partition, and all `ubCore` / `eqCore` bounds -/
























/-! #### Domain subsets and exact counts (`col 0..47`) -/

noncomputable def isMbad (i : Idx) : Prop :=
  2 ≤ D.k i ∧ S.isU0 i ∧ K.g2t.eval (BinaryIRSProfile.domain i) ≠ 0

noncomputable def isML (i : Idx) : Prop :=
  2 ≤ D.k i ∧ S.isU0 i ∧ K.g2t.eval (BinaryIRSProfile.domain i) = 0 ∧
    K.M0s.eval (BinaryIRSProfile.domain i ^ 2) ≠ 0

noncomputable def isNorm (i : Idx) : Prop :=
  2 ≤ D.k i ∧ S.isU0 i ∧ K.g2t.eval (BinaryIRSProfile.domain i) = 0 ∧
    K.M0s.eval (BinaryIRSProfile.domain i ^ 2) = 0

omit K in
noncomputable def isD1 (_K : KerD45KData S) (i : Idx) : Prop := S.D1.eval (BinaryIRSProfile.domain i) = 0

noncomputable def mbadCnt : ℕ := by classical exact (Finset.univ.filter K.isMbad).card
noncomputable def mLCnt : ℕ := by classical exact (Finset.univ.filter K.isML).card
noncomputable def din2Cnt : ℕ := by classical exact (Finset.univ.filter fun i => D.k i = 2 ∧ K.isNorm i ∧ K.isD1 i).card
noncomputable def din3Cnt : ℕ := by classical exact (Finset.univ.filter fun i => 3 ≤ D.k i ∧ K.isNorm i ∧ K.isD1 i).card
noncomputable def dinCnt : ℕ := K.din2Cnt + K.din3Cnt
noncomputable def dmL2Cnt : ℕ := by classical exact (Finset.univ.filter fun i => D.k i = 2 ∧ K.isML i ∧ K.isD1 i).card
noncomputable def dmL3Cnt : ℕ := by classical exact (Finset.univ.filter fun i => 3 ≤ D.k i ∧ K.isML i ∧ K.isD1 i).card
noncomputable def dmLCnt : ℕ := K.dmL2Cnt + K.dmL3Cnt
noncomputable def d2k1UCnt : ℕ := by classical exact (Finset.univ.filter fun i => D.k i = 1 ∧ S.isU0 i ∧ K.isD1 i).card
noncomputable def d2k0Cnt : ℕ := by classical exact (Finset.univ.filter fun i => D.k i = 0 ∧ K.isD1 i).card
noncomputable def mu1Cnt : ℕ := by
  classical exact (Finset.univ.filter fun i => D.k i = 1 ∧ S.isU0 i ∧ ¬ K.isD1 i ∧
    K.M0s.eval (BinaryIRSProfile.domain i ^ 2) = 0).card
noncomputable def ntUNorm : ℕ := by classical exact ∑ i : Idx, if K.isNorm i then D.k i - 3 else 0
noncomputable def ntUMbad : ℕ := by classical exact ∑ i : Idx, if K.isMbad i then D.k i - 3 else 0
noncomputable def ntUML : ℕ := by classical exact ∑ i : Idx, if K.isML i then D.k i - 3 else 0







end KerD45KData
end B6407Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407Table4KPart1

-- merged module Binary6407Table4KPart2
section Merged_Binary6407Table4KPart2

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6407T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6407Table4K

open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6407IntFarkas B6407T4Rows B6401Char2ODE B6407Table4Common B6407Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
namespace KerD45KData
variable {D : KerD45Data} {S : KerD45Syzygy D} (K : KerD45KData S)










end KerD45KData
end B6407Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407Table4KPart2

-- merged module Binary6407Table4KPart3
section Merged_Binary6407Table4KPart3

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6407T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6407Table4K

open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6407IntFarkas B6407T4Rows B6401Char2ODE B6407Table4Common B6407Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
namespace KerD45KData
variable {D : KerD45Data} {S : KerD45Syzygy D} (K : KerD45KData S)




/-! #### Degree identities and Sylvester / minor degree bounds -/


lemma natDegree_g1_eq : (D.gj 1).natDegree = 2 * K.K1.natDegree + K.g2t.natDegree := by
  rw [K.hg1_fac, natDegree_mul (mt (comp_X_sq_eq_zero_iff K.K1).mp K.hK1_ne) K.hg2t_ne, natDegree_comp_X_sq]


lemma natDegree_ResY_eq :
    D.ResY.natDegree = 4 * S.D1.natDegree + 8 * K.Lam1.natDegree + 10 * K.M0s.natDegree + K.g2t.natDegree := by
  have hL_ne := mt (comp_X_sq_eq_zero_iff K.Lam1).mp K.hLam1_ne
  have hM_ne := mt (comp_X_sq_eq_zero_iff K.M0s).mp K.hM0s_ne
  rw [K.hResY_fac,
    natDegree_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 S.D1_ne_zero) (pow_ne_zero 4 hL_ne)) (pow_ne_zero 5 hM_ne)) K.hg2t_ne,
    natDegree_mul (mul_ne_zero (pow_ne_zero 4 S.D1_ne_zero) (pow_ne_zero 4 hL_ne)) (pow_ne_zero 5 hM_ne),
    natDegree_mul (pow_ne_zero 4 S.D1_ne_zero) (pow_ne_zero 4 hL_ne),
    natDegree_pow, natDegree_pow, natDegree_pow, natDegree_comp_X_sq, natDegree_comp_X_sq]
  ring





/-! #### Domain polynomials `M_0, N_1, S_hit3, H_rem, Q, S_g2, g2_rem, M_0_eff, S_K, H_K` -/

noncomputable def linProd (s : Finset Idx) : Fld[X] := ∏ i ∈ s, (X - C (BinaryIRSProfile.domain i))

lemma linProd_monic (s : Finset Idx) : (linProd s).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma linProd_ne (s : Finset Idx) : linProd s ≠ 0 := (linProd_monic s).ne_zero



omit K in
noncomputable def I_M0 (_K : KerD45KData S) : Finset Idx := by
  classical exact Finset.univ.filter fun i => D.k i = 0 ∨ ¬ S.isU0 i
noncomputable def I_N1 : Finset Idx := by
  classical exact Finset.univ.filter fun i => (D.k i = 1 ∧ S.isU0 i) ∨ (K.isML i ∧ K.isD1 i)
noncomputable def I_g2 : Finset Idx := by
  classical exact Finset.univ.filter fun i => 2 ≤ D.k i ∧ S.isU0 i ∧ ¬ K.isMbad i
noncomputable def I_M0eff : Finset Idx := by
  classical exact Finset.univ.filter fun i => D.k i ≤ 1 ∨ ¬ S.isU0 i ∨ K.isMbad i

noncomputable def M0 : Fld[X] := linProd K.I_M0
noncomputable def N1 : Fld[X] := linProd K.I_N1
noncomputable def Sg2 : Fld[X] := linProd K.I_g2
noncomputable def M0eff : Fld[X] := linProd K.I_M0eff

lemma M0eff_ne : K.M0eff ≠ 0 := linProd_ne _








lemma Sg2_dvd_g2t : K.Sg2 ∣ K.g2t := by
  classical
  unfold Sg2 linProd
  have hpw : Pairwise fun i j : Idx => IsCoprime (X - C (BinaryIRSProfile.domain i)) (X - C (BinaryIRSProfile.domain j)) :=
    fun i j hij => (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr fun hd => by
      have h0 := dvd_iff_isRoot.mp hd; simp [IsRoot] at h0
      exact hij (BinaryIRSProfile.domain.injective (sub_eq_zero.mp h0))
  apply Finset.prod_dvd_of_coprime (fun i _ j _ hij => hpw hij)
  intro i hi
  unfold I_g2 at hi; rw [Finset.mem_filter] at hi; rcases hi with ⟨_, hi⟩
  unfold isMbad at hi
  apply dvd_iff_isRoot.mpr; by_contra hne; exact hi.2.2 ⟨hi.1, hi.2.1, hne⟩


end KerD45KData
end B6407Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407Table4KPart3

-- merged module Binary6407Table4KPart4
section Merged_Binary6407Table4KPart4

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6407T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6407Table4K

open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6407IntFarkas B6407T4Rows B6401Char2ODE B6407Table4Common B6407Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
namespace KerD45KData
variable {D : KerD45Data} {S : KerD45Syzygy D} (K : KerD45KData S)

noncomputable def g2rem : Fld[X] := Classical.choose K.Sg2_dvd_g2t

lemma g2t_eq_Sg2_mul_g2rem : K.g2t = K.Sg2 * K.g2rem := Classical.choose_spec K.Sg2_dvd_g2t

lemma g2rem_ne : K.g2rem ≠ 0 := by intro h0; apply K.hg2t_ne; rw [K.g2t_eq_Sg2_mul_g2rem, h0, mul_zero]



/-- Exact squarefree decomposition `M0eff * D.gj 2 * g2rem = S_K^2 * H_K` with `Squarefree H_K`! -/
noncomputable def sfK :=
  exists_sq_mul_squarefree (K.M0eff * D.gj 2 * K.g2rem)
    (mul_ne_zero (mul_ne_zero K.M0eff_ne D.g2_ne_zero) K.g2rem_ne)

noncomputable def HK : Fld[X] := Classical.choose (Classical.choose_spec K.sfK)






end KerD45KData

/-! ### Part 3: Pointwise 15-Column `Step15Pt` Bridge, `B1_0C`, `ODE_holds`, and `ODE_fail` -/

namespace KerD45KData

variable {D : KerD45Data} {S : KerD45Syzygy D} (K : KerD45KData S)





-- Local 15-column parameter tuple at `a ∈ AlgebraicClosure Fld`.
















-- Universal finite-sum bridge for ALL 15-column `Step15Pt` sums over a large enough `S_fin`!

end KerD45KData
end B6407Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407Table4KPart4

-- merged module Binary6407Table4KPart5
section Merged_Binary6407Table4KPart5

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 1024

/-!
# Table 4B (`K ≠ 0`, 84 branches) and Top-Level Table 4 Exhaustive Algebra Dichotomy

Proves:
1. `table4_K_sat`: for any `S : KerD45Syzygy D` with `S.P0 = 0` and `S.M21 ≠ 0`, `D` produces an
   exact `T4BBranch` (`rGt ∈ Bool`, `vCancel ∈ Bool`, `q1Case < 3`, `odeCase < 7`) and an explicit
   nonnegative `x : Fin 49 → ℚ` satisfying ALL rows of `B6407T4Rows.buildT4BRows br`!
2. `table4_algebra_dichotomy`: for ANY `D : KerD45Data`, EITHER `EscapeUZero D`, OR `D` satisfies
   one of the 36 Table 4A branches (`T4ABranch`) OR one of the 84 Table 4B branches (`T4BBranch`)!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6407Table4K

open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6407IntFarkas B6407T4Rows B6401Char2ODE B6407Table4Common B6407Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
namespace KerD45KData
variable {D : KerD45Data} {S : KerD45Syzygy D} (K : KerD45KData S)



end KerD45KData
end B6407Table4K
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407Table4KPart5
