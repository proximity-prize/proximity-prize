import ProximityPrize.SubmissionBinaryLower.Binary6407PrefixProfileCoordinates1
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4KPart23
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4NonK
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6407PrefixProfileCoordinates0
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaSource6407

-- Source unit BetaKernelTableVectorsA.lean
section UnitOfBetaKernelTableVectorsA
set_option Elab.async false
open Lean Elab Command
namespace ProximityPrize.SubmissionBinaryLower
open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6407IntFarkas B6407T4Rows B6401Char2ODE B6407Table4Common B6407Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4600
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

namespace B6407Table4NonK
noncomputable def pointA {D : KerD45Data} (S : KerD45Syzygy D) : Fin 23 → ℚ :=
  p0Vec D.n0 D.n1 D.n2 D.n3 D.nt D.a0 D.a1 D.a2 D.a3
    S.p.natDegree S.R.natDegree S.UP.natDegree S.M21.natDegree S.M20.natDegree S.M10.natDegree
    S.n1U S.n2U S.n3U S.ntU S.a1U S.a2U S.a3U D.W_F

theorem table4_p0_sat_vector {D : KerD45Data} (S : KerD45Syzygy D) (hP0 : S.P0 ≠ 0)
    (cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen : ℕ)
    (hcLoD : 0 < cLoDen) (hcHiD : 0 < cHiDen) (hloGD : 0 < loGDen) (hhiGD : 0 < hiGDen)
    (hcLo : (cLoNum : ℚ) / (cLoDen : ℚ) ≤ (D.W_F : ℚ) / (wY : ℚ))
    (hcHi : (D.W_F : ℚ) / (wY : ℚ) ≤ (cHiNum : ℚ) / (cHiDen : ℚ))
    (hloG : (loGDen : ℤ) * ((D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)) ≥ (loGNum * N : ℤ))
    (hhiG : hiGNum < hiGDen → (hiGDen : ℤ) * ((D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)) ≤ (hiGNum * N : ℤ)) :
    ∃ (m21Nz rGt p0M10D4 q2M21M10 : Bool),
      (m21Nz = decide (S.M21 ≠ 0)) ∧
      (m21Nz = false → p0M10D4 = true ∧ q2M21M10 = false) ∧
      let br := T4ABranch.p0 m21Nz rGt p0M10D4 q2M21M10
      let rows := buildT4ARows br cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
      ∃ x : Fin (t4aNumVars br) → ℚ,
        x = pointA S ∧
        (∀ j, 0 ≤ x j) ∧
        x ⟨0, by dsimp only [br, t4aNumVars]; omega⟩ = (D.n0 : ℚ) / (N : ℚ) ∧ x ⟨1, by dsimp only [br, t4aNumVars]; omega⟩ = (D.n1 : ℚ) / (N : ℚ) ∧
        x ⟨2, by dsimp only [br, t4aNumVars]; omega⟩ = (D.n2 : ℚ) / (N : ℚ) ∧ x ⟨3, by dsimp only [br, t4aNumVars]; omega⟩ = (D.n3 : ℚ) / (N : ℚ) ∧
        x ⟨4, by dsimp only [br, t4aNumVars]; omega⟩ = (D.nt : ℚ) / (N : ℚ) ∧
        x ⟨5, by dsimp only [br, t4aNumVars]; omega⟩ = (D.a0 : ℚ) / (N : ℚ) ∧ x ⟨6, by dsimp only [br, t4aNumVars]; omega⟩ = (D.a1 : ℚ) / (N : ℚ) ∧ x ⟨7, by dsimp only [br, t4aNumVars]; omega⟩ = (D.a2 : ℚ) / (N : ℚ) ∧ x ⟨8, by dsimp only [br, t4aNumVars]; omega⟩ = (D.a3 : ℚ) / (N : ℚ) ∧ x ⟨22, by dsimp only [br, t4aNumVars]; omega⟩ = (D.W_F : ℚ) / (wY : ℚ) ∧
        (∀ r ∈ rows.1.toList, RowValid (t4aNumVars br) r ∧ RowSatLe x r) ∧
        (∀ r ∈ rows.2.toList, RowValid (t4aNumVars br) r ∧ RowSatEq x r) := by
  classical
  let m21Nz : Bool := decide (S.M21 ≠ 0)
  let rGt : Bool := decide (2 * S.p.natDegree + wY < S.R.natDegree)
  let p0M10D4 : Bool :=
    if !m21Nz then true
    else decide (S.M10 ≠ 0 ∧ (S.q = 0 ∨ 2 * S.q.natDegree + S.M21.natDegree ≤ 4 * S.p.natDegree + S.M10.natDegree))
  let q2M21M10 : Bool :=
    if !m21Nz then false
    else decide (S.M10 ≠ 0 ∧ 2 * S.M20.natDegree < S.M21.natDegree + S.M10.natDegree)
  refine ⟨m21Nz, rGt, p0M10D4, q2M21M10, rfl, ?_, ?_⟩
  · intro hm; simp [p0M10D4, q2M21M10, hm]
  let x : Fin 23 → ℚ := p0Vec D.n0 D.n1 D.n2 D.n3 D.nt D.a0 D.a1 D.a2 D.a3
    S.p.natDegree S.R.natDegree S.UP.natDegree S.M21.natDegree S.M20.natDegree S.M10.natDegree
    S.n1U S.n2U S.n3U S.ntU S.a1U S.a2U S.a3U D.W_F
  refine ⟨x, rfl, fun j => by dsimp only [x, p0Vec]; split <;> positivity, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hBS := D.baseT4Rows_sat (nv := 23) (ic := 22) (by omega) (by omega)
    cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen hcLoD hcHiD hloGD hhiGD x
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcLo hcHi hloG hhiG
  have h5 := D.hWF_lo; have hw := D.hwY_pos
  have hU := S.U_counts_ineqs
  have hp_add_M20 : S.p.natDegree + S.M20.natDegree ≤ D.W_F - 3 * wY := by
    by_cases hM20 : S.M20 = 0
    · rw [hM20, natDegree_zero, add_zero]
      have hM21 : S.M21 ≠ 0 := by
        intro h0; apply S.Q2_ne_zero; unfold KerD45Syzygy.Q2; rw [hM20, h0]; simp
      have := S.natDegree_p_add_M21_le hM21; omega
    · exact S.natDegree_p_add_M20_le hM20
  have hp_add_M10 : S.p.natDegree + S.M10.natDegree ≤ D.W_F - 2 * wY := by
    by_cases hM10 : S.M10 = 0
    · rw [hM10, natDegree_zero, add_zero]
      have hM21 : S.M21 ≠ 0 := by
        intro h0; apply hP0; unfold KerD45Syzygy.P0; rw [hM10, h0]; simp
      have := S.natDegree_p_add_M21_le hM21; omega
    · exact S.natDegree_p_add_M10_le hM10
  have hR_add_2M21 : S.M21 ≠ 0 → S.R.natDegree + 2 * S.M21.natDegree ≤ 2 * D.W_F - 7 * wY + 1 := fun hM21 => by
    by_cases hR0 : S.R = 0
    · rw [hR0, natDegree_zero, zero_add]; have := S.natDegree_p_add_M21_le hM21; omega
    · have h := S.natDegree_R_mul_M21_le
      rw [natDegree_mul hR0 (mt (comp_X_sq_eq_zero_iff _).mp hM21), natDegree_comp_X_sq] at h; exact h
  have hR_add_2M20 : S.R.natDegree + 2 * S.M20.natDegree ≤ 2 * D.W_F - 5 * wY + 1 := by
    by_cases hM20 : S.M20 = 0
    · rw [hM20, natDegree_zero, mul_zero, add_zero]
      have hM21 : S.M21 ≠ 0 := by
        intro h0; apply S.Q2_ne_zero; unfold KerD45Syzygy.Q2; rw [hM20, h0]; simp
      have := hR_add_2M21 hM21; omega
    · by_cases hR0 : S.R = 0
      · rw [hR0, natDegree_zero, zero_add]; have := S.natDegree_p_add_M20_le hM20; omega
      · have h := S.natDegree_R_mul_M20_le
        rw [natDegree_mul hR0 (mt (comp_X_sq_eq_zero_iff _).mp hM20), natDegree_comp_X_sq] at h; exact h
  have hR_add_2M10 : S.M10 ≠ 0 → S.R.natDegree + 2 * S.M10.natDegree ≤ 2 * D.W_F - 3 * wY + 1 := fun hM10 => by
    by_cases hR0 : S.R = 0
    · rw [hR0, natDegree_zero, zero_add]; have := S.natDegree_p_add_M10_le hM10; omega
    · have h := S.natDegree_R_mul_M10_le
      rw [natDegree_mul hR0 (mt (comp_X_sq_eq_zero_iff _).mp hM10), natDegree_comp_X_sq] at h; exact h
  have hResB := S.ResY_U_bound.trans D.natDegree_ResY_le
  have hf1 := S.f1_eval_P_U_bound
  have hQ2B := S.Q2_U_bound
  have hQ2D := S.two_mul_natDegree_p_add_Q2_le
  exact table4_p0_rows_sat m21Nz rGt p0M10D4 q2M21M10
    cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen hcLoD hcHiD hloGD hhiGD
    D.n0 D.n1 D.n2 D.n3 D.nt D.a0 D.a1 D.a2 D.a3
    S.p.natDegree S.R.natDegree S.UP.natDegree S.M21.natDegree S.M20.natDegree S.M10.natDegree
    S.n1U S.n2U S.n3U S.ntU S.a1U S.a2U S.a3U D.W_F hBS
    ⟨hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2.1, hU.2.2.2.2.2.2.1,
     hU.2.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.2.2.2.1,
     hU.2.2.2.2.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.2.2.2.2.2.2⟩
    (by omega) (by omega)
    (by have := hU.1; have := hU.2.1; have := hU.2.2.1; omega)
    (by have := hU.2.2.2.2.2.2.2.1; have := hU.2.2.2.2.2.2.2.2.1; have := hU.2.2.2.2.2.2.2.2.2.1; omega)
    (by have := hU.1; have := hU.2.1; have := hU.2.2.1; omega)
    ⟨fun hm => by
        have hm0 : S.M21 = 0 := by simpa [m21Nz] using hm
        have hM10 : S.M10 ≠ 0 := by intro h0; apply hP0; unfold KerD45Syzygy.P0; rw [hm0, h0]; simp
        have hB := S.pM10_bound_of_M21_zero hm0 hM10; omega,
     fun hm => by
        have hm1 : S.M21 ≠ 0 := by simpa [m21Nz] using hm
        have h1 := S.natDegree_p_add_M21_le hm1; have h2 := hR_add_2M21 hm1; exact ⟨by omega, by omega⟩⟩
    ⟨fun hq => by
        have hQ2_deg : S.Q2.natDegree ≤ 2 * S.M20.natDegree := by
          by_cases h0 : S.M21 = 0 ∨ S.M10 = 0
          · rcases h0 with h | h
            · unfold KerD45Syzygy.Q2; rw [h, zero_mul, add_zero, natDegree_pow]
            · unfold KerD45Syzygy.Q2; rw [h, mul_zero, add_zero, natDegree_pow]
          · push Not at h0
            have hm1 : m21Nz = true := by simp [m21Nz, h0.1]
            simp only [q2M21M10, hm1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not,
              not_and, not_lt] at hq
            have hle := hq h0.2
            unfold KerD45Syzygy.Q2
            exact (natDegree_add_le _ _).trans (max_le natDegree_pow_le (natDegree_mul_le.trans hle))
        have := hU.1; have := hU.2.1; have := hU.2.2.1
        exact ⟨by omega, by omega⟩,
     fun hqt => by
        have hm1 : m21Nz = true := by
          by_contra hf; have hm0 : m21Nz = false := Bool.eq_false_of_not_eq_true hf
          simp only [q2M21M10, hm0, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hqt
        simp only [q2M21M10, hm1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hqt
        have hQ2_deg : S.Q2.natDegree ≤ S.M21.natDegree + S.M10.natDegree := by
          unfold KerD45Syzygy.Q2
          exact (natDegree_add_le _ _).trans (max_le (natDegree_pow_le.trans (by omega)) natDegree_mul_le)
        have hB := hR_add_2M10 hqt.1
        have := hU.1; have := hU.2.1; have := hU.2.2.1
        exact ⟨by omega, by omega⟩⟩
    ⟨fun hrt => by
        have hr : 2 * S.p.natDegree + wY < S.R.natDegree := by simpa [rGt] using hrt
        have hB := S.H1_U_bound.trans (S.natDegree_H1_le_of_gt hr)
        exact ⟨by omega, by omega, S.natDegree_UP_eq_of_gt hr⟩,
     fun hrf => by
        have hle : S.R.natDegree ≤ 2 * S.p.natDegree + wY := by
          have : ¬ (2 * S.p.natDegree + wY < S.R.natDegree) := by simpa [rGt] using hrf
          omega
        have hB := S.H1_U_bound.trans (S.natDegree_H1_le_of_le hle)
        exact ⟨hle, S.natDegree_UP_le_of_le hle, by omega⟩⟩
    ⟨fun hp0 => by
        have hm1 : m21Nz = true := by
          by_contra hf; have hm0 : m21Nz = false := Bool.eq_false_of_not_eq_true hf
          simp only [p0M10D4, hm0, Bool.not_false, ↓reduceIte, Bool.true_eq_false] at hp0
        simp only [p0M10D4, hm1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at hp0
        have hP0_deg : S.P0.natDegree ≤ 2 * S.R.natDegree + S.M21.natDegree := by
          unfold KerD45Syzygy.P0
          by_cases hM10 : S.M10 = 0
          · rw [hM10, mul_zero, zero_add]
            exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le.trans (by rw [S.natDegree_q_eq_R])) le_rfl)
          · have hlt : 4 * S.p.natDegree + S.M10.natDegree < 2 * S.q.natDegree + S.M21.natDegree := by
              push Not at hp0; exact (hp0 hM10).2
            rw [S.natDegree_q_eq_R] at hlt
            exact (natDegree_add_le _ _).trans (max_le
              (natDegree_mul_le.trans (Nat.add_le_add natDegree_pow_le le_rfl) |>.trans (by omega))
              (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le.trans (by rw [S.natDegree_q_eq_R])) le_rfl)))
        exact (S.P0_U_bound hP0).trans hP0_deg,
     fun hp0t => by
        have hM10 : S.M10 ≠ 0 := by
          by_cases hm : m21Nz = false
          · have hm0 : S.M21 = 0 := by simpa [m21Nz] using hm
            intro h0; apply hP0; unfold KerD45Syzygy.P0; rw [hm0, h0]; simp
          · have hmt : m21Nz = true := Bool.eq_true_of_not_eq_false hm
            simp only [p0M10D4, hmt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hp0t
            exact hp0t.1
        have hP0_deg : S.P0.natDegree ≤ 4 * S.p.natDegree + S.M10.natDegree := by
          unfold KerD45Syzygy.P0
          by_cases hm : S.M21 = 0
          · rw [hm, mul_zero, add_zero]; exact natDegree_mul_le.trans (Nat.add_le_add natDegree_pow_le le_rfl)
          · have hmt : m21Nz = true := by simp [m21Nz, hm]
            simp only [p0M10D4, hmt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hp0t
            rcases hp0t.2 with hq0 | hle
            · rw [hq0, zero_pow (by norm_num), zero_mul, add_zero]
              exact natDegree_mul_le.trans (Nat.add_le_add natDegree_pow_le le_rfl)
            · exact (natDegree_add_le _ _).trans (max_le
                (natDegree_mul_le.trans (Nat.add_le_add natDegree_pow_le le_rfl))
                (natDegree_mul_le.trans (Nat.add_le_add natDegree_pow_le le_rfl) |>.trans hle))
        have hB := hR_add_2M10 hM10
        exact ⟨by omega, (S.P0_U_bound hP0).trans hP0_deg⟩⟩

/-! ### Part 3: `T4ABranch.b1c1` (24 branches, `bCase ∈ 0..5`, `nv = 21`) -/
end B6407Table4NonK
end ProximityPrize.SubmissionBinaryLower
end UnitOfBetaKernelTableVectorsA

-- Source unit BetaKernelTableA.lean
section UnitOfBetaKernelTableA
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407T4Rows B6407IntFarkas B6407Table4Common
open B6407Table4NonK B6407UniformExclusion

set_option maxHeartbeats 2600000
set_option maxRecDepth 5600

/-- The numerical window used by both frozen native table exports. -/
structure Window (D : KerD45Data) : Prop where
  upper : (D.W_F : ℚ) / wY ≤ 28 / 5
  gapLo : (0 : ℤ) ≤ (D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
    ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)

theorem Window.lower {D : KerD45Data} : (5242874 : ℚ) / 1048575 ≤ (D.W_F : ℚ) / wY := by
  have lo := D.hWF_lo
  change (5242874 : ℚ) / 1048575 ≤ (D.W_F : ℚ) / 1048575
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast (show 5242874 ≤ D.W_F by change 5242875 ≤ D.W_F + 1 at lo; omega)

theorem coordinatesA {D : KerD45Data} (S : KerD45Syzygy D) :
    let x := pointA S
    x 0 = D.n0 / (N : ℚ) ∧ x 1 = D.n1 / (N : ℚ) ∧
    x 2 = D.n2 / (N : ℚ) ∧ x 3 = D.n3 / (N : ℚ) ∧ x 4 = D.nt / (N : ℚ) ∧
    x 5 = D.a0 / (N : ℚ) ∧ x 6 = D.a1 / (N : ℚ) ∧
    x 7 = D.a2 / (N : ℚ) ∧ x 8 = D.a3 / (N : ℚ) ∧
    x 9 = 2 * S.p.natDegree / (N : ℚ) ∧ x 10 = S.R.natDegree / (N : ℚ) ∧
    x 11 = S.UP.natDegree / (N : ℚ) ∧ x 12 = S.M21.natDegree / (N : ℚ) ∧
    x 13 = S.M20.natDegree / (N : ℚ) ∧ x 14 = S.M10.natDegree / (N : ℚ) ∧
    x 15 = S.n1U / (N : ℚ) ∧ x 16 = S.n2U / (N : ℚ) ∧ x 17 = S.n3U / (N : ℚ) ∧
    x 22 = D.W_F / (wY : ℚ) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- All 31 common Table 4A rows hold on the actual fit and minor-degree
vector of this representative. The eight projected branches have M21 nonzero. -/
theorem realizeA {D : KerD45Data} (S : KerD45Syzygy D)
    (Pnonzero : S.P0 ≠ 0) (Mnonzero : S.M21 ≠ 0) (window : Window D) :
    (∀ i, 0 ≤ pointA S i) ∧ ∀ row ∈ aRows, RowSatLe (pointA S) row := by
  classical
  obtain ⟨w,r,v,u,m21,_,x,hx,nn,_,_,_,_,_,_,_,_,_,_,ub,eq⟩ :=
    table4_p0_sat_vector S Pnonzero 5242874 1048575 28 5 0 1 1 1
      (by decide) (by decide) (by decide) (by decide) Window.lower window.upper
      (by simpa using window.gapLo) (by omega)
  have wt : w = true := m21.trans (by simp [Mnonzero])
  clear m21
  subst w
  subst x
  exact ⟨nn, projectA r v u _ (fun row h => (ub row h).2) (fun row h => (eq row h).2)⟩


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
end UnitOfBetaKernelTableA

-- Source unit BetaKernelTableRowsB.lean
section UnitOfBetaKernelTableRowsB
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open B6407IntFarkas B6407T4Rows B6407Table4Common B6407UniformExclusion
set_option maxHeartbeats 10000000
set_option maxRecDepth 8500

def bRow0 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
def bRow1 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (19,8388608), (3,-8388608), (20,8388608), (26,-8388608), (37,8388608)], 0, 1⟩
def bRow2 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (18,8388608), (2,-8388608), (19,8388608), (3,-8388608), (20,8388608), (28,8388608)], 0, 1⟩
def bRow3 : SparseRow := ⟨[(33,8388608), (0,-8388608)], 0, 1⟩
def bRow4 : SparseRow := ⟨[(0,-8388608), (5,8388608)], 0, 1⟩
def bRow5 : SparseRow := ⟨[(18,8388608), (1,-8388608)], 0, 1⟩
def bRow6 : SparseRow := ⟨[(1,-8388608), (6,8388608)], 0, 1⟩
def bRow7 : SparseRow := ⟨[(6,8388608), (22,-8388608), (1,-8388608), (18,8388608)], 0, 1⟩
def bRow8 : SparseRow := ⟨[(2,-8388608), (19,8388608), (3,-16777216), (20,8388608), (4,-8388608), (25,-8388608), (10,8388608)], 0, 1⟩
def bRow9 : SparseRow := ⟨[(19,8388608), (2,-8388608)], 0, 1⟩
def bRow10 : SparseRow := ⟨[(2,-8388608), (7,8388608)], 0, 1⟩
def bRow11 : SparseRow := ⟨[(7,8388608), (23,-8388608), (2,-8388608), (19,8388608)], 0, 1⟩
def bRow12 : SparseRow := ⟨[(33,-8388608), (32,-8388608), (3,-16777216), (20,8388608), (4,-16777216), (38,-8388608), (11,8388608)], 0, 1⟩
def bRow13 : SparseRow := ⟨[(20,8388608), (3,-8388608)], 0, 1⟩
def bRow14 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
def bRow15 : SparseRow := ⟨[(8,8388608), (24,-8388608), (3,-8388608), (20,8388608)], 0, 1⟩
def bRow16 : SparseRow := ⟨[(21,8388608), (4,-8388608)], 0, 1⟩
def bRow17 : SparseRow := ⟨[(5,-8388608), (6,-8388608), (7,-8388608), (8,-8388608)], -(B6407HybridP64.A : ℤ), 2097152⟩
def bRow18 : SparseRow := ⟨[(22,8388608), (6,-8388608)], 0, 1⟩
def bRow19 : SparseRow := ⟨[(23,8388608), (7,-8388608)], 0, 1⟩
def bRow20 : SparseRow := ⟨[(24,8388608), (8,-8388608)], 0, 1⟩
def bRow21 : SparseRow := ⟨[(17,8388608), (9,-4194304)], 15, 1048576⟩
def bRow22 : SparseRow := ⟨[(12,8388608), (10,-16777216), (17,33554432), (13,83886080), (16,67108864), (11,-8388608), (48,-33554432)], -10485745, 1048576⟩
def bRow23 : SparseRow := ⟨[(10,-16777216), (19,-8388608), (20,-8388608), (26,8388608), (30,-8388608), (12,8388608)], 0, 1⟩
def bRow24 : SparseRow := ⟨[(12,8388608), (10,-16777216), (13,16777216), (19,-25165824), (20,-25165824), (34,25165824), (35,-8388608), (36,-8388608)], 0, 1⟩
def bRow25 : SparseRow := ⟨[(31,25165824), (32,8388608), (33,8388608), (34,8388608), (11,-8388608)], 15, 1048576⟩
def bRow26 : SparseRow := ⟨[(19,8388608), (20,8388608), (26,8388608), (27,-8388608), (29,8388608), (13,-8388608)], 0, 1⟩
def bRow27 : SparseRow := ⟨[(22,8388608), (23,8388608), (24,8388608), (15,-8388608)], 15, 1048576⟩
def bRow28 : SparseRow := ⟨[(27,8388608), (16,-8388608)], 15, 1048576⟩
def bRow29 : SparseRow := ⟨[(27,8388608), (43,16777216), (16,-8388608)], 15, 1048576⟩
def bRow30 : SparseRow := ⟨[(20,16777216), (31,-16777216), (34,-16777216), (26,-8388608), (41,16777216), (43,16777216), (16,-8388608), (40,-8388608)], 15, 1048576⟩
def bRow31 : SparseRow := ⟨[(31,8388608), (32,8388608), (33,8388608), (34,8388608), (17,-8388608)], 0, 1⟩
def bRow32 : SparseRow := ⟨[(18,-8388608), (34,-8388608), (35,8388608)], 0, 1⟩
def bRow33 : SparseRow := ⟨[(32,8388608), (18,-8388608)], 0, 1⟩
def bRow34 : SparseRow := ⟨[(39,8388608), (32,8388608), (18,-8388608)], 0, 1⟩
def bRow35 : SparseRow := ⟨[(22,8388608), (18,-8388608)], 0, 1⟩
def bRow36 : SparseRow := ⟨[(26,8388608), (27,8388608), (19,-8388608), (20,-8388608)], 0, 1⟩
def bRow37 : SparseRow := ⟨[(44,8388608), (46,8388608), (19,-8388608)], 0, 1⟩
def bRow38 : SparseRow := ⟨[(23,8388608), (19,-8388608)], 0, 1⟩
def bRow39 : SparseRow := ⟨[(45,8388608), (47,8388608), (20,-8388608)], 0, 1⟩
def bRow40 : SparseRow := ⟨[(24,8388608), (20,-8388608)], 0, 1⟩
def bRow41 : SparseRow := ⟨[(41,8388608), (42,8388608), (43,8388608), (21,-8388608)], 0, 1⟩
def bRow42 : SparseRow := ⟨[(26,8388608), (25,-8388608)], 0, 1⟩
def bRow43 : SparseRow := ⟨[(34,8388608), (27,-8388608)], 0, 1⟩
def bRow44 : SparseRow := ⟨[(39,8388608), (40,8388608), (29,-8388608)], 0, 1⟩
def bRow45 : SparseRow := ⟨[(44,8388608), (45,8388608), (31,-8388608)], 0, 1⟩
def bRow46 : SparseRow := ⟨[(46,8388608), (47,8388608), (34,-8388608)], 0, 1⟩
def bRow47 : SparseRow := ⟨[(48,-8388608)], -5242874, 1048575⟩
def bRow48 : SparseRow := ⟨[(48,8388608)], 28, 5⟩
def bRow49 : SparseRow := ⟨[(46,-8388608), (47,-8388608), (34,8388608)], 0, 1⟩
def bRow50 : SparseRow := ⟨[(44,-8388608), (45,-8388608), (31,8388608)], 0, 1⟩
def bRow51 : SparseRow := ⟨[(33,8388608), (32,8388608), (27,16777216), (34,-16777216), (30,-8388608)], 15, 1048576⟩
def bRow52 : SparseRow := ⟨[(41,-8388608), (42,-8388608), (43,-8388608), (21,8388608)], 0, 1⟩
def bRow53 : SparseRow := ⟨[(18,8388608), (34,8388608), (35,-8388608)], 0, 1⟩
def bRow54 : SparseRow := ⟨[(33,8388608), (18,8388608), (39,-8388608), (27,16777216), (34,-16777216), (30,-8388608)], 15, 1048576⟩
def bRow55 : SparseRow := ⟨[(19,-8388608), (20,-8388608), (26,-8388608), (27,8388608), (29,-8388608), (13,8388608)], 0, 1⟩
def bRow56 : SparseRow := ⟨[(12,8388608), (48,-4194304)], -1572849, 1048576⟩
def bRow57 : SparseRow := ⟨[(11,8388608), (48,-4194304)], -2621425, 1048576⟩
def bRow58 : SparseRow := ⟨[(12,-8388608), (10,16777216), (13,-16777216), (19,25165824), (20,25165824), (34,-25165824), (35,8388608), (36,8388608)], 0, 1⟩
def bRow59 : SparseRow := ⟨[(10,16777216), (19,8388608), (20,8388608), (26,-8388608), (30,8388608), (12,-8388608)], 0, 1⟩
def bRow60 : SparseRow := ⟨[(14,41943040), (10,16777216), (16,16777216), (17,-33554432), (48,-8388608)], -1572849, 1048576⟩
def bRow61 : SparseRow := ⟨[(9,4194304), (10,8388608), (16,8388608), (14,16777216), (17,-16777216), (12,-4194304), (48,-2097152)], -262129, 1048576⟩
def bRow62 : SparseRow := ⟨[(9,20971520), (17,-16777216), (10,8388608), (16,8388608), (11,-4194304), (12,-4194304)], 15, 1048576⟩
def bRow63 : SparseRow := ⟨[(6,8388608), (7,25165824), (8,41943040), (48,-4194300)], -524287, 1048576⟩
def bRow64 : SparseRow := ⟨[(6,16777216), (22,-8388608), (7,33554432), (23,-8388608), (8,50331648), (24,-8388608), (48,-4194304)], -524273, 1048576⟩
def bRow65 : SparseRow := ⟨[(3,8388608), (4,16777216), (48,-4194300)], -2621437, 1048576⟩
def bRow66 : SparseRow := ⟨[(44,25165824), (46,8388608), (32,8388608), (33,8388608), (3,16777216), (20,-8388608), (4,16777216), (11,-8388608)], 15, 1048576⟩
def bRow67 : SparseRow := ⟨[(33,8388608), (32,8388608), (3,16777216), (20,-8388608), (4,16777216), (38,8388608), (11,-8388608)], 0, 1⟩
def bRow68 : SparseRow := ⟨[(33,33554432), (32,25165824), (18,8388608), (19,25165824), (20,25165824), (3,16777216), (4,16777216), (10,16777216), (17,-33554432), (12,-8388608), (13,-16777216)], 15, 1048576⟩
def bRow69 : SparseRow := ⟨[(2,8388608), (19,-8388608), (3,16777216), (20,-8388608), (4,8388608), (25,8388608), (10,-8388608)], 0, 1⟩
def bRow70 : SparseRow := ⟨[(2,8388608), (3,16777216), (4,8388608), (10,8388608), (12,-8388608)], 15, 1048576⟩
def bRow71 : SparseRow := ⟨[(31,16777216), (34,8388608), (27,8388608), (2,8388608), (19,-8388608), (3,25165824), (20,-8388608), (4,16777216), (10,-8388608), (16,-8388608)], 15, 1048576⟩
def bRow72 : SparseRow := ⟨[(33,8388608), (32,8388608), (2,16777216), (19,-8388608), (3,33554432), (20,-8388608), (4,16777216), (12,-8388608)], 15, 1048576⟩
def bRow73 : SparseRow := ⟨[(1,8388608), (18,-8388608), (2,16777216), (19,-8388608), (3,33554432), (20,-8388608), (4,16777216), (16,-8388608), (13,-8388608)], 15, 1048576⟩
def bRow74 : SparseRow := ⟨[(33,33554432), (32,25165824), (44,167772160), (46,83886080), (25,-67108864), (1,33554432), (18,-25165824), (2,134217728), (19,-41943040), (3,285212672), (20,-41943040), (4,150994944), (11,-8388608), (48,-33554432)], -10485745, 1048576⟩
def bRow75 : SparseRow := ⟨[(33,33554432), (32,25165824), (44,100663296), (46,16777216), (1,33554432), (18,-25165824), (2,134217728), (19,-41943040), (3,285212672), (20,-41943040), (4,150994944), (11,-8388608), (48,-33554432)], -10485745, 1048576⟩
def bRow76 : SparseRow := ⟨[(33,33554432), (32,25165824), (44,167772160), (46,83886080), (25,-67108864), (1,33554432), (18,-25165824), (2,134217728), (19,-41943040), (3,285212672), (20,-41943040), (4,150994944), (10,16777216), (17,-33554432), (12,-8388608), (16,-67108864), (13,-83886080)], 15, 1048576⟩
def bRow77 : SparseRow := ⟨[(33,33554432), (32,25165824), (44,100663296), (46,16777216), (1,33554432), (18,-25165824), (2,134217728), (19,-41943040), (3,285212672), (20,-41943040), (4,150994944), (10,16777216), (17,-33554432), (12,-8388608), (16,-67108864), (13,-83886080)], 15, 1048576⟩
def bRow78 : SparseRow := ⟨[(0,8388608), (1,8388608), (18,-8388608), (2,8388608), (19,-8388608), (3,8388608), (20,-8388608), (28,-8388608)], 0, 1⟩
def bRow79 : SparseRow := ⟨[(0,8388608), (1,8388608), (2,8388608), (19,-8388608), (3,8388608), (20,-8388608), (26,8388608), (37,-8388608)], 0, 1⟩
def bRow80 : SparseRow := ⟨[(0,8388608), (1,8388608), (2,8388608), (3,8388608)], 1, 1⟩
def bRows : List SparseRow := [bRow0,bRow1,bRow2,bRow3,bRow4,bRow5,bRow6,bRow7,bRow8,bRow9,bRow10,bRow11,bRow12,bRow13,bRow14,bRow15,bRow16,bRow17,bRow18,bRow19,bRow20,bRow21,bRow22,bRow23,bRow24,bRow25,bRow26,bRow27,bRow28,bRow29,bRow30,bRow31,bRow32,bRow33,bRow34,bRow35,bRow36,bRow37,bRow38,bRow39,bRow40,bRow41,bRow42,bRow43,bRow44,bRow45,bRow46,bRow47,bRow48,bRow49,bRow50,bRow51,bRow52,bRow53,bRow54,bRow55,bRow56,bRow57,bRow58,bRow59,bRow60,bRow61,bRow62,bRow63,bRow64,bRow65,bRow66,bRow67,bRow68,bRow69,bRow70,bRow71,bRow72,bRow73,bRow74,bRow75,bRow76,bRow77,bRow78,bRow79,bRow80]

private def bPick0 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck0 : checkPicks (nativeRows (.inr ⟨false, false, 0, 0⟩)) bRows bPick0 = true := by decide +kernel
private def bPick1 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck1 : checkPicks (nativeRows (.inr ⟨false, false, 0, 1⟩)) bRows bPick1 = true := by decide +kernel
private def bPick2 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck2 : checkPicks (nativeRows (.inr ⟨false, false, 0, 2⟩)) bRows bPick2 = true := by decide +kernel
private def bPick3 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck3 : checkPicks (nativeRows (.inr ⟨false, false, 0, 3⟩)) bRows bPick3 = true := by decide +kernel
private def bPick4 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck4 : checkPicks (nativeRows (.inr ⟨false, false, 0, 4⟩)) bRows bPick4 = true := by decide +kernel
private def bPick5 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck5 : checkPicks (nativeRows (.inr ⟨false, false, 0, 5⟩)) bRows bPick5 = true := by decide +kernel
private def bPick6 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck6 : checkPicks (nativeRows (.inr ⟨false, false, 0, 6⟩)) bRows bPick6 = true := by decide +kernel
private def bPick7 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck7 : checkPicks (nativeRows (.inr ⟨false, false, 1, 0⟩)) bRows bPick7 = true := by decide +kernel
private def bPick8 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck8 : checkPicks (nativeRows (.inr ⟨false, false, 1, 1⟩)) bRows bPick8 = true := by decide +kernel
private def bPick9 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck9 : checkPicks (nativeRows (.inr ⟨false, false, 1, 2⟩)) bRows bPick9 = true := by decide +kernel
private def bPick10 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck10 : checkPicks (nativeRows (.inr ⟨false, false, 1, 3⟩)) bRows bPick10 = true := by decide +kernel
private def bPick11 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck11 : checkPicks (nativeRows (.inr ⟨false, false, 1, 4⟩)) bRows bPick11 = true := by decide +kernel
private def bPick12 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck12 : checkPicks (nativeRows (.inr ⟨false, false, 1, 5⟩)) bRows bPick12 = true := by decide +kernel
private def bPick13 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck13 : checkPicks (nativeRows (.inr ⟨false, false, 1, 6⟩)) bRows bPick13 = true := by decide +kernel
private def bPick14 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck14 : checkPicks (nativeRows (.inr ⟨false, false, 2, 0⟩)) bRows bPick14 = true := by decide +kernel
private def bPick15 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck15 : checkPicks (nativeRows (.inr ⟨false, false, 2, 1⟩)) bRows bPick15 = true := by decide +kernel
private def bPick16 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck16 : checkPicks (nativeRows (.inr ⟨false, false, 2, 2⟩)) bRows bPick16 = true := by decide +kernel
private def bPick17 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck17 : checkPicks (nativeRows (.inr ⟨false, false, 2, 3⟩)) bRows bPick17 = true := by decide +kernel
private def bPick18 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck18 : checkPicks (nativeRows (.inr ⟨false, false, 2, 4⟩)) bRows bPick18 = true := by decide +kernel
private def bPick19 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck19 : checkPicks (nativeRows (.inr ⟨false, false, 2, 5⟩)) bRows bPick19 = true := by decide +kernel
private def bPick20 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck20 : checkPicks (nativeRows (.inr ⟨false, false, 2, 6⟩)) bRows bPick20 = true := by decide +kernel
private def bPick21 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck21 : checkPicks (nativeRows (.inr ⟨false, true, 0, 0⟩)) bRows bPick21 = true := by decide +kernel
private def bPick22 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck22 : checkPicks (nativeRows (.inr ⟨false, true, 0, 1⟩)) bRows bPick22 = true := by decide +kernel
private def bPick23 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck23 : checkPicks (nativeRows (.inr ⟨false, true, 0, 2⟩)) bRows bPick23 = true := by decide +kernel
private def bPick24 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck24 : checkPicks (nativeRows (.inr ⟨false, true, 0, 3⟩)) bRows bPick24 = true := by decide +kernel
private def bPick25 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck25 : checkPicks (nativeRows (.inr ⟨false, true, 0, 4⟩)) bRows bPick25 = true := by decide +kernel
private def bPick26 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck26 : checkPicks (nativeRows (.inr ⟨false, true, 0, 5⟩)) bRows bPick26 = true := by decide +kernel
private def bPick27 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck27 : checkPicks (nativeRows (.inr ⟨false, true, 0, 6⟩)) bRows bPick27 = true := by decide +kernel
private def bPick28 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck28 : checkPicks (nativeRows (.inr ⟨false, true, 1, 0⟩)) bRows bPick28 = true := by decide +kernel
private def bPick29 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck29 : checkPicks (nativeRows (.inr ⟨false, true, 1, 1⟩)) bRows bPick29 = true := by decide +kernel
private def bPick30 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck30 : checkPicks (nativeRows (.inr ⟨false, true, 1, 2⟩)) bRows bPick30 = true := by decide +kernel
private def bPick31 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck31 : checkPicks (nativeRows (.inr ⟨false, true, 1, 3⟩)) bRows bPick31 = true := by decide +kernel
private def bPick32 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck32 : checkPicks (nativeRows (.inr ⟨false, true, 1, 4⟩)) bRows bPick32 = true := by decide +kernel
private def bPick33 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck33 : checkPicks (nativeRows (.inr ⟨false, true, 1, 5⟩)) bRows bPick33 = true := by decide +kernel
private def bPick34 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck34 : checkPicks (nativeRows (.inr ⟨false, true, 1, 6⟩)) bRows bPick34 = true := by decide +kernel
private def bPick35 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck35 : checkPicks (nativeRows (.inr ⟨false, true, 2, 0⟩)) bRows bPick35 = true := by decide +kernel
private def bPick36 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck36 : checkPicks (nativeRows (.inr ⟨false, true, 2, 1⟩)) bRows bPick36 = true := by decide +kernel
private def bPick37 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck37 : checkPicks (nativeRows (.inr ⟨false, true, 2, 2⟩)) bRows bPick37 = true := by decide +kernel
private def bPick38 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck38 : checkPicks (nativeRows (.inr ⟨false, true, 2, 3⟩)) bRows bPick38 = true := by decide +kernel
private def bPick39 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck39 : checkPicks (nativeRows (.inr ⟨false, true, 2, 4⟩)) bRows bPick39 = true := by decide +kernel
private def bPick40 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck40 : checkPicks (nativeRows (.inr ⟨false, true, 2, 5⟩)) bRows bPick40 = true := by decide +kernel
private def bPick41 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck41 : checkPicks (nativeRows (.inr ⟨false, true, 2, 6⟩)) bRows bPick41 = true := by decide +kernel
private def bPick42 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck42 : checkPicks (nativeRows (.inr ⟨true, false, 0, 0⟩)) bRows bPick42 = true := by decide +kernel
private def bPick43 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck43 : checkPicks (nativeRows (.inr ⟨true, false, 0, 1⟩)) bRows bPick43 = true := by decide +kernel
private def bPick44 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck44 : checkPicks (nativeRows (.inr ⟨true, false, 0, 2⟩)) bRows bPick44 = true := by decide +kernel
private def bPick45 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck45 : checkPicks (nativeRows (.inr ⟨true, false, 0, 3⟩)) bRows bPick45 = true := by decide +kernel
private def bPick46 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck46 : checkPicks (nativeRows (.inr ⟨true, false, 0, 4⟩)) bRows bPick46 = true := by decide +kernel
private def bPick47 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck47 : checkPicks (nativeRows (.inr ⟨true, false, 0, 5⟩)) bRows bPick47 = true := by decide +kernel
private def bPick48 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck48 : checkPicks (nativeRows (.inr ⟨true, false, 0, 6⟩)) bRows bPick48 = true := by decide +kernel
private def bPick49 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck49 : checkPicks (nativeRows (.inr ⟨true, false, 1, 0⟩)) bRows bPick49 = true := by decide +kernel
private def bPick50 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck50 : checkPicks (nativeRows (.inr ⟨true, false, 1, 1⟩)) bRows bPick50 = true := by decide +kernel
private def bPick51 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck51 : checkPicks (nativeRows (.inr ⟨true, false, 1, 2⟩)) bRows bPick51 = true := by decide +kernel
private def bPick52 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck52 : checkPicks (nativeRows (.inr ⟨true, false, 1, 3⟩)) bRows bPick52 = true := by decide +kernel
private def bPick53 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck53 : checkPicks (nativeRows (.inr ⟨true, false, 1, 4⟩)) bRows bPick53 = true := by decide +kernel
private def bPick54 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck54 : checkPicks (nativeRows (.inr ⟨true, false, 1, 5⟩)) bRows bPick54 = true := by decide +kernel
private def bPick55 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck55 : checkPicks (nativeRows (.inr ⟨true, false, 1, 6⟩)) bRows bPick55 = true := by decide +kernel
private def bPick56 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck56 : checkPicks (nativeRows (.inr ⟨true, false, 2, 0⟩)) bRows bPick56 = true := by decide +kernel
private def bPick57 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck57 : checkPicks (nativeRows (.inr ⟨true, false, 2, 1⟩)) bRows bPick57 = true := by decide +kernel
private def bPick58 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck58 : checkPicks (nativeRows (.inr ⟨true, false, 2, 2⟩)) bRows bPick58 = true := by decide +kernel
private def bPick59 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck59 : checkPicks (nativeRows (.inr ⟨true, false, 2, 3⟩)) bRows bPick59 = true := by decide +kernel
private def bPick60 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck60 : checkPicks (nativeRows (.inr ⟨true, false, 2, 4⟩)) bRows bPick60 = true := by decide +kernel
private def bPick61 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck61 : checkPicks (nativeRows (.inr ⟨true, false, 2, 5⟩)) bRows bPick61 = true := by decide +kernel
private def bPick62 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck62 : checkPicks (nativeRows (.inr ⟨true, false, 2, 6⟩)) bRows bPick62 = true := by decide +kernel
private def bPick63 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck63 : checkPicks (nativeRows (.inr ⟨true, true, 0, 0⟩)) bRows bPick63 = true := by decide +kernel
private def bPick64 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck64 : checkPicks (nativeRows (.inr ⟨true, true, 0, 1⟩)) bRows bPick64 = true := by decide +kernel
private def bPick65 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck65 : checkPicks (nativeRows (.inr ⟨true, true, 0, 2⟩)) bRows bPick65 = true := by decide +kernel
private def bPick66 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck66 : checkPicks (nativeRows (.inr ⟨true, true, 0, 3⟩)) bRows bPick66 = true := by decide +kernel
private def bPick67 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck67 : checkPicks (nativeRows (.inr ⟨true, true, 0, 4⟩)) bRows bPick67 = true := by decide +kernel
private def bPick68 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck68 : checkPicks (nativeRows (.inr ⟨true, true, 0, 5⟩)) bRows bPick68 = true := by decide +kernel
private def bPick69 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck69 : checkPicks (nativeRows (.inr ⟨true, true, 0, 6⟩)) bRows bPick69 = true := by decide +kernel
private def bPick70 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck70 : checkPicks (nativeRows (.inr ⟨true, true, 1, 0⟩)) bRows bPick70 = true := by decide +kernel
private def bPick71 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck71 : checkPicks (nativeRows (.inr ⟨true, true, 1, 1⟩)) bRows bPick71 = true := by decide +kernel
private def bPick72 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck72 : checkPicks (nativeRows (.inr ⟨true, true, 1, 2⟩)) bRows bPick72 = true := by decide +kernel
private def bPick73 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck73 : checkPicks (nativeRows (.inr ⟨true, true, 1, 3⟩)) bRows bPick73 = true := by decide +kernel
private def bPick74 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck74 : checkPicks (nativeRows (.inr ⟨true, true, 1, 4⟩)) bRows bPick74 = true := by decide +kernel
private def bPick75 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck75 : checkPicks (nativeRows (.inr ⟨true, true, 1, 5⟩)) bRows bPick75 = true := by decide +kernel
private def bPick76 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck76 : checkPicks (nativeRows (.inr ⟨true, true, 1, 6⟩)) bRows bPick76 = true := by decide +kernel
private def bPick77 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck77 : checkPicks (nativeRows (.inr ⟨true, true, 2, 0⟩)) bRows bPick77 = true := by decide +kernel
private def bPick78 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck78 : checkPicks (nativeRows (.inr ⟨true, true, 2, 1⟩)) bRows bPick78 = true := by decide +kernel
private def bPick79 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck79 : checkPicks (nativeRows (.inr ⟨true, true, 2, 2⟩)) bRows bPick79 = true := by decide +kernel
private def bPick80 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck80 : checkPicks (nativeRows (.inr ⟨true, true, 2, 3⟩)) bRows bPick80 = true := by decide +kernel
private def bPick81 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck81 : checkPicks (nativeRows (.inr ⟨true, true, 2, 4⟩)) bRows bPick81 = true := by decide +kernel
private def bPick82 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck82 : checkPicks (nativeRows (.inr ⟨true, true, 2, 5⟩)) bRows bPick82 = true := by decide +kernel
private def bPick83 : List Pick := [(2,0), (2,6), (2,5), (0,30), (0,0), (0,11), (0,1), (0,17), (2,3), (0,12), (0,2), (0,20), (2,10), (0,13), (0,3), (0,23), (0,14), (0,4), (0,16), (0,19), (0,22), (0,28), (0,44), (2,8), (1,9), (0,40), (1,7), (0,56), (0,27), (0,33), (0,36), (0,29), (2,4), (0,31), (0,34), (0,15), (0,26), (0,9), (0,18), (0,10), (0,21), (1,11), (0,25), (0,32), (0,35), (1,1), (1,2), (0,5), (0,6), (2,2), (2,1), (0,37), (2,11), (1,4), (0,38), (2,7), (0,52), (0,50), (2,9), (1,8), (0,55), (0,54), (0,53), (0,7), (0,24), (0,8), (0,41), (1,10), (0,47), (1,3), (0,51), (0,49), (0,39), (0,48), (0,43), (0,42), (0,46), (0,45), (1,5), (1,6), (1,0)]
private theorem bCheck83 : checkPicks (nativeRows (.inr ⟨true, true, 2, 6⟩)) bRows bPick83 = true := by decide +kernel
theorem projectB (r v : Bool) (q : Fin 3) (o : Fin 7) (x : Fin 49 → ℚ)
    (ub : ∀ t ∈ (nativeRows (.inr ⟨r, v, q.val, o.val⟩)).1.toList, RowSatLe x t)
    (eq : ∀ t ∈ (nativeRows (.inr ⟨r, v, q.val, o.val⟩)).2.toList, RowSatEq x t) :
    ∀ t ∈ bRows, RowSatLe x t := by
  cases r <;> cases v <;> fin_cases q <;> fin_cases o
  · exact checkPicks_sound x _ ub eq bRows bPick0 bCheck0
  · exact checkPicks_sound x _ ub eq bRows bPick1 bCheck1
  · exact checkPicks_sound x _ ub eq bRows bPick2 bCheck2
  · exact checkPicks_sound x _ ub eq bRows bPick3 bCheck3
  · exact checkPicks_sound x _ ub eq bRows bPick4 bCheck4
  · exact checkPicks_sound x _ ub eq bRows bPick5 bCheck5
  · exact checkPicks_sound x _ ub eq bRows bPick6 bCheck6
  · exact checkPicks_sound x _ ub eq bRows bPick7 bCheck7
  · exact checkPicks_sound x _ ub eq bRows bPick8 bCheck8
  · exact checkPicks_sound x _ ub eq bRows bPick9 bCheck9
  · exact checkPicks_sound x _ ub eq bRows bPick10 bCheck10
  · exact checkPicks_sound x _ ub eq bRows bPick11 bCheck11
  · exact checkPicks_sound x _ ub eq bRows bPick12 bCheck12
  · exact checkPicks_sound x _ ub eq bRows bPick13 bCheck13
  · exact checkPicks_sound x _ ub eq bRows bPick14 bCheck14
  · exact checkPicks_sound x _ ub eq bRows bPick15 bCheck15
  · exact checkPicks_sound x _ ub eq bRows bPick16 bCheck16
  · exact checkPicks_sound x _ ub eq bRows bPick17 bCheck17
  · exact checkPicks_sound x _ ub eq bRows bPick18 bCheck18
  · exact checkPicks_sound x _ ub eq bRows bPick19 bCheck19
  · exact checkPicks_sound x _ ub eq bRows bPick20 bCheck20
  · exact checkPicks_sound x _ ub eq bRows bPick21 bCheck21
  · exact checkPicks_sound x _ ub eq bRows bPick22 bCheck22
  · exact checkPicks_sound x _ ub eq bRows bPick23 bCheck23
  · exact checkPicks_sound x _ ub eq bRows bPick24 bCheck24
  · exact checkPicks_sound x _ ub eq bRows bPick25 bCheck25
  · exact checkPicks_sound x _ ub eq bRows bPick26 bCheck26
  · exact checkPicks_sound x _ ub eq bRows bPick27 bCheck27
  · exact checkPicks_sound x _ ub eq bRows bPick28 bCheck28
  · exact checkPicks_sound x _ ub eq bRows bPick29 bCheck29
  · exact checkPicks_sound x _ ub eq bRows bPick30 bCheck30
  · exact checkPicks_sound x _ ub eq bRows bPick31 bCheck31
  · exact checkPicks_sound x _ ub eq bRows bPick32 bCheck32
  · exact checkPicks_sound x _ ub eq bRows bPick33 bCheck33
  · exact checkPicks_sound x _ ub eq bRows bPick34 bCheck34
  · exact checkPicks_sound x _ ub eq bRows bPick35 bCheck35
  · exact checkPicks_sound x _ ub eq bRows bPick36 bCheck36
  · exact checkPicks_sound x _ ub eq bRows bPick37 bCheck37
  · exact checkPicks_sound x _ ub eq bRows bPick38 bCheck38
  · exact checkPicks_sound x _ ub eq bRows bPick39 bCheck39
  · exact checkPicks_sound x _ ub eq bRows bPick40 bCheck40
  · exact checkPicks_sound x _ ub eq bRows bPick41 bCheck41
  · exact checkPicks_sound x _ ub eq bRows bPick42 bCheck42
  · exact checkPicks_sound x _ ub eq bRows bPick43 bCheck43
  · exact checkPicks_sound x _ ub eq bRows bPick44 bCheck44
  · exact checkPicks_sound x _ ub eq bRows bPick45 bCheck45
  · exact checkPicks_sound x _ ub eq bRows bPick46 bCheck46
  · exact checkPicks_sound x _ ub eq bRows bPick47 bCheck47
  · exact checkPicks_sound x _ ub eq bRows bPick48 bCheck48
  · exact checkPicks_sound x _ ub eq bRows bPick49 bCheck49
  · exact checkPicks_sound x _ ub eq bRows bPick50 bCheck50
  · exact checkPicks_sound x _ ub eq bRows bPick51 bCheck51
  · exact checkPicks_sound x _ ub eq bRows bPick52 bCheck52
  · exact checkPicks_sound x _ ub eq bRows bPick53 bCheck53
  · exact checkPicks_sound x _ ub eq bRows bPick54 bCheck54
  · exact checkPicks_sound x _ ub eq bRows bPick55 bCheck55
  · exact checkPicks_sound x _ ub eq bRows bPick56 bCheck56
  · exact checkPicks_sound x _ ub eq bRows bPick57 bCheck57
  · exact checkPicks_sound x _ ub eq bRows bPick58 bCheck58
  · exact checkPicks_sound x _ ub eq bRows bPick59 bCheck59
  · exact checkPicks_sound x _ ub eq bRows bPick60 bCheck60
  · exact checkPicks_sound x _ ub eq bRows bPick61 bCheck61
  · exact checkPicks_sound x _ ub eq bRows bPick62 bCheck62
  · exact checkPicks_sound x _ ub eq bRows bPick63 bCheck63
  · exact checkPicks_sound x _ ub eq bRows bPick64 bCheck64
  · exact checkPicks_sound x _ ub eq bRows bPick65 bCheck65
  · exact checkPicks_sound x _ ub eq bRows bPick66 bCheck66
  · exact checkPicks_sound x _ ub eq bRows bPick67 bCheck67
  · exact checkPicks_sound x _ ub eq bRows bPick68 bCheck68
  · exact checkPicks_sound x _ ub eq bRows bPick69 bCheck69
  · exact checkPicks_sound x _ ub eq bRows bPick70 bCheck70
  · exact checkPicks_sound x _ ub eq bRows bPick71 bCheck71
  · exact checkPicks_sound x _ ub eq bRows bPick72 bCheck72
  · exact checkPicks_sound x _ ub eq bRows bPick73 bCheck73
  · exact checkPicks_sound x _ ub eq bRows bPick74 bCheck74
  · exact checkPicks_sound x _ ub eq bRows bPick75 bCheck75
  · exact checkPicks_sound x _ ub eq bRows bPick76 bCheck76
  · exact checkPicks_sound x _ ub eq bRows bPick77 bCheck77
  · exact checkPicks_sound x _ ub eq bRows bPick78 bCheck78
  · exact checkPicks_sound x _ ub eq bRows bPick79 bCheck79
  · exact checkPicks_sound x _ ub eq bRows bPick80 bCheck80
  · exact checkPicks_sound x _ ub eq bRows bPick81 bCheck81
  · exact checkPicks_sound x _ ub eq bRows bPick82 bCheck82
  · exact checkPicks_sound x _ ub eq bRows bPick83 bCheck83

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
end UnitOfBetaKernelTableRowsB

-- Source unit BetaKernelTableVectorsB.lean
section UnitOfBetaKernelTableVectorsB
set_option Elab.async false
open Lean Elab Command
namespace ProximityPrize.SubmissionBinaryLower
open B6401Params hiding A
open B6407HybridP64 (A)
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6407IntFarkas B6407T4Rows B6401Char2ODE B6407Table4Common B6407Table4NonK
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4600
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

namespace B6407Table4K
attribute [local irreducible] buildT4BRows baseT4Rows
noncomputable def pointB {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) : Fin 49 → ℚ := t4bVec (geometryVec S K) D.W_F
theorem geometryFromData_vector {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (c0 c1 : Fld) (L : Fld[X]) (hc0 : c0≠0)
    (hNdom_eq : Ndom=C c0*X+C c1*X^2+L^4) (hNdom_deg : Ndom.natDegree=N)
    (hL4 : 4*L.natDegree=N) (hd1 : Ndom.derivative=C c0) (hd2 : hasse 2 Ndom=C c1)
    (cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen : ℕ)
    (hcLoD : 0 < cLoDen) (hcHiD : 0 < cHiDen) (hloGD : 0 < loGDen) (hhiGD : 0 < hiGDen)
    (hcLo : (cLoNum : ℚ) / (cLoDen : ℚ) ≤ (D.W_F : ℚ) / (wY : ℚ))
    (hcHi : (D.W_F : ℚ) / (wY : ℚ) ≤ (cHiNum : ℚ) / (cHiDen : ℚ))
    (hloG : (loGDen : ℤ) * ((D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)) ≥ (loGNum * N : ℤ))
    (hhiG : hiGNum < hiGDen → (hiGDen : ℤ) * ((D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)) ≤ (hiGNum * N : ℤ)) :
    ∃ br : T4BBranch, br.q1Case < 3 ∧ br.odeCase < 7 ∧
      let rows := buildT4BRows br cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
      ∃ x : Fin 49 → ℚ,
        x = pointB S K ∧
        (∀ j, 0 ≤ x j) ∧
        x ⟨0, by decide⟩ = (D.n0 : ℚ) / (N : ℚ) ∧ x ⟨1, by decide⟩ = (D.n1 : ℚ) / (N : ℚ) ∧
        x ⟨2, by decide⟩ = (D.n2 : ℚ) / (N : ℚ) ∧ x ⟨3, by decide⟩ = (D.n3 : ℚ) / (N : ℚ) ∧
        x ⟨4, by decide⟩ = (D.nt : ℚ) / (N : ℚ) ∧
        x ⟨5, by decide⟩ = (D.a0 : ℚ) / (N : ℚ) ∧ x ⟨6, by decide⟩ = (D.a1 : ℚ) / (N : ℚ) ∧ x ⟨7, by decide⟩ = (D.a2 : ℚ) / (N : ℚ) ∧ x ⟨8, by decide⟩ = (D.a3 : ℚ) / (N : ℚ) ∧ x ⟨48, by decide⟩ = (D.W_F : ℚ) / (wY : ℚ) ∧
        (∀ r ∈ rows.1.toList, RowValid 49 r ∧ RowSatLe x r) ∧
        (∀ r ∈ rows.2.toList, RowValid 49 r ∧ RowSatEq x r) := by
  classical
  let v := geometryVec S K
  let br := geometryBranch S K c0 c1
  let x := t4bVec v D.W_F
  have hq1_lt := (geometryBranch_bounds S K c0 c1).1
  have hode_lt := (geometryBranch_bounds S K c0 c1).2
  refine ⟨br, hq1_lt, hode_lt, x, rfl, geometryNonneg S K, (geometryCoord0 S K), (geometryCoord1 S K), (geometryCoord2 S K), (geometryCoord3 S K), (geometryCoord4 S K), (geometryCoord5 S K), (geometryCoord6 S K), (geometryCoord7 S K), (geometryCoord8 S K), (geometryCoord9 S K), ?_⟩
  have hBS := D.baseT4Rows_sat (nv := 49) (ic := 48) (by omega) (by omega)
    cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen hcLoD hcHiD hloGD hhiGD x
    (geometryCoord0 S K) (geometryCoord1 S K) (geometryCoord2 S K) (geometryCoord3 S K) (geometryCoord4 S K) (geometryCoord5 S K) (geometryCoord6 S K) (geometryCoord7 S K) (geometryCoord8 S K) (geometryCoord9 S K) hcLo hcHi hloG hhiG
  have sat := geometryRows br cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
    hcLoD hcHiD hloGD hhiGD v D.W_F hBS
    (geometry_heq_nat S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_hub_nat1 S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_hub_nat2 S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_hR_nat S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_hV_nat S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_hQ1_nat S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_ode0 S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_ode1 S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1 hd2)
    (geometry_ode2 S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_ode3 S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_ode4 S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_ode5 S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    (geometry_ode6 S K c0 c1 L hc0 hNdom_eq hNdom_deg hL4 hd1)
    hode_lt
  exact sat
end B6407Table4K
end ProximityPrize.SubmissionBinaryLower
end UnitOfBetaKernelTableVectorsB

-- Source unit BetaKernelTableB.lean
section UnitOfBetaKernelTableB
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407T4Rows B6407IntFarkas B6407Table4Common
open B6407Table4K B6407Table4NonK B6407UniformExclusion

set_option maxHeartbeats 2600000
set_option maxRecDepth 5600

private theorem nativeDegreeB {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (i : ℕ) (hi : i < 48) (v : ℕ) (eq : geometryVec S K ⟨i, hi⟩ = v) :
    pointB S K ⟨i, Nat.lt_trans hi (by decide)⟩ = (v : ℚ) / (N : ℚ) :=
  (valueAt (geometryVec S K) D.W_F i hi).trans
    (congrArg (fun a : ℕ => (a : ℚ) / (N : ℚ)) eq)

theorem coordinatesB {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) :
    let x := pointB S K
    x 0 = D.n0 / (N : ℚ) ∧ x 1 = D.n1 / (N : ℚ) ∧
    x 2 = D.n2 / (N : ℚ) ∧ x 3 = D.n3 / (N : ℚ) ∧ x 4 = D.nt / (N : ℚ) ∧
    x 5 = D.a0 / (N : ℚ) ∧ x 6 = D.a1 / (N : ℚ) ∧
    x 7 = D.a2 / (N : ℚ) ∧ x 8 = D.a3 / (N : ℚ) ∧
    x 9 = ((2 * S.p.natDegree : ℕ) : ℚ) / (N : ℚ) ∧ x 10 = K.K1.natDegree / (N : ℚ) ∧
    x 11 = (D.gj 2).natDegree / (N : ℚ) ∧ x 12 = (D.gj 1).natDegree / (N : ℚ) ∧
    x 13 = K.M0s.natDegree / (N : ℚ) ∧ x 14 = S.R.natDegree / (N : ℚ) ∧
    x 15 = S.UP.natDegree / (N : ℚ) ∧ x 16 = K.Lam1.natDegree / (N : ℚ) ∧
    x 17 = S.D1.natDegree / (N : ℚ) ∧ x 18 = S.n1U / (N : ℚ) ∧
    x 19 = S.n2U / (N : ℚ) ∧ x 20 = S.n3U / (N : ℚ) ∧ x 48 = D.W_F / (wY : ℚ) :=
  ⟨geometryCoord0 S K, geometryCoord1 S K, geometryCoord2 S K, geometryCoord3 S K,
    geometryCoord4 S K, geometryCoord5 S K, geometryCoord6 S K, geometryCoord7 S K,
    geometryCoord8 S K,
    nativeDegreeB S K 9 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 10 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 11 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 12 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 13 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 14 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 15 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 16 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 17 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 18 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 19 (by decide) _ (by simp only [geometryVec]),
    nativeDegreeB S K 20 (by decide) _ (by simp only [geometryVec]),
    geometryCoord9 S K⟩


/-- A caller that has already constructed the native K data can keep the same
K and hence the same degree coordinates in adjacent argument branches. -/
theorem realizeB_at {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S)
    (window : Window D) :
    (∀ i, 0 ≤ pointB S K i) ∧ ∀ row ∈ bRows, RowSatLe (pointB S K) row := by
  classical
  obtain ⟨c0,c1,L,hc0,hN,hd,hL,_,h1,h2,_,_⟩ := Ndom_decomp
  obtain ⟨br,hq,ho,x,hx,nn,_,_,_,_,_,_,_,_,_,_,ub,eq⟩ :=
    geometryFromData_vector S K c0 c1 L hc0 hN hd hL h1 h2
      5242874 1048575 28 5 0 1 1 1 (by decide) (by decide) (by decide) (by decide)
      Window.lower window.upper (by simpa using window.gapLo) (by omega)
  subst x
  refine ⟨nn, projectB br.rGt br.vCancel ⟨br.q1Case,hq⟩ ⟨br.odeCase,ho⟩ _ ?_ ?_⟩
  · intro row h
    exact (ub row h).2
  · intro row h
    exact (eq row h).2


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
end UnitOfBetaKernelTableB

-- Source unit BetaKernelTableEndpoints.lean
section UnitOfBetaKernelTableEndpoints
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6402HardFactor B6407Table4Common B6407NativePlace
open B6407Table4NonK B6407Table4K B6407NativeLabelAssembly

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem nativeWindow {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} {d : NativeAt f z P Az}
    (low : GeometricRepresentative d) : Window d.D := by
  refine ⟨?_, ?_⟩
  · have upper : (d.D.W_F : ℚ) ≤ 5607000 := by exact_mod_cast low.degreeHi
    change (d.D.W_F : ℚ) / 1048575 ≤ 28 / 5
    linarith
  · have lo := low.gapLo
    rw [gap_native] at lo
    rw [show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide +kernel]
    exact lo

theorem realizeA_gate {D : KerD45Data} (S : KerD45Syzygy D) (Pnonzero : S.P0 ≠ 0)
    (gate : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 469000) (window : Window D) :
    (∀ i, 0 ≤ pointA S i) ∧ ∀ row ∈ aRows, RowSatLe (pointA S) row :=
  realizeA S Pnonzero (native_nonzero_P0_requires_M21 S Pnonzero gate) window



end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
end UnitOfBetaKernelTableEndpoints
