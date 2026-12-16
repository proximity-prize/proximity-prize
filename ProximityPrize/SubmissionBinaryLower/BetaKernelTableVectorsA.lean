import ProximityPrize.SubmissionBinaryLower.Binary6407PrefixProfileCoordinates1
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4KPart23
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4NonK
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
