import ProximityPrize.SubmissionBinaryLower.B6401Table4Data2

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 1024

namespace ProximityPrize.SubmissionBinaryLower
namespace B6401Table4Common

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401Params hiding D
open B6401KerDOrders B6401IntFarkas B6401T4Rows
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X

local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

namespace KerD45Data

variable (D : KerD45Data)


/-! ### Part 6: Coefficient Matrix `M`, `T4ABranch.det`, and `T4ABranch.p0Zero` -/

/-- The `3 × 3` matrix `M = [[P_0, C_0, B_0], [P_1, C_1, B_1], [P_2, C_2, B_2]]` over `Fld[T]`. -/
noncomputable def coeffMat : Matrix (Fin 3) (Fin 3) Fld[X] :=
  Matrix.of fun j c => match c.val with | 0 => D.Pj j | 1 => D.Cj j | _ => D.Bj j

noncomputable def detM : Fld[X] := D.coeffMat.det

lemma two_mul_natDegree_detM_le : 2 * D.detM.natDegree ≤ 3 * D.W_F - 8 * wY + 1 := by
  have hdet : D.detM =
      D.Pj 0 * D.Cj 1 * D.Bj 2 + D.Cj 0 * D.Bj 1 * D.Pj 2 + D.Bj 0 * D.Pj 1 * D.Cj 2 +
      D.Pj 2 * D.Cj 1 * D.Bj 0 + D.Cj 2 * D.Bj 1 * D.Pj 0 + D.Bj 2 * D.Pj 1 * D.Cj 0 := by
    unfold detM coeffMat; rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, sub_eq_add_neg, CharTwo.neg_eq]
    ring
  have h5 := D.hWF_lo
  have hterm : ∀ (j0 j1 j2 : Fin 3), j0.val + j1.val + j2.val = 3 →
      2 * (D.Pj j0 * D.Cj j1 * D.Bj j2).natDegree ≤ 3 * D.W_F - 8 * wY + 1 := by
    intro j0 j1 j2 hsum
    have hp := D.two_mul_natDegree_Pj_le j0
    have hc := D.two_mul_natDegree_Cj_le j1
    have hb := D.two_mul_natDegree_Bj_le j2
    have hnd : (D.Pj j0 * D.Cj j1 * D.Bj j2).natDegree ≤ (D.Pj j0).natDegree + (D.Cj j1).natDegree + (D.Bj j2).natDegree :=
      natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)
    have hlt0 := j0.isLt; have hlt1 := j1.isLt; have hlt2 := j2.isLt
    have hsumw : 2 * j0.val * wY + (2 * j1.val + 1) * wY + (2 * j2.val + 1) * wY = 8 * wY := by
      have h8 : 2 * j0.val + (2 * j1.val + 1) + (2 * j2.val + 1) = 8 := by omega
      calc 2 * j0.val * wY + (2 * j1.val + 1) * wY + (2 * j2.val + 1) * wY
          = (2 * j0.val + (2 * j1.val + 1) + (2 * j2.val + 1)) * wY := by ring
        _ = 8 * wY := by rw [h8]
    have hle0 : 2 * j0.val * wY ≤ D.W_F := by
      have h4 : 2 * j0.val * wY ≤ 4 * wY := Nat.mul_le_mul_right wY (by omega)
      have hw1 : 1 ≤ wY := by norm_num [wY]
      omega
    have hle1 : (2 * j1.val + 1) * wY ≤ D.W_F + 1 :=
      (Nat.mul_le_mul_right wY (show 2 * j1.val + 1 ≤ 5 by omega)).trans h5
    by_cases hB0 : D.Bj j2 = 0
    · simp [hB0]
    · have hle2 : (2 * j2.val + 1) * wY ≤ D.W_F := by
        have hnz : (D.Bj j2).coeff (D.Bj j2).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hB0
        rw [coeff_Bj] at hnz
        obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
        split_ifs at he with hc'
        · have hm := (mem_kerDIdxFinset_iff wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
          rcases hc' with ⟨h1, h2, h3, h4⟩
          rw [h1, h2, h3, h4] at hm
          simp only [zero_mul, zero_add] at hm
          have : 1 * wY + 2 * j2.val * wY = (2 * j2.val + 1) * wY := by ring
          omega
        · exact absurd rfl he
      omega
  rw [hdet]
  have hmax : ∀ a b : Fld[X], 2 * a.natDegree ≤ 3 * D.W_F - 8 * wY + 1 →
      2 * b.natDegree ≤ 3 * D.W_F - 8 * wY + 1 → 2 * (a + b).natDegree ≤ 3 * D.W_F - 8 * wY + 1 := fun a b ha hb => by
    have := natDegree_add_le a b; omega
  repeat apply hmax
  · exact hterm 0 1 2 rfl
  · rw [show D.Cj 0 * D.Bj 1 * D.Pj 2 = D.Pj 2 * D.Cj 0 * D.Bj 1 by ring]; exact hterm 2 0 1 rfl
  · rw [show D.Bj 0 * D.Pj 1 * D.Cj 2 = D.Pj 1 * D.Cj 2 * D.Bj 0 by ring]; exact hterm 1 2 0 rfl
  · exact hterm 2 1 0 rfl
  · rw [show D.Cj 2 * D.Bj 1 * D.Pj 0 = D.Pj 0 * D.Cj 2 * D.Bj 1 by ring]; exact hterm 0 2 1 rfl
  · rw [show D.Bj 2 * D.Pj 1 * D.Cj 0 = D.Pj 1 * D.Cj 0 * D.Bj 2 by ring]; exact hterm 1 0 2 rfl

def detOrd (k : ℕ) : ℕ :=
  if k ≤ 1 then 0 else if k = 2 then 2 else 5 + 3 * (k - 3)

lemma pow_dvd_detM (i : Idx) :
    (X - C (BinaryIRSProfile.domain i ^ 2)) ^ detOrd (D.k i) ∣ D.detM := by
  set x0 := BinaryIRSProfile.domain i
  set y0 := D.y i
  set t0 := x0 ^ 2
  have hdet_sh : D.detM =
      D.A0sh y0 0 * D.A1sh x0 y0 1 * D.Bsh y0 2 + D.A1sh x0 y0 0 * D.Bsh y0 1 * D.A0sh y0 2 +
      D.Bsh y0 0 * D.A0sh y0 1 * D.A1sh x0 y0 2 + D.A0sh y0 2 * D.A1sh x0 y0 1 * D.Bsh y0 0 +
      D.A1sh x0 y0 2 * D.Bsh y0 1 * D.A0sh y0 0 + D.Bsh y0 2 * D.A0sh y0 1 * D.A1sh x0 y0 0 := by
    let L : Matrix (Fin 3) (Fin 3) Fld[X] :=
      Matrix.of fun r c =>
        match r.val, c.val with
        | 0, 0 => 1 | 0, 1 => C (y0 ^ 2) | 0, 2 => C (y0 ^ 4)
        | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0
    let R : Matrix (Fin 3) (Fin 3) Fld[X] :=
      Matrix.of fun r c =>
        match r.val, c.val with
        | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => C y0 | 2, 1 => C x0 | 2, 2 => 1 | _, _ => 0
    let M1 : Matrix (Fin 3) (Fin 3) Fld[X] :=
      Matrix.of fun j c =>
        match c.val with
        | 0 => D.Pj j + C y0 * D.Bj j
        | 1 => D.Cj j + C x0 * D.Bj j
        | _ => D.Bj j
    let Msh : Matrix (Fin 3) (Fin 3) Fld[X] :=
      Matrix.of fun j c => match c.val with | 0 => D.A0sh y0 j | 1 => D.A1sh x0 y0 j | _ => D.Bsh y0 j
    have hM1 : M1 = D.coeffMat * R := Matrix.ext fun j c => by
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases c <;>
        (simp only [M1, R, coeffMat, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]; ring)
    have hMsh : Msh = L * M1 := Matrix.ext fun j c => by
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases j <;> fin_cases c <;>
        (simp only [Msh, L, M1, A0sh, A1sh, Bsh, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]; ring)
    have hdetL : L.det = 1 := by
      rw [Matrix.det_fin_three]
      simp only [L, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
    have hdetR : R.det = 1 := by
      rw [Matrix.det_fin_three]
      simp only [R, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
    have hdetEq : D.detM = Msh.det := by
      rw [hMsh, hM1, Matrix.det_mul, Matrix.det_mul, hdetL, hdetR, one_mul, mul_one]; rfl
    rw [hdetEq, Matrix.det_fin_three]
    simp only [Msh, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, sub_eq_add_neg, CharTwo.neg_eq]
    ring
  rw [hdet_sh]
  have hterm : ∀ (j0 j1 j2 : Fin 3), j0.val + j1.val + j2.val = 3 →
      (X - C t0) ^ detOrd (D.k i) ∣ D.A0sh y0 j0 * D.A1sh x0 y0 j1 * D.Bsh y0 j2 := by
    intro j0 j1 j2 hsum
    have h0 := (D.local_shifted_ords i j0).1
    have h1 := (D.local_shifted_ords i j1).2.1
    have h2 := (D.local_shifted_ords i j2).2.2
    have hle : detOrd (D.k i) ≤ (D.k i - j0.val) + (D.k i - j1.val) + (D.k i - 1 - j2.val) := by
      unfold detOrd; split_ifs <;> omega
    exact (pow_dvd_pow (X - C t0) hle).trans (by rw [pow_add, pow_add]; exact mul_dvd_mul (mul_dvd_mul h0 h1) h2)
  repeat apply dvd_add
  · exact hterm 0 1 2 rfl
  · rw [show D.A1sh x0 y0 0 * D.Bsh y0 1 * D.A0sh y0 2 = D.A0sh y0 2 * D.A1sh x0 y0 0 * D.Bsh y0 1 by ring]
    exact hterm 2 0 1 rfl
  · rw [show D.Bsh y0 0 * D.A0sh y0 1 * D.A1sh x0 y0 2 = D.A0sh y0 1 * D.A1sh x0 y0 2 * D.Bsh y0 0 by ring]
    exact hterm 1 2 0 rfl
  · exact hterm 2 1 0 rfl
  · rw [show D.A1sh x0 y0 2 * D.Bsh y0 1 * D.A0sh y0 0 = D.A0sh y0 0 * D.A1sh x0 y0 2 * D.Bsh y0 1 by ring]
    exact hterm 0 2 1 rfl
  · rw [show D.Bsh y0 2 * D.A0sh y0 1 * D.A1sh x0 y0 0 = D.A0sh y0 1 * D.A1sh x0 y0 0 * D.Bsh y0 2 by ring]
    exact hterm 1 0 2 rfl


private lemma t4_res_row_sat (x : Fin 10 → ℚ) (n1 n2 n3 nt W : ℕ)
    (hx1 : x ⟨1, by omega⟩ = (n1 : ℚ) / (N : ℚ))
    (hx2 : x ⟨2, by omega⟩ = (n2 : ℚ) / (N : ℚ))
    (hx3 : x ⟨3, by omega⟩ = (n3 : ℚ) / (N : ℚ))
    (hx4 : x ⟨4, by omega⟩ = (nt : ℚ) / (N : ℚ))
    (hx9 : x ⟨9, by omega⟩ = (W : ℚ) / (wY : ℚ))
    (hResQ : (n1 : ℚ) + 11 * (n2 : ℚ) + 29 * (n3 : ℚ) + 18 * (nt : ℚ) ≤ 9 * (W : ℚ) - 25 * (wY : ℚ) + 5) :
    RowSatLe x (mkStat [(1, cI 1), (2, cI 11), (3, cI 29), (4, cI 18), (9, cH (-9))] (-50)) := by
  have hc_nn : (0 : ℚ) ≤ (W : ℚ) / (wY : ℚ) := by positivity
  have hN_eq : (N : ℚ) = 2 * (wY : ℚ) + 2 := by exact_mod_cast two_mul_wY_add_two.symm
  rw [rowSatLe_mkStat_iff]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    show (1 : ℕ) < 10 by omega, show (2 : ℕ) < 10 by omega, show (3 : ℕ) < 10 by omega,
    show (4 : ℕ) < 10 by omega, show (9 : ℕ) < 10 by omega, ↓reduceDIte,
    hx1, hx2, hx3, hx4, hx9, cI_mul_div_N, cH_mul_c_eq]
  push_cast; rw [hN_eq]; linarith

private lemma t4_det_row_sat (x : Fin 10 → ℚ) (n2 n3 nt W : ℕ)
    (hx2 : x ⟨2, by omega⟩ = (n2 : ℚ) / (N : ℚ))
    (hx3 : x ⟨3, by omega⟩ = (n3 : ℚ) / (N : ℚ))
    (hx4 : x ⟨4, by omega⟩ = (nt : ℚ) / (N : ℚ))
    (hx9 : x ⟨9, by omega⟩ = (W : ℚ) / (wY : ℚ))
    (hDetQ : 2 * (2 * (n2 : ℚ) + 5 * (n3 : ℚ) + 3 * (nt : ℚ)) ≤ 3 * (W : ℚ) - 8 * (wY : ℚ) + 1) :
    RowSatLe x (mkStat [(2, cI 2), (3, cI 5), (4, cI 3), (9, cQ (-3))] (-8)) := by
  have hc_nn : (0 : ℚ) ≤ (W : ℚ) / (wY : ℚ) := by positivity
  have hN_eq : (N : ℚ) = 2 * (wY : ℚ) + 2 := by exact_mod_cast two_mul_wY_add_two.symm
  rw [rowSatLe_mkStat_iff]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    show (2 : ℕ) < 10 by omega, show (3 : ℕ) < 10 by omega, show (4 : ℕ) < 10 by omega,
    show (9 : ℕ) < 10 by omega, ↓reduceDIte,
    hx2, hx3, hx4, hx9, cI_mul_div_N, cQ_mul_c_eq]
  push_cast; rw [hN_eq]; linarith

private lemma t4_p0Zero_row_sat (x : Fin 10 → ℚ) (a1 a2 a3 W : ℕ)
    (hx6 : x ⟨6, by omega⟩ = (a1 : ℚ) / (N : ℚ))
    (hx7 : x ⟨7, by omega⟩ = (a2 : ℚ) / (N : ℚ))
    (hx8 : x ⟨8, by omega⟩ = (a3 : ℚ) / (N : ℚ))
    (hx9 : x ⟨9, by omega⟩ = (W : ℚ) / (wY : ℚ))
    (h2aQ : 2 * (a1 : ℚ) + 4 * (a2 : ℚ) + 6 * (a3 : ℚ) ≤ 2 * (W : ℚ) - 6 * (wY : ℚ) + 2) :
    RowSatLe x (mkStat [(6, cI 2), (7, cI 4), (8, cI 6), (9, cI (-1))] (-12)) := by
  have hc_nn : (0 : ℚ) ≤ (W : ℚ) / (wY : ℚ) := by positivity
  have hN_eq : (N : ℚ) = 2 * (wY : ℚ) + 2 := by exact_mod_cast two_mul_wY_add_two.symm
  rw [rowSatLe_mkStat_iff]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    show (6 : ℕ) < 10 by omega, show (7 : ℕ) < 10 by omega, show (8 : ℕ) < 10 by omega,
    show (9 : ℕ) < 10 by omega, ↓reduceDIte,
    hx6, hx7, hx8, hx9, cI_mul_div_N, cI_mul_c_eq]
  push_cast; rw [hN_eq]; linarith

/-- **Theorem (`T4ABranch.det`):** If `detM ≠ 0`, then `D` produces an explicit feasible vector
`x : Fin 10 → ℚ` for `buildT4ARows .det`! -/
theorem table4_det_sat (hdet : D.detM ≠ 0)
    (cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen : ℕ)
    (hcLoD : 0 < cLoDen) (hcHiD : 0 < cHiDen) (hloGD : 0 < loGDen) (hhiGD : 0 < hiGDen)
    (hcLo : (cLoNum : ℚ) / (cLoDen : ℚ) ≤ (D.W_F : ℚ) / (wY : ℚ))
    (hcHi : (D.W_F : ℚ) / (wY : ℚ) ≤ (cHiNum : ℚ) / (cHiDen : ℚ))
    (hloG : (loGDen : ℤ) * ((D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)) ≥ (loGNum * N : ℤ))
    (hhiG : hiGNum < hiGDen → (hiGDen : ℤ) * ((D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)) ≤ (hiGNum * N : ℤ)) :
    let rows := buildT4ARows .det cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
    ∃ x : Fin (t4aNumVars .det) → ℚ,
      (∀ j, 0 ≤ x j) ∧
      x ⟨0, by decide⟩ = (D.n0 : ℚ) / (N : ℚ) ∧ x ⟨1, by decide⟩ = (D.n1 : ℚ) / (N : ℚ) ∧
      x ⟨2, by decide⟩ = (D.n2 : ℚ) / (N : ℚ) ∧ x ⟨3, by decide⟩ = (D.n3 : ℚ) / (N : ℚ) ∧
      x ⟨4, by decide⟩ = (D.nt : ℚ) / (N : ℚ) ∧ x ⟨9, by decide⟩ = (D.W_F : ℚ) / (wY : ℚ) ∧
      (∀ r ∈ rows.1.toList, RowValid (t4aNumVars .det) r ∧ RowSatLe x r) ∧
      (∀ r ∈ rows.2.toList, RowValid (t4aNumVars .det) r ∧ RowSatEq x r) := by
  let x : Fin 10 → ℚ := fun j =>
    match j.val with
    | 0 => (D.n0 : ℚ) / (N : ℚ) | 1 => (D.n1 : ℚ) / (N : ℚ)
    | 2 => (D.n2 : ℚ) / (N : ℚ) | 3 => (D.n3 : ℚ) / (N : ℚ)
    | 4 => (D.nt : ℚ) / (N : ℚ) | 5 => (D.a0 : ℚ) / (N : ℚ)
    | 6 => (D.a1 : ℚ) / (N : ℚ) | 7 => (D.a2 : ℚ) / (N : ℚ)
    | 8 => (D.a3 : ℚ) / (N : ℚ) | _ => (D.W_F : ℚ) / (wY : ℚ)
  refine ⟨x, fun j => by dsimp only [x]; split <;> positivity, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  dsimp only [t4aNumVars]
  have hBV := baseT4Rows_valid (nv := 10) (ic := 9) (by omega) (by omega)
    cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen hcLoD hcHiD hloGD hhiGD
  have hBS := D.baseT4Rows_sat (nv := 10) (ic := 9) (by omega) (by omega)
    cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen hcLoD hcHiD hloGD hhiGD x
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcLo hcHi hloG hhiG
  have hc_nn : (0 : ℚ) ≤ (D.W_F : ℚ) / (wY : ℚ) := by positivity
  have hN_eq : (N : ℚ) = 2 * (wY : ℚ) + 2 := by exact_mod_cast two_mul_wY_add_two.symm
  have hResB : D.n1 + 11 * D.n2 + 29 * D.n3 + 18 * D.nt ≤ 9 * D.W_F - 25 * wY + 5 :=
    D.resOrdU0_le_natDegree.trans D.natDegree_ResY_le
  have hDetB : 2 * (2 * D.n2 + 5 * D.n3 + 3 * D.nt) ≤ 3 * D.W_F - 8 * wY + 1 := by
    have hsum : 2 * D.n2 + 5 * D.n3 + 3 * D.nt = ∑ i : Idx, detOrd (D.k i) := by
      have hgen : ∀ S : Finset Idx,
          2 * (S.filter fun i => D.k i = 2).card + 5 * (S.filter fun i => 3 ≤ D.k i).card +
          3 * ∑ i ∈ S, (D.k i - 3) = ∑ i ∈ S, detOrd (D.k i) := by
        intro S
        have hrew : 2 * (S.filter fun i => D.k i = 2).card + 5 * (S.filter fun i => 3 ≤ D.k i).card +
            3 * ∑ i ∈ S, (D.k i - 3) =
            ∑ i ∈ S, ((if D.k i = 2 then 2 else 0) + (if 3 ≤ D.k i then 5 else 0) + 3 * (D.k i - 3)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]; ring
        rw [hrew]; apply Finset.sum_congr rfl; intro i _; unfold detOrd; split_ifs <;> omega
      unfold n2 n3 nt; exact hgen Finset.univ
    have hle := sum_ord_le_natDegree_of_dvd Finset.univ (fun i : Idx => BinaryIRSProfile.domain i ^ 2)
      domain_sq_injective D.detM hdet _ (fun i _ => D.pow_dvd_detM i)
    rw [← hsum] at hle
    have hdeg := D.two_mul_natDegree_detM_le
    omega
  constructor
  · intro r hr
    simp only [buildT4ARows, t4aNumVars, t4aStaticRows, List.toList_toArray, List.mem_append] at hr
    rcases hr with hr | hr
    · exact ⟨hBV.1 r hr, hBS.1 r hr⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · refine ⟨rowValid_mkStat _ _ _ (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> omega), ?_⟩
        refine t4_res_row_sat x D.n1 D.n2 D.n3 D.nt D.W_F rfl rfl rfl rfl rfl ?_
        have h25 : 25 * wY ≤ 9 * D.W_F := by have := D.hWF_lo; have := D.hwY_pos; omega
        have hZ : ((D.n1 + 11 * D.n2 + 29 * D.n3 + 18 * D.nt : ℕ) : ℤ) ≤ 9 * (D.W_F : ℤ) - 25 * (wY : ℤ) + 5 := by omega
        exact_mod_cast hZ
      · refine ⟨rowValid_mkStat _ _ _ (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> omega), ?_⟩
        refine t4_det_row_sat x D.n2 D.n3 D.nt D.W_F rfl rfl rfl rfl ?_
        have h8 : 8 * wY ≤ 3 * D.W_F := by have := D.hWF_lo; have := D.hwY_pos; omega
        have hZ : ((2 * (2 * D.n2 + 5 * D.n3 + 3 * D.nt) : ℕ) : ℤ) ≤ 3 * (D.W_F : ℤ) - 8 * (wY : ℤ) + 1 := by omega
        exact_mod_cast hZ
  · intro r hr
    simp only [buildT4ARows, t4aNumVars, t4aStaticRows, List.toList_toArray, List.append_nil] at hr
    exact ⟨hBV.2 r hr, hBS.2 r hr⟩

/-- Primitive coprime syzygy extraction whenever `detM = 0`. -/
lemma exists_coprime_syzygy (hdet0 : D.detM = 0) :
    ∃ p c b : Fld[X],
      (p ≠ 0 ∨ c ≠ 0 ∨ b ≠ 0) ∧
      (∀ d : Fld[X], d ∣ p → d ∣ c → d ∣ b → IsUnit d) ∧
      (∀ j : Fin 3, p * D.Pj j + c * D.Cj j + b * D.Bj j = 0) := by
  obtain ⟨p0, c0, b0, hne0, hsyzM⟩ := exists_poly_syzygy_of_det_zero
    (algebraMap Fld[X] (RatFunc Fld)) (IsFractionRing.injective Fld[X] (RatFunc Fld))
    (fun x => by
      obtain ⟨⟨n, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors Fld[X]) x
      exact ⟨n, d, nonZeroDivisors.ne_zero d.2, hd⟩)
    D.coeffMat hdet0
  have hsyz0 : ∀ j : Fin 3, p0 * D.Pj j + c0 * D.Cj j + b0 * D.Bj j = 0 := fun j => by
    simpa [coeffMat] using hsyzM j
  obtain ⟨g, p, c, b, hg_ne, hp, hc, hb, hne, hcop⟩ := coprime_triple_of_nonzero_poly hne0
  refine ⟨p, c, b, hne, hcop, fun j => ?_⟩
  apply mul_left_cancel₀ hg_ne
  rw [mul_zero]
  calc g * (p * D.Pj j + c * D.Cj j + b * D.Bj j)
      = (g * p) * D.Pj j + (g * c) * D.Cj j + (g * b) * D.Bj j := by ring
    _ = p0 * D.Pj j + c0 * D.Cj j + b0 * D.Bj j := by rw [← hp, ← hc, ← hb]
    _ = 0 := hsyz0 j

/-- **Theorem (`T4ABranch.p0Zero`):** If `detM = 0` with coprime syzygy `(0, c, b)`, then `D`
produces an explicit feasible vector `x : Fin 10 → ℚ` for `buildT4ARows .p0Zero`! -/
theorem table4_p0Zero_sat {c b : Fld[X]}
    (hne : c ≠ 0 ∨ b ≠ 0)
    (hcop : ∀ d : Fld[X], d ∣ c → d ∣ b → IsUnit d)
    (hsyz : ∀ j : Fin 3, c * D.Cj j + b * D.Bj j = 0)
    (cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen : ℕ)
    (hcLoD : 0 < cLoDen) (hcHiD : 0 < cHiDen) (hloGD : 0 < loGDen) (hhiGD : 0 < hiGDen)
    (hcLo : (cLoNum : ℚ) / (cLoDen : ℚ) ≤ (D.W_F : ℚ) / (wY : ℚ))
    (hcHi : (D.W_F : ℚ) / (wY : ℚ) ≤ (cHiNum : ℚ) / (cHiDen : ℚ))
    (hloG : (loGDen : ℤ) * ((D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)) ≥ (loGNum * N : ℤ))
    (hhiG : hiGNum < hiGDen → (hiGDen : ℤ) * ((D.W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ((D.a1 + 3 * D.a2 + 5 * D.a3 : ℕ) : ℤ) + (D.a0 : ℤ)) ≤ (hiGNum * N : ℤ)) :
    let rows := buildT4ARows .p0Zero cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
    ∃ x : Fin (t4aNumVars .p0Zero) → ℚ,
      (∀ j, 0 ≤ x j) ∧
      x ⟨0, by decide⟩ = (D.n0 : ℚ) / (N : ℚ) ∧ x ⟨1, by decide⟩ = (D.n1 : ℚ) / (N : ℚ) ∧
      x ⟨2, by decide⟩ = (D.n2 : ℚ) / (N : ℚ) ∧ x ⟨3, by decide⟩ = (D.n3 : ℚ) / (N : ℚ) ∧
      x ⟨4, by decide⟩ = (D.nt : ℚ) / (N : ℚ) ∧ x ⟨9, by decide⟩ = (D.W_F : ℚ) / (wY : ℚ) ∧
      (∀ r ∈ rows.1.toList, RowValid (t4aNumVars .p0Zero) r ∧ RowSatLe x r) ∧
      (∀ r ∈ rows.2.toList, RowValid (t4aNumVars .p0Zero) r ∧ RowSatEq x r) := by
  -- Extract K_j such that C_j = b * K_j and B_j = c * K_j!
  have hcb_cop : IsCoprime c b := isCoprime_of_forall_dvd_isUnit_poly hcop
  have hK : ∀ j : Fin 3, ∃ K : Fld[X], D.Cj j = b * K ∧ D.Bj j = c * K := by
    intro j
    have heq : c * D.Cj j = b * D.Bj j := by
      have h := hsyz j
      have hadd := congrArg (· + b * D.Bj j) h
      have hc := CharTwo.add_self_eq_zero (b * D.Bj j)
      linear_combination hadd - hc
    by_cases hb0 : b = 0
    · subst hb0
      have hc0 : c ≠ 0 := hne.resolve_right (by simp)
      rw [zero_mul] at heq
      have hC0 : D.Cj j = 0 := (mul_eq_zero.mp heq).resolve_left hc0
      -- c is a unit since gcd(c, 0) = 1!
      have hc_u : IsUnit c := hcop c dvd_rfl (dvd_zero c)
      obtain ⟨u, rfl⟩ := hc_u
      exact ⟨(u⁻¹ : Fld[X]ˣ) * D.Bj j, by rw [hC0, zero_mul], by rw [← mul_assoc, Units.mul_inv, one_mul]⟩
    · have hb_dvd : b ∣ D.Cj j := hcb_cop.symm.dvd_of_dvd_mul_left ⟨D.Bj j, heq⟩
      rcases hb_dvd with ⟨K, hK⟩
      refine ⟨K, hK, ?_⟩
      apply mul_left_cancel₀ hb0
      rw [← heq, hK]; ring
  let Kj : Fin 3 → Fld[X] := fun j => Classical.choose (hK j)
  have hKj : ∀ j : Fin 3, D.Cj j = b * Kj j ∧ D.Bj j = c * Kj j := fun j => Classical.choose_spec (hK j)
  let R : Fld[X] := b.comp (X ^ 2) + X * c.comp (X ^ 2)
  have hR_ne : R ≠ 0 := by
    intro h0; rcases (even_odd_pair_eq_zero_iff b c).mp h0 with ⟨rfl, rfl⟩
    exact hne.elim (fun h => h rfl) (fun h => h rfl)
  have hgj_eq : ∀ j : Fin 3, D.gj j = R * (Kj j).comp (X ^ 2) := by
    intro j; unfold gj R
    rw [(hKj j).1, (hKj j).2, mul_comp, mul_comp]; ring
  have hR_deg : R.natDegree ≤ D.W_F + 1 - 5 * wY := by
    have hg2 : D.gj 2 = R * (Kj 2).comp (X ^ 2) := hgj_eq 2
    have hK2_ne : (Kj 2).comp (X ^ 2) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hg2; exact D.g2_ne_zero hg2
    have hle : R.natDegree ≤ (D.gj 2).natDegree := by
      rw [hg2, natDegree_mul hR_ne hK2_ne]; omega
    exact hle.trans (D.natDegree_gj_le 2)
  let S : Fld[X] := ∑ j : Fin 3, sqrtPoly (Kj j) * D.P ^ j.val
  have hRS_sq : R * D.f1.eval D.P = (R * S) ^ 2 := by
    have hf1_eq : D.f1.eval D.P = R * S ^ 2 := by
      have hev_sum : D.f1.eval D.P = ∑ j : Fin 3, (C (D.gj j) * X ^ (2 * j.val)).eval D.P := by
        rw [D.f1_eq_sum]; exact map_sum (Polynomial.evalRingHom D.P) _ _
      rw [hev_sum]
      have hS2 : S ^ 2 = ∑ j : Fin 3, (Kj j).comp (X ^ 2) * D.P ^ (2 * j.val) := by
        dsimp only [S]
        have h2p : (2 : Fld[X]) = 0 := CharTwo.two_eq_zero
        have hfr : ∀ (f : Fin 3 → Fld[X]), (∑ j : Fin 3, f j) ^ 2 = ∑ j : Fin 3, f j ^ 2 := fun f => by
          rw [Fin.sum_univ_three, Fin.sum_univ_three]
          calc (f 0 + f 1 + f 2) ^ 2
              = f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 + 2 * (f 0 * f 1 + f 0 * f 2 + f 1 * f 2) := by ring
            _ = f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 := by rw [h2p]; ring
        rw [hfr]; apply Finset.sum_congr rfl; intro j _
        rw [mul_pow, sqrtPoly_sq, ← pow_mul, mul_comm j.val 2]
      rw [hS2, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      rw [eval_mul, eval_C, eval_pow, eval_X, hgj_eq j]; ring
    rw [hf1_eq]; ring
  have hRS_ne : (R * S) ^ 2 ≠ 0 := by rw [← hRS_sq]; exact mul_ne_zero hR_ne D.f1_eval_P_ne_zero
  have hRS_deg : ((R * S) ^ 2).natDegree ≤ 2 * D.W_F - 6 * wY + 2 := by
    rw [← hRS_sq, natDegree_mul hR_ne D.f1_eval_P_ne_zero]
    have h1 := hR_deg; have h2 := D.natDegree_f1_eval_P_le; have h5 := D.hWF_lo
    omega
  have h2a_le : 2 * D.a1 + 4 * D.a2 + 6 * D.a3 ≤ 2 * D.W_F - 6 * wY + 2 := by
    have hdvd_even : ∀ i ∈ D.Az, (X - C (BinaryIRSProfile.domain i)) ^ (2 * D.k i) ∣ (R * S) ^ 2 := by
      intro i hi
      set x0 := BinaryIRSProfile.domain i
      have hd1 : (X - C x0) ^ (2 * D.k i - 1) ∣ (R * S) ^ 2 := by
        rw [← hRS_sq]; exact dvd_mul_of_dvd_right (D.pow_dvd_f1_eval_P i hi) R
      have hrm1 : 2 * D.k i - 1 ≤ ((R * S) ^ 2).rootMultiplicity x0 :=
        (le_rootMultiplicity_iff hRS_ne).mpr hd1
      have hne_RS : R * S ≠ 0 := fun h0 => hRS_ne (by simp [h0])
      have hrm_ev : ((R * S) ^ 2).rootMultiplicity x0 = 2 * (R * S).rootMultiplicity x0 := by
        rw [sq, rootMultiplicity_mul (mul_ne_zero hne_RS hne_RS)]; omega
      have hrm2 : 2 * D.k i ≤ ((R * S) ^ 2).rootMultiplicity x0 := by omega
      exact (le_rootMultiplicity_iff hRS_ne).mp hrm2
    have hsum : 2 * D.a1 + 4 * D.a2 + 6 * D.a3 ≤ ∑ i ∈ D.Az, (2 * D.k i) := by
      have hrew : 2 * D.a1 + 4 * D.a2 + 6 * D.a3 =
          ∑ i ∈ D.Az, ((if D.k i = 1 then 2 else 0) + (if D.k i = 2 then 4 else 0) + (if 3 ≤ D.k i then 6 else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
        unfold a1 a2 a3; ring
      rw [hrew]; apply Finset.sum_le_sum; intro i _; split_ifs <;> omega
    exact hsum.trans ((sum_ord_le_natDegree_of_dvd D.Az BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
      ((R * S) ^ 2) hRS_ne _ hdvd_even).trans hRS_deg)
  -- Assemble x : Fin 10 → ℚ and prove buildT4ARows .p0Zero satisfaction!
  let x : Fin 10 → ℚ := fun j =>
    match j.val with
    | 0 => (D.n0 : ℚ) / (N : ℚ) | 1 => (D.n1 : ℚ) / (N : ℚ)
    | 2 => (D.n2 : ℚ) / (N : ℚ) | 3 => (D.n3 : ℚ) / (N : ℚ)
    | 4 => (D.nt : ℚ) / (N : ℚ) | 5 => (D.a0 : ℚ) / (N : ℚ)
    | 6 => (D.a1 : ℚ) / (N : ℚ) | 7 => (D.a2 : ℚ) / (N : ℚ)
    | 8 => (D.a3 : ℚ) / (N : ℚ) | _ => (D.W_F : ℚ) / (wY : ℚ)
  refine ⟨x, fun j => by dsimp only [x]; split <;> positivity, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  dsimp only [t4aNumVars]
  have hBV := baseT4Rows_valid (nv := 10) (ic := 9) (by omega) (by omega)
    cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen hcLoD hcHiD hloGD hhiGD
  have hBS := D.baseT4Rows_sat (nv := 10) (ic := 9) (by omega) (by omega)
    cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen hcLoD hcHiD hloGD hhiGD x
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcLo hcHi hloG hhiG
  have hc_nn : (0 : ℚ) ≤ (D.W_F : ℚ) / (wY : ℚ) := by positivity
  have hN_eq : (N : ℚ) = 2 * (wY : ℚ) + 2 := by exact_mod_cast two_mul_wY_add_two.symm
  have hResB : D.n1 + 11 * D.n2 + 29 * D.n3 + 18 * D.nt ≤ 9 * D.W_F - 25 * wY + 5 :=
    D.resOrdU0_le_natDegree.trans D.natDegree_ResY_le
  constructor
  · intro r hr
    simp only [buildT4ARows, t4aNumVars, t4aStaticRows, List.toList_toArray, List.mem_append] at hr
    rcases hr with hr | hr
    · exact ⟨hBV.1 r hr, hBS.1 r hr⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · refine ⟨rowValid_mkStat _ _ _ (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> omega), ?_⟩
        refine t4_res_row_sat x D.n1 D.n2 D.n3 D.nt D.W_F rfl rfl rfl rfl rfl ?_
        have h25 : 25 * wY ≤ 9 * D.W_F := by have := D.hWF_lo; have := D.hwY_pos; omega
        have hZ : ((D.n1 + 11 * D.n2 + 29 * D.n3 + 18 * D.nt : ℕ) : ℤ) ≤ 9 * (D.W_F : ℤ) - 25 * (wY : ℤ) + 5 := by omega
        exact_mod_cast hZ
      · refine ⟨rowValid_mkStat _ _ _ (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> omega), ?_⟩
        refine t4_p0Zero_row_sat x D.a1 D.a2 D.a3 D.W_F rfl rfl rfl rfl ?_
        have h6 : 6 * wY ≤ 2 * D.W_F := by have := D.hWF_lo; have := D.hwY_pos; omega
        have hZ : ((2 * D.a1 + 4 * D.a2 + 6 * D.a3 : ℕ) : ℤ) ≤ 2 * (D.W_F : ℤ) - 6 * (wY : ℤ) + 2 := by omega
        exact_mod_cast hZ
  · intro r hr
    simp only [buildT4ARows, t4aNumVars, t4aStaticRows, List.toList_toArray, List.append_nil] at hr
    exact ⟨hBV.2 r hr, hBS.2 r hr⟩

end KerD45Data


end B6401Table4Common
end ProximityPrize.SubmissionBinaryLower
