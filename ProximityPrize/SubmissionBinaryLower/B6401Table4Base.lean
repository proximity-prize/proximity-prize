import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp
import ProximityPrize.SubmissionBinaryLower.B6401ResultantOrd
import ProximityPrize.SubmissionBinaryLower.B6401KerDOrders
import ProximityPrize.SubmissionBinaryLower.B6401IntFarkas
import ProximityPrize.SubmissionBinaryLower.B6401T4Grid
import ProximityPrize.SubmissionBinaryLower.P64Incidence
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 1024

/-!
# Table 4 Common `ker(D)` `(d₁ = 4, d₀ ≤ 5)` Algebra, Resultant Bounds, `det`, and `p0_zero`

Provides the shared algebraic foundation for all 120 Table 4 branches (`B6401Table4NonK` and
`B6401Table4K`), plus complete proofs for `T4ABranch.det` and `T4ABranch.p0Zero`:
1. `SparseRow` / `baseT4Rows` satisfaction bridge matching `B6401IntFarkas.checkT4Bucket_sound`
   and `B6401T4Rows.buildT4ARows` / `buildT4BRows` definitionally.
2. Exact char-2 polynomial helpers (`sqrtPoly`, `evenPart`, `oddPart`, `sum_ord_le_natDegree`).
3. Extraction of `P_j, C_j, B_j, g_j` (`j : Fin 3`) from `f_coord : KerDIdx wY W_F 1 → Fld`
   (`W_F < 6 * wY - 1`), exact degree bounds, and shifted `(A0_j, A1_j, B^{sh}_j)` local orders.
4. Universal formal `(5, 4)` Sylvester resultant theorems:
   - `f1_eval_P_ne_zero`,
   - `natDegree_resultant_5_4_le_sylvester` (`deg_X(Res_Y) ≤ 8 W_F - 20 wY + 4 + deg_X(g_4)`),
   - `pow_dvd_resultant_5_4_U0` (`1, 11, 29 + 18(k - 3)`) and `_U1` (`4, 16, 34 + 18(k - 3)`).
5. `T4ABranch.det` (`det M ≠ 0`) and `T4ABranch.p0Zero` (`det M = 0, p = 0`) satisfaction proofs.
6. `KerD45Syzygy` (`det M = 0, p ≠ 0, U(X, P) ≠ 0`): exact coprime `(p, c, b)`, reduced minors
   `M21, M20, M10`, `Res_Y = H1 * Q2(X^2)^2`, squarefree `D2 = gcd(p, q)` & `D1 = sqrtPoly D2`,
   `D1 ∣ g_j, R, U_P`, `D1^5 ∣ H1`, all shifted local order bounds, and all degree bounds.
-/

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


/-! ### Part 1: `SparseRow`, `baseT4Rows`, and `W_F ↔ c` Bridge Helpers -/

/-- Exact dot product of a `SparseRow` against `x : Fin nv → ℚ`, matching `checkT4Bucket_sound`. -/
def evalRow {nv : ℕ} (x : Fin nv → ℚ) (r : SparseRow) : ℚ :=
  (r.entries.map fun e => if hj : e.1 < nv then (e.2 : ℚ) * x ⟨e.1, hj⟩ else 0).sum

/-- Inequality satisfaction predicate matching `checkT4Bucket_sound`'s `hub_sat`. -/
def RowSatLe {nv : ℕ} (x : Fin nv → ℚ) (r : SparseRow) : Prop :=
  evalRow x r ≤ (BASE_DEN : ℚ) * (r.rhsNum : ℚ) / (r.rhsDen : ℚ)

/-- Equality satisfaction predicate matching `checkT4Bucket_sound`'s `heq_sat`. -/
def RowSatEq {nv : ℕ} (x : Fin nv → ℚ) (r : SparseRow) : Prop :=
  evalRow x r = (BASE_DEN : ℚ) * (r.rhsNum : ℚ) / (r.rhsDen : ℚ)

/-- Well-formedness predicate matching `checkT4Bucket_sound`'s `hubD`/`heqD` and `hubE`/`heqE`. -/
def RowValid (nv : ℕ) (r : SparseRow) : Prop :=
  0 < r.rhsDen ∧ ∀ e ∈ r.entries, e.1 < nv

lemma base_den_pos : (0 : ℤ) < BASE_DEN := by norm_num [BASE_DEN, N]

lemma base_den_ne_zeroQ : (BASE_DEN : ℚ) ≠ 0 := by norm_num [BASE_DEN, N]

lemma N_posQ : (0 : ℚ) < (N : ℚ) := by norm_num [N]

lemma wY_posQ : (0 : ℚ) < (wY : ℚ) := by norm_num [wY]

lemma two_mul_wY_add_two : 2 * wY + 2 = N := by norm_num [wY, N]


lemma rowSatLe_mkStat_iff {nv : ℕ} (x : Fin nv → ℚ) (entries : List (Nat × Int))
    (num4 : ℤ) (eps : Bool) :
    RowSatLe x (mkStat entries num4 eps) ↔
      (entries.map fun e => if hj : e.1 < nv then (e.2 : ℚ) * x ⟨e.1, hj⟩ else 0).sum ≤
        (num4 : ℚ) * (N : ℚ) + if eps then 120 else 0 := by
  unfold RowSatLe evalRow mkStat
  have hne : (BASE_DEN : ℚ) ≠ 0 := base_den_ne_zeroQ
  rw [mul_div_cancel_left₀ _ hne]
  cases eps <;> simp

lemma rowSatEq_mkEq_iff {nv : ℕ} (x : Fin nv → ℚ) (entries : List (Nat × Int)) (num4 : ℤ) :
    RowSatEq x (mkEq entries num4) ↔
      (entries.map fun e => if hj : e.1 < nv then (e.2 : ℚ) * x ⟨e.1, hj⟩ else 0).sum =
        (num4 : ℚ) * (N : ℚ) := by
  unfold RowSatEq evalRow mkEq
  have hne : (BASE_DEN : ℚ) ≠ 0 := base_den_ne_zeroQ
  rw [mul_div_cancel_left₀ _ hne]
  simp

lemma rowValid_mkStat {nv : ℕ} (entries : List (Nat × Int)) (num4 : ℤ) (eps : Bool)
    (h : ∀ e ∈ entries, e.1 < nv) : RowValid nv (mkStat entries num4 eps) :=
  ⟨base_den_pos, h⟩

lemma rowValid_mkEq {nv : ℕ} (entries : List (Nat × Int)) (num4 : ℤ)
    (h : ∀ e ∈ entries, e.1 < nv) : RowValid nv (mkEq entries num4) :=
  ⟨base_den_pos, h⟩

lemma cI_mul_div_N (k : ℤ) (v : ℚ) : (cI k : ℚ) * (v / (N : ℚ)) = 4 * (k : ℚ) * v := by
  unfold cI BASE_DEN; push_cast
  have hN : (N : ℚ) ≠ 0 := N_posQ.ne'
  field_simp [hN]

lemma cH_mul_div_N (k : ℤ) (v : ℚ) : (cH k : ℚ) * (v / (N : ℚ)) = 2 * (k : ℚ) * v := by
  unfold cH; push_cast
  have hN : (N : ℚ) ≠ 0 := N_posQ.ne'
  field_simp [hN]

lemma cQ_mul_div_N (k : ℤ) (v : ℚ) : (cQ k : ℚ) * (v / (N : ℚ)) = (k : ℚ) * v := by
  unfold cQ; push_cast
  have hN : (N : ℚ) ≠ 0 := N_posQ.ne'
  field_simp [hN]

lemma cW_mul_div_wY (k : ℤ) (W : ℚ) : (cW k : ℚ) * (W / (wY : ℚ)) = 4 * (k : ℚ) * W := by
  unfold cW; push_cast
  have hw : (wY : ℚ) ≠ 0 := wY_posQ.ne'
  field_simp [hw]

lemma cI_mul_c_eq (k : ℤ) (W : ℚ) :
    (cI k : ℚ) * (W / (wY : ℚ)) = 8 * (k : ℚ) * W + 8 * (k : ℚ) * (W / (wY : ℚ)) := by
  unfold cI BASE_DEN
  have hN : (N : ℚ) = 2 * (wY : ℚ) + 2 := by exact_mod_cast two_mul_wY_add_two.symm
  have hw : (wY : ℚ) ≠ 0 := wY_posQ.ne'
  push_cast; rw [hN]; field_simp [hw]; ring

lemma cH_mul_c_eq (k : ℤ) (W : ℚ) :
    (cH k : ℚ) * (W / (wY : ℚ)) = 4 * (k : ℚ) * W + 4 * (k : ℚ) * (W / (wY : ℚ)) := by
  unfold cH
  have hN : (N : ℚ) = 2 * (wY : ℚ) + 2 := by exact_mod_cast two_mul_wY_add_two.symm
  have hw : (wY : ℚ) ≠ 0 := wY_posQ.ne'
  push_cast; rw [hN]; field_simp [hw]; ring

lemma cQ_mul_c_eq (k : ℤ) (W : ℚ) :
    (cQ k : ℚ) * (W / (wY : ℚ)) = 2 * (k : ℚ) * W + 2 * (k : ℚ) * (W / (wY : ℚ)) := by
  unfold cQ
  have hN : (N : ℚ) = 2 * (wY : ℚ) + 2 := by exact_mod_cast two_mul_wY_add_two.symm
  have hw : (wY : ℚ) ≠ 0 := wY_posQ.ne'
  push_cast; rw [hN]; field_simp [hw]; try ring


/-- Validity of `baseT4Rows`. -/
lemma baseT4Rows_valid {nv ic : ℕ} (hic : 9 ≤ ic) (hic_lt : ic < nv)
    (cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen : ℕ)
    (hcLoD : 0 < cLoDen) (hcHiD : 0 < cHiDen) (hloGD : 0 < loGDen) (hhiGD : 0 < hiGDen) :
    let (ubB, eqB) := baseT4Rows ic cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
    (∀ r ∈ ubB, RowValid nv r) ∧ (∀ r ∈ eqB, RowValid nv r) := by
  unfold baseT4Rows
  dsimp only
  have hNpos : (0 : ℤ) < (N : ℤ) := by norm_num [N]
  have hloD : (0 : ℤ) < (N : ℤ) * (loGDen : ℤ) := mul_pos hNpos (by exact_mod_cast hloGD)
  have hhiD : (0 : ℤ) < (N : ℤ) * (hiGDen : ℤ) := mul_pos hNpos (by exact_mod_cast hhiGD)
  constructor
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hr) | hr
    · exact rowValid_mkStat _ _ _ (by intro e he; simp at he; rcases he with rfl | rfl <;> omega)
    · exact rowValid_mkStat _ _ _ (by intro e he; simp at he; rcases he with rfl | rfl <;> omega)
    · exact rowValid_mkStat _ _ _ (by intro e he; simp at he; rcases he with rfl | rfl <;> omega)
    · exact rowValid_mkStat _ _ _ (by intro e he; simp at he; rcases he with rfl | rfl <;> omega)
    · exact ⟨base_den_pos, by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> omega⟩
    · exact ⟨by dsimp; exact_mod_cast hcLoD, by intro e he; simp at he; rcases he with rfl; omega⟩
    · exact ⟨by dsimp; exact_mod_cast hcHiD, by intro e he; simp at he; rcases he with rfl; omega⟩
    · exact ⟨base_den_pos, by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> omega⟩
    · exact ⟨base_den_pos, by intro e he; simp at he; rcases he with rfl | rfl | rfl <;> omega⟩
    · split_ifs at hr with h
      · simp at hr; subst hr
        exact ⟨hloD, by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> omega⟩
      · simp at hr
    · split_ifs at hr with h
      · simp at hr; subst hr
        exact ⟨hhiD, by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> omega⟩
      · simp at hr
  · intro r hr
    simp only [List.mem_singleton] at hr; subst hr
    exact rowValid_mkEq _ _ (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> omega)

theorem baseT4Rows_sat_aux {nv ic : ℕ} (hic : 9 ≤ ic) (hic_lt : ic < nv)
    (n0 n1 n2 n3 nt a0 a1 a2 a3 W_F : ℕ)
    (hWF_lo : 5 * wY ≤ W_F + 1)
    (hA_nat : A ≤ a0 + a1 + a2 + a3)
    (ha_le : a0 ≤ n0 ∧ a1 ≤ n1 ∧ a2 ≤ n2 ∧ a3 ≤ n3)
    (ha135 : a1 + 3 * a2 + 5 * a3 ≤ W_F - wY + 1)
    (hn32 : n3 + 2 * nt ≤ W_F + 1 - 5 * wY)
    (hnsum : n0 + n1 + n2 + n3 = N)
    (cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen : ℕ)
    (_hcLoD : 0 < cLoDen) (_hcHiD : 0 < cHiDen) (hloGD : 0 < loGDen) (hhiGD : 0 < hiGDen)
    (x : Fin nv → ℚ)
    (hx0 : x ⟨0, by omega⟩ = (n0 : ℚ) / (N : ℚ))
    (hx1 : x ⟨1, by omega⟩ = (n1 : ℚ) / (N : ℚ))
    (hx2 : x ⟨2, by omega⟩ = (n2 : ℚ) / (N : ℚ))
    (hx3 : x ⟨3, by omega⟩ = (n3 : ℚ) / (N : ℚ))
    (hx4 : x ⟨4, by omega⟩ = (nt : ℚ) / (N : ℚ))
    (hx5 : x ⟨5, by omega⟩ = (a0 : ℚ) / (N : ℚ))
    (hx6 : x ⟨6, by omega⟩ = (a1 : ℚ) / (N : ℚ))
    (hx7 : x ⟨7, by omega⟩ = (a2 : ℚ) / (N : ℚ))
    (hx8 : x ⟨8, by omega⟩ = (a3 : ℚ) / (N : ℚ))
    (hxic : x ⟨ic, hic_lt⟩ = (W_F : ℚ) / (wY : ℚ))
    (hcLo : (cLoNum : ℚ) / (cLoDen : ℚ) ≤ (W_F : ℚ) / (wY : ℚ))
    (hcHi : (W_F : ℚ) / (wY : ℚ) ≤ (cHiNum : ℚ) / (cHiDen : ℚ))
    (hloG : (loGDen : ℤ) * ((W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ((a1 + 3 * a2 + 5 * a3 : ℕ) : ℤ) + (a0 : ℤ)) ≥ (loGNum * N : ℤ))
    (hhiG : hiGNum < hiGDen → (hiGDen : ℤ) * ((W_F : ℤ) - ((wY - 1 : ℕ) : ℤ) -
        ((a1 + 3 * a2 + 5 * a3 : ℕ) : ℤ) + (a0 : ℤ)) ≤ (hiGNum * N : ℤ)) :
    let (ubB, eqB) := baseT4Rows ic cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen
    (∀ r ∈ ubB, RowSatLe x r) ∧ (∀ r ∈ eqB, RowSatEq x r) := by
  unfold baseT4Rows
  dsimp only
  have hBne : (BASE_DEN : ℚ) ≠ 0 := base_den_ne_zeroQ
  have hBpos : (0 : ℚ) < (BASE_DEN : ℚ) := by exact_mod_cast base_den_pos
  have hNpos : (0 : ℚ) < (N : ℚ) := N_posQ
  have hloGDQ : (0 : ℚ) < (loGDen : ℚ) := by exact_mod_cast hloGD
  have hhiGDQ : (0 : ℚ) < (hiGDen : ℚ) := by exact_mod_cast hhiGD
  have ⟨ha0, ha1, ha2, ha3⟩ := ha_le
  constructor
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hr) | hr
    · rw [rowSatLe_mkStat_iff]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        show (0 : ℕ) < nv by omega, show (5 : ℕ) < nv by omega, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
        hx0, hx5, cI_mul_div_N]
      have h : (a0 : ℚ) ≤ (n0 : ℚ) := by exact_mod_cast ha0
      push_cast; linarith only [h]
    · rw [rowSatLe_mkStat_iff]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        show (1 : ℕ) < nv by omega, show (6 : ℕ) < nv by omega, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
        hx1, hx6, cI_mul_div_N]
      have h : (a1 : ℚ) ≤ (n1 : ℚ) := by exact_mod_cast ha1
      push_cast; linarith only [h]
    · rw [rowSatLe_mkStat_iff]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        show (2 : ℕ) < nv by omega, show (7 : ℕ) < nv by omega, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
        hx2, hx7, cI_mul_div_N]
      have h : (a2 : ℚ) ≤ (n2 : ℚ) := by exact_mod_cast ha2
      push_cast; linarith only [h]
    · rw [rowSatLe_mkStat_iff]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        show (3 : ℕ) < nv by omega, show (8 : ℕ) < nv by omega, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
        hx3, hx8, cI_mul_div_N]
      have h : (a3 : ℚ) ≤ (n3 : ℚ) := by exact_mod_cast ha3
      push_cast; linarith only [h]
    · unfold RowSatLe
      rw [mul_div_cancel_left₀ _ hBne]
      simp only [evalRow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        show (5 : ℕ) < nv by omega, show (6 : ℕ) < nv by omega, show (7 : ℕ) < nv by omega,
        show (8 : ℕ) < nv by omega, ↓reduceDIte, hx5, hx6, hx7, hx8, cI_mul_div_N]
      have hA : (A : ℚ) ≤ (a0 : ℚ) + (a1 : ℚ) + (a2 : ℚ) + (a3 : ℚ) := by exact_mod_cast hA_nat
      push_cast; linarith only [hA]
    · unfold RowSatLe
      simp only [evalRow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hic_lt, ↓reduceDIte, hxic]
      rw [show (cI (-1) : ℚ) = -(BASE_DEN : ℚ) by unfold cI; push_cast; ring]
      push_cast
      have hmul := mul_le_mul_of_nonneg_left hcLo hBpos.le
      linarith only [hmul, show (BASE_DEN : ℚ) * -(cLoNum : ℚ) / (cLoDen : ℚ) = -((BASE_DEN : ℚ) * ((cLoNum : ℚ) / (cLoDen : ℚ))) by ring]
    · unfold RowSatLe
      simp only [evalRow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hic_lt, ↓reduceDIte, hxic]
      rw [show (cI 1 : ℚ) = (BASE_DEN : ℚ) by unfold cI; push_cast; ring]
      push_cast
      have hmul := mul_le_mul_of_nonneg_left hcHi hBpos.le
      linarith only [hmul, show (BASE_DEN : ℚ) * (cHiNum : ℚ) / (cHiDen : ℚ) = (BASE_DEN : ℚ) * ((cHiNum : ℚ) / (cHiDen : ℚ)) by ring]
    · unfold RowSatLe
      rw [mul_div_cancel_left₀ _ hBne]
      simp only [evalRow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        show (6 : ℕ) < nv by omega, show (7 : ℕ) < nv by omega, show (8 : ℕ) < nv by omega, hic_lt,
        ↓reduceDIte, hx6, hx7, hx8, hxic, cI_mul_div_N, cW_mul_div_wY]
      have h1 : (a1 : ℚ) + 3 * (a2 : ℚ) + 5 * (a3 : ℚ) ≤ (W_F : ℚ) - (wY : ℚ) + 1 := by
        have hw0 : 0 < wY := by norm_num [wY]
        have hw : wY ≤ W_F := by omega
        have hZ : ((a1 + 3 * a2 + 5 * a3 : ℕ) : ℤ) ≤ (W_F : ℤ) - (wY : ℤ) + 1 := by omega
        exact_mod_cast hZ
      push_cast; linarith only [h1]
    · unfold RowSatLe
      rw [mul_div_cancel_left₀ _ hBne]
      simp only [evalRow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        show (3 : ℕ) < nv by omega, show (4 : ℕ) < nv by omega, hic_lt,
        ↓reduceDIte, hx3, hx4, hxic, cI_mul_div_N, cW_mul_div_wY]
      have h1 : (n3 : ℚ) + 2 * (nt : ℚ) ≤ (W_F : ℚ) - 5 * (wY : ℚ) + 1 := by
        have hZ : ((n3 + 2 * nt : ℕ) : ℤ) ≤ (W_F : ℤ) - 5 * (wY : ℤ) + 1 := by omega
        exact_mod_cast hZ
      push_cast; linarith only [h1]
    · split_ifs at hr with h
      · simp at hr; subst hr
        unfold RowSatLe
        simp only [evalRow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          show (5 : ℕ) < nv by omega, show (6 : ℕ) < nv by omega, show (7 : ℕ) < nv by omega,
          show (8 : ℕ) < nv by omega, hic_lt, ↓reduceDIte, hx5, hx6, hx7, hx8, hxic, cI_mul_div_N, cW_mul_div_wY]
        have hG_Q : (loGNum : ℚ) * (N : ℚ) ≤ (loGDen : ℚ) *
            ((W_F : ℚ) - (wY : ℚ) + 1 - ((a1 : ℚ) + 3 * (a2 : ℚ) + 5 * (a3 : ℚ)) + (a0 : ℚ)) := by
          have hw1 : ((wY - 1 : ℕ) : ℤ) = (wY : ℤ) - 1 := by norm_num [wY]
          have hZ : (loGNum : ℤ) * (N : ℤ) ≤ (loGDen : ℤ) *
              ((W_F : ℤ) - (wY : ℤ) + 1 - ((a1 : ℤ) + 3 * (a2 : ℤ) + 5 * (a3 : ℤ)) + (a0 : ℤ)) := by
            rw [hw1] at hloG; push_cast at hloG ⊢; linarith
          exact_mod_cast hZ
        have hB_eq : (BASE_DEN : ℚ) = 4 * (N : ℚ) := by unfold BASE_DEN; push_cast; rfl
        rw [hB_eq, show (4 * (N : ℚ)) * (((-(wY : ℤ) + 1) * (loGDen : ℤ) - (loGNum : ℤ) * (N : ℤ) : ℤ) : ℚ) /
            (((N : ℤ) * (loGDen : ℤ) : ℤ) : ℚ) =
            4 * ((-(wY : ℚ) + 1) * (loGDen : ℚ) - (loGNum : ℚ) * (N : ℚ)) / (loGDen : ℚ) by
          push_cast; field_simp [hNpos.ne', hloGDQ.ne']]
        rw [le_div_iff₀ hloGDQ]
        have h4 := mul_le_mul_of_nonneg_left hG_Q (by norm_num : (0 : ℚ) ≤ 4)
        have hrew : (4 * (-1 : ℚ) * (a0 : ℚ) + (4 * (1 : ℚ) * (a1 : ℚ) + (4 * (3 : ℚ) * (a2 : ℚ) +
            (4 * (5 : ℚ) * (a3 : ℚ) + (4 * (-1 : ℚ) * (W_F : ℚ) + 0))))) * (loGDen : ℚ) =
            -(4 * ((loGDen : ℚ) * ((W_F : ℚ) - (wY : ℚ) + 1 -
              ((a1 : ℚ) + 3 * (a2 : ℚ) + 5 * (a3 : ℚ)) + (a0 : ℚ)))) +
              4 * (-(wY : ℚ) + 1) * (loGDen : ℚ) := by ring
        have hrhs : 4 * ((-(wY : ℚ) + 1) * (loGDen : ℚ) - (loGNum : ℚ) * (N : ℚ)) =
            -(4 * ((loGNum : ℚ) * (N : ℚ))) + 4 * (-(wY : ℚ) + 1) * (loGDen : ℚ) := by ring
        push_cast; linarith only [h4, hrew, hrhs]
      · simp at hr
    · split_ifs at hr with h
      · simp at hr; subst hr
        unfold RowSatLe
        simp only [evalRow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          show (5 : ℕ) < nv by omega, show (6 : ℕ) < nv by omega, show (7 : ℕ) < nv by omega,
          show (8 : ℕ) < nv by omega, hic_lt, ↓reduceDIte, hx5, hx6, hx7, hx8, hxic, cI_mul_div_N, cW_mul_div_wY]
        have hG_Q : (hiGDen : ℚ) *
            ((W_F : ℚ) - (wY : ℚ) + 1 - ((a1 : ℚ) + 3 * (a2 : ℚ) + 5 * (a3 : ℚ)) + (a0 : ℚ)) ≤
            (hiGNum : ℚ) * (N : ℚ) := by
          have hw1 : ((wY - 1 : ℕ) : ℤ) = (wY : ℤ) - 1 := by norm_num [wY]
          have hZ : (hiGDen : ℤ) *
              ((W_F : ℤ) - (wY : ℤ) + 1 - ((a1 : ℤ) + 3 * (a2 : ℤ) + 5 * (a3 : ℤ)) + (a0 : ℤ)) ≤
              (hiGNum : ℤ) * (N : ℤ) := by
            have hhiG' := hhiG h
            rw [hw1] at hhiG'; push_cast at hhiG' ⊢; linarith
          exact_mod_cast hZ
        have hB_eq : (BASE_DEN : ℚ) = 4 * (N : ℚ) := by unfold BASE_DEN; push_cast; rfl
        rw [hB_eq, show (4 * (N : ℚ)) * ((((wY : ℤ) - 1) * (hiGDen : ℤ) + (hiGNum : ℤ) * (N : ℤ) : ℤ) : ℚ) /
            (((N : ℤ) * (hiGDen : ℤ) : ℤ) : ℚ) =
            4 * (((wY : ℚ) - 1) * (hiGDen : ℚ) + (hiGNum : ℚ) * (N : ℚ)) / (hiGDen : ℚ) by
          push_cast; field_simp [hNpos.ne', hhiGDQ.ne']]
        rw [le_div_iff₀ hhiGDQ]
        have h4 := mul_le_mul_of_nonneg_left hG_Q (by norm_num : (0 : ℚ) ≤ 4)
        have hrew : (4 * (1 : ℚ) * (a0 : ℚ) + (4 * (-1 : ℚ) * (a1 : ℚ) + (4 * (-3 : ℚ) * (a2 : ℚ) +
            (4 * (-5 : ℚ) * (a3 : ℚ) + (4 * (1 : ℚ) * (W_F : ℚ) + 0))))) * (hiGDen : ℚ) =
            4 * ((hiGDen : ℚ) * ((W_F : ℚ) - (wY : ℚ) + 1 -
              ((a1 : ℚ) + 3 * (a2 : ℚ) + 5 * (a3 : ℚ)) + (a0 : ℚ))) +
              4 * ((wY : ℚ) - 1) * (hiGDen : ℚ) := by ring
        have hrhs : 4 * (((wY : ℚ) - 1) * (hiGDen : ℚ) + (hiGNum : ℚ) * (N : ℚ)) =
            4 * ((hiGNum : ℚ) * (N : ℚ)) + 4 * ((wY : ℚ) - 1) * (hiGDen : ℚ) := by ring
        push_cast; linarith only [h4, hrew, hrhs]
      · simp at hr
  · intro r hr
    simp only [List.mem_singleton] at hr; subst hr
    rw [rowSatEq_mkEq_iff]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      show (0 : ℕ) < nv by omega, show (1 : ℕ) < nv by omega, show (2 : ℕ) < nv by omega,
      show (3 : ℕ) < nv by omega, ↓reduceDIte, hx0, hx1, hx2, hx3, cI_mul_div_N]
    have hN : (n0 : ℚ) + (n1 : ℚ) + (n2 : ℚ) + (n3 : ℚ) = (N : ℚ) := by exact_mod_cast hnsum
    push_cast; linarith only [hN]

/-! ### Part 2: Exact Char-2 Polynomial Helpers (`sqrtPoly`, `evenPart`, `oddPart`, `rootMultiplicity`) -/

/-- Exact square-root polynomial over the finite char-2 field `Fld`: `(sqrtPoly p)^2 = p(X^2)`. -/
noncomputable def sqrtPoly (p : Fld[X]) : Fld[X] :=
  p.map (frobEquiv Fld).symm.toRingHom

lemma sqrtPoly_sq (p : Fld[X]) : (sqrtPoly p) ^ 2 = p.comp (X ^ 2) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
      have h2 : (2 : Fld[X]) = 0 := CharTwo.two_eq_zero
      unfold sqrtPoly at ha hb ⊢
      rw [Polynomial.map_add, add_comp, ← ha, ← hb]
      calc (a.map _ + b.map _) ^ 2 = a.map _ ^ 2 + 2 * a.map _ * b.map _ + b.map _ ^ 2 := by ring
        _ = a.map _ ^ 2 + b.map _ ^ 2 := by rw [h2]; ring
  | monomial n c =>
      unfold sqrtPoly
      rw [map_monomial, monomial_comp, monomial_pow]
      change (monomial (n * 2)) (((frobEquiv Fld).symm c) ^ 2) = C c * (X ^ 2) ^ n
      rw [frobEquiv_symm_sq, ← pow_mul, mul_comm 2 n, C_mul_X_pow_eq_monomial]




lemma sqrtPoly_eq_zero_iff (p : Fld[X]) : sqrtPoly p = 0 ↔ p = 0 := by
  unfold sqrtPoly
  exact Polynomial.map_eq_zero_iff (frobEquiv Fld).symm.injective

lemma natDegree_sqrtPoly (p : Fld[X]) : (sqrtPoly p).natDegree = p.natDegree := by
  unfold sqrtPoly
  exact Polynomial.natDegree_map_eq_of_injective (frobEquiv Fld).symm.injective p

lemma eval_sqrtPoly_sq (p : Fld[X]) (x : Fld) : (sqrtPoly p).eval x ^ 2 = p.eval (x ^ 2) := by
  rw [← eval_pow, sqrtPoly_sq, eval_comp, eval_pow, eval_X]

lemma sqrtPoly_eval_eq_zero_iff (p : Fld[X]) (x : Fld) :
    (sqrtPoly p).eval x = 0 ↔ p.eval (x ^ 2) = 0 := by
  constructor
  · intro h; rw [← eval_sqrtPoly_sq, h]; ring
  · intro h; rw [← eval_sqrtPoly_sq] at h; exact sq_eq_zero_iff.mp h

lemma comp_X_sq_coeff_even {R : Type*} [CommRing R] (p : R[X]) (n : ℕ) :
    (p.comp (X ^ 2)).coeff (2 * n) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [add_comp, coeff_add, coeff_add, ha, hb]
  | monomial m c =>
      rw [monomial_comp, ← pow_mul, C_mul_X_pow_eq_monomial, coeff_monomial, coeff_monomial]
      by_cases h : m = n
      · subst h; simp
      · have h2 : 2 * m ≠ 2 * n := by omega
        simp [h, h2]

lemma comp_X_sq_coeff_odd {R : Type*} [CommRing R] (p : R[X]) (n : ℕ) :
    (p.comp (X ^ 2)).coeff (2 * n + 1) = 0 := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [add_comp, coeff_add, ha, hb, add_zero]
  | monomial m c =>
      rw [monomial_comp, ← pow_mul, C_mul_X_pow_eq_monomial, coeff_monomial]
      have h : 2 * m ≠ 2 * n + 1 := by omega
      simp [h]

lemma comp_X_sq_eq_zero_iff {R : Type*} [CommRing R] (p : R[X]) : p.comp (X ^ 2) = 0 ↔ p = 0 := by
  constructor
  · intro h; ext n
    have := congrArg (fun q : R[X] => q.coeff (2 * n)) h
    rw [comp_X_sq_coeff_even, coeff_zero] at this
    exact this
  · rintro rfl; simp

lemma natDegree_comp_X_sq {R : Type*} [CommRing R] [IsDomain R] (p : R[X]) :
    (p.comp (X ^ 2)).natDegree = 2 * p.natDegree := by
  rw [natDegree_comp, natDegree_X_pow, mul_comm]

lemma coeff_even_odd_pair {R : Type*} [CommRing R] (A B : R[X]) (n : ℕ) :
    (A.comp (X ^ 2) + X * B.comp (X ^ 2)).coeff n =
      if n % 2 = 0 then A.coeff (n / 2) else B.coeff (n / 2) := by
  rw [coeff_add]
  by_cases h : n % 2 = 0
  · simp only [h, ↓reduceIte]
    have hn : n = 2 * (n / 2) := by omega
    conv_lhs => rw [hn]
    rw [comp_X_sq_coeff_even]
    cases h0 : n / 2 with
    | zero => simp
    | succ m =>
        have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [h1, coeff_X_mul, comp_X_sq_coeff_odd, add_zero]
  · simp only [h, ↓reduceIte]
    have hn : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rw [hn]
    rw [comp_X_sq_coeff_odd, zero_add, coeff_X_mul, comp_X_sq_coeff_even]

lemma even_odd_pair_eq_zero_iff {R : Type*} [CommRing R] (A B : R[X]) :
    A.comp (X ^ 2) + X * B.comp (X ^ 2) = 0 ↔ A = 0 ∧ B = 0 := by
  constructor
  · intro h
    constructor <;> ext n
    · have := congrArg (fun q : R[X] => q.coeff (2 * n)) h
      rw [coeff_even_odd_pair, coeff_zero] at this
      have hm : (2 * n) % 2 = 0 := by omega
      have hd : (2 * n) / 2 = n := by omega
      simpa [hm, hd] using this
    · have := congrArg (fun q : R[X] => q.coeff (2 * n + 1)) h
      rw [coeff_even_odd_pair, coeff_zero] at this
      have hm : ¬ (2 * n + 1) % 2 = 0 := by omega
      have hd : (2 * n + 1) / 2 = n := by omega
      simpa [hm, hd] using this
  · rintro ⟨rfl, rfl⟩; simp

lemma two_mul_natDegree_le_even_odd {R : Type*} [CommRing R] (A B : R[X]) (hA : A ≠ 0) :
    2 * A.natDegree ≤ (A.comp (X ^ 2) + X * B.comp (X ^ 2)).natDegree := by
  apply le_natDegree_of_ne_zero
  rw [coeff_even_odd_pair]
  have hm : (2 * A.natDegree) % 2 = 0 := by omega
  have hd : (2 * A.natDegree) / 2 = A.natDegree := by omega
  simp only [hm, hd, ↓reduceIte]
  exact leadingCoeff_ne_zero.mpr hA

lemma two_mul_natDegree_add_one_le_even_odd {R : Type*} [CommRing R] (A B : R[X]) (hB : B ≠ 0) :
    2 * B.natDegree + 1 ≤ (A.comp (X ^ 2) + X * B.comp (X ^ 2)).natDegree := by
  apply le_natDegree_of_ne_zero
  rw [coeff_even_odd_pair]
  have hm : ¬ (2 * B.natDegree + 1) % 2 = 0 := by omega
  have hd : (2 * B.natDegree + 1) / 2 = B.natDegree := by omega
  simp only [hm, hd, ↓reduceIte]
  exact leadingCoeff_ne_zero.mpr hB

open Classical in
lemma natDegree_even_odd_le {R : Type*} [CommRing R] [IsDomain R] (A B : R[X]) :
    (A.comp (X ^ 2) + X * B.comp (X ^ 2)).natDegree ≤
      max (2 * A.natDegree) (if B = 0 then 0 else 2 * B.natDegree + 1) := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [natDegree_comp_X_sq]; exact le_max_left _ _
  · by_cases hB : B = 0
    · simp [hB]
    · simp only [hB, ↓reduceIte]
      have hne : B.comp (X ^ 2) ≠ 0 := mt (comp_X_sq_eq_zero_iff B).mp hB
      rw [natDegree_X_mul hne, natDegree_comp_X_sq]; exact le_max_right _ _

lemma derivative_comp_X_sq_char2 {R : Type*} [CommRing R] [CharP R 2] (p : R[X]) :
    (p.comp (X ^ 2)).derivative = 0 := by
  ext n
  rw [coeff_derivative, coeff_zero]
  by_cases h : (n + 1) % 2 = 0
  · have hcast : ((n : R) + 1) = 0 := by
      have hdiv : n + 1 = 2 * ((n + 1) / 2) := by omega
      have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
      calc (n : R) + 1 = ((n + 1 : ℕ) : R) := by push_cast; rfl
        _ = ((2 * ((n + 1) / 2) : ℕ) : R) := congrArg Nat.cast hdiv
        _ = (2 : R) * (((n + 1) / 2 : ℕ) : R) := by push_cast; rfl
        _ = 0 := by rw [h2, zero_mul]
    rw [hcast, mul_zero]
  · have hn : n + 1 = 2 * ((n + 1) / 2) + 1 := by omega
    rw [hn, comp_X_sq_coeff_odd, zero_mul]

lemma derivative_even_odd_char2 {R : Type*} [CommRing R] [CharP R 2] (A B : R[X]) :
    (A.comp (X ^ 2) + X * B.comp (X ^ 2)).derivative = B.comp (X ^ 2) := by
  rw [derivative_add, derivative_comp_X_sq_char2, zero_add, derivative_mul, derivative_X, one_mul,
    derivative_comp_X_sq_char2, mul_zero, add_zero]

/-- Even-degree half of `p : F[X]`. -/
noncomputable def evenPart {F : Type*} [Semiring F] (p : F[X]) : F[X] :=
  ∑ k ∈ Finset.range (p.natDegree / 2 + 1), monomial k (p.coeff (2 * k))

/-- Odd-degree half of `p : F[X]`. -/
noncomputable def oddPart {F : Type*} [Semiring F] (p : F[X]) : F[X] :=
  ∑ k ∈ Finset.range (p.natDegree / 2 + 1), monomial k (p.coeff (2 * k + 1))

lemma coeff_evenPart {F : Type*} [Semiring F] (p : F[X]) (k : ℕ) :
    (evenPart p).coeff k = p.coeff (2 * k) := by
  unfold evenPart; rw [finset_sum_coeff]
  by_cases hk : k < p.natDegree / 2 + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne; simp [coeff_monomial, hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    apply Finset.sum_eq_zero; intro m hm
    have := Finset.mem_range.mp hm
    simp [coeff_monomial, show m ≠ k by omega]

lemma coeff_oddPart {F : Type*} [Semiring F] (p : F[X]) (k : ℕ) :
    (oddPart p).coeff k = p.coeff (2 * k + 1) := by
  unfold oddPart; rw [finset_sum_coeff]
  by_cases hk : k < p.natDegree / 2 + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne; simp [coeff_monomial, hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    apply Finset.sum_eq_zero; intro m hm
    have := Finset.mem_range.mp hm
    simp [coeff_monomial, show m ≠ k by omega]

lemma evenPart_add_X_oddPart {R : Type*} [CommRing R] (p : R[X]) :
    (evenPart p).comp (X ^ 2) + X * (oddPart p).comp (X ^ 2) = p := by
  ext n
  rw [coeff_even_odd_pair, coeff_evenPart, coeff_oddPart]
  split_ifs with h
  · rw [show 2 * (n / 2) = n by omega]
  · rw [show 2 * (n / 2) + 1 = n by omega]

lemma derivative_eq_zero_iff_sq (p : Fld[X]) : p.derivative = 0 ↔ ∃ q : Fld[X], p = q ^ 2 := by
  constructor
  · intro hd
    have hodd : oddPart p = 0 := by
      have h1 := congrArg Polynomial.derivative (evenPart_add_X_oddPart p)
      rw [derivative_even_odd_char2, hd] at h1
      exact (comp_X_sq_eq_zero_iff (oddPart p)).mp h1
    refine ⟨sqrtPoly (evenPart p), ?_⟩
    rw [sqrtPoly_sq]
    have h2 := evenPart_add_X_oddPart p
    rw [hodd, zero_comp, mul_zero, add_zero] at h2
    exact h2.symm
  · rintro ⟨q, rfl⟩
    rw [sq, derivative_mul, show q.derivative * q + q * q.derivative = q.derivative * q + q.derivative * q by ring]
    exact CharTwo.add_self_eq_zero _

/-- Universal divisibility-sum bound: if `(X - C (f i))^(m i) ∣ p` for an injective `f` on `S`
and `p ≠ 0`, then `∑ i ∈ S, m i ≤ p.natDegree`. -/
theorem sum_ord_le_natDegree_of_dvd {ι : Type*} {F : Type*} [Field F]
    (S : Finset ι) (f : ι → F) (hf : Function.Injective f)
    (p : F[X]) (hp : p ≠ 0) (m : ι → ℕ)
    (hdvd : ∀ i ∈ S, (X - C (f i)) ^ m i ∣ p) :
    ∑ i ∈ S, m i ≤ p.natDegree := by
  have hprod : (∏ i ∈ S, (X - C (f i)) ^ m i) ∣ p := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      apply IsCoprime.pow
      have hne : f j - f i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hf h.symm))
      refine ⟨C (f j - f i)⁻¹, -C (f j - f i)⁻¹, ?_⟩
      calc C (f j - f i)⁻¹ * (X - C (f i)) + -C (f j - f i)⁻¹ * (X - C (f j))
          = C (f j - f i)⁻¹ * C (f j - f i) := by rw [map_sub]; ring
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]
    · exact hdvd
  have hdeg : (∏ i ∈ S, (X - C (f i)) ^ m i).natDegree = ∑ i ∈ S, m i := by
    rw [natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
    apply Finset.sum_congr rfl; intro i _
    rw [natDegree_pow (X - C (f i)) (m i), natDegree_X_sub_C, mul_one]
  rw [← hdeg]
  exact natDegree_le_of_dvd hprod hp


lemma domain_sq_injective : Function.Injective (fun i : Idx => BinaryIRSProfile.domain i ^ 2) := by
  intro i j h
  have hfrob : frobenius Fld 2 (BinaryIRSProfile.domain i) = frobenius Fld 2 (BinaryIRSProfile.domain j) := by
    simpa [frobenius_def] using h
  exact BinaryIRSProfile.domain.injective (frobenius_inj Fld 2 hfrob)

lemma pow_dvd_comp_X_sq_iff (p : Fld[X]) (x : Fld) (m : ℕ) :
    (X - C x) ^ (2 * m) ∣ p.comp (X ^ 2) ↔ (X - C (x ^ 2)) ^ m ∣ p := by
  have hsq : (X - C x : Fld[X]) ^ 2 = X ^ 2 - C (x ^ 2) := by
    have h2 : (2 : Fld[X]) = 0 := CharTwo.two_eq_zero
    calc (X - C x : Fld[X]) ^ 2 = X ^ 2 - 2 * X * C x + C x ^ 2 := by ring
      _ = X ^ 2 + C (x ^ 2) := by rw [h2, map_pow]; ring
      _ = X ^ 2 - C (x ^ 2) := by rw [sub_eq_add_neg, CharTwo.neg_eq]
  constructor
  · rintro ⟨q, hq⟩
    have hsqrt : (X - C x) ^ m ∣ sqrtPoly p := by
      by_cases hp : p = 0
      · simp [hp, sqrtPoly]
      · have hsne : sqrtPoly p ≠ 0 := mt (sqrtPoly_eq_zero_iff p).mp hp
        rw [← le_rootMultiplicity_iff hsne]
        have hrm := (le_rootMultiplicity_iff (pow_ne_zero 2 hsne)).mpr
          (by rw [sqrtPoly_sq]; exact ⟨q, hq⟩)
        rw [sq, rootMultiplicity_mul (mul_ne_zero hsne hsne)] at hrm
        omega
    rcases hsqrt with ⟨r, hr⟩
    have hsq_eq := congrArg (· ^ 2) hr
    rw [sqrtPoly_sq, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, hsq] at hsq_eq
    have h2r : ∀ r0 : Fld[X], r0 ^ 2 = (r0.map (frobenius Fld 2)).comp (X ^ 2) := fun r0 => by
      induction r0 using Polynomial.induction_on' with
      | add a b ha hb =>
          have h2 : (2 : Fld[X]) = 0 := CharTwo.two_eq_zero
          rw [Polynomial.map_add, add_comp, ← ha, ← hb]
          calc (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
            _ = a ^ 2 + b ^ 2 := by rw [h2]; ring
      | monomial k c =>
          rw [map_monomial, monomial_comp, monomial_pow, ← pow_mul, mul_comm 2 k,
            C_mul_X_pow_eq_monomial, frobenius_def]
    rw [h2r r] at hsq_eq
    refine ⟨r.map (frobenius Fld 2), ?_⟩
    have hcomp : p.comp (X ^ 2) = ((X - C (x ^ 2)) ^ m * r.map (frobenius Fld 2)).comp (X ^ 2) := by
      rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp]; exact hsq_eq
    exact sub_eq_zero.mp ((comp_X_sq_eq_zero_iff _).mp (by rw [sub_comp, hcomp, sub_self]))
  · rintro ⟨q, rfl⟩
    refine ⟨q.comp (X ^ 2), ?_⟩
    rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, ← hsq, ← pow_mul]

lemma rootMultiplicity_comp_X_sq (p : Fld[X]) (hp : p ≠ 0) (x : Fld) :
    (p.comp (X ^ 2)).rootMultiplicity x = 2 * p.rootMultiplicity (x ^ 2) := by
  have hne : p.comp (X ^ 2) ≠ 0 := mt (comp_X_sq_eq_zero_iff p).mp hp
  have hsne : sqrtPoly p ≠ 0 := mt (sqrtPoly_eq_zero_iff p).mp hp
  have hrm_sq : (p.comp (X ^ 2)).rootMultiplicity x = 2 * (sqrtPoly p).rootMultiplicity x := by
    rw [← sqrtPoly_sq, sq, rootMultiplicity_mul (mul_ne_zero hsne hsne)]; omega
  rw [hrm_sq]
  apply congrArg (2 * ·)
  apply le_antisymm
  · rw [le_rootMultiplicity_iff hp, ← pow_dvd_comp_X_sq_iff]
    rw [← sqrtPoly_sq, mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd (pow_rootMultiplicity_dvd (sqrtPoly p) x) 2
  · rw [le_rootMultiplicity_iff hsne]
    have h := (pow_dvd_comp_X_sq_iff p x (p.rootMultiplicity (x ^ 2))).mpr (pow_rootMultiplicity_dvd p (x ^ 2))
    rw [← le_rootMultiplicity_iff hne, hrm_sq] at h
    exact (le_rootMultiplicity_iff hsne).mp (by omega)

lemma rootMultiplicity_sqrtPoly (p : Fld[X]) (hp : p ≠ 0) (x : Fld) :
    (sqrtPoly p).rootMultiplicity x = p.rootMultiplicity (x ^ 2) := by
  have hsne : sqrtPoly p ≠ 0 := mt (sqrtPoly_eq_zero_iff p).mp hp
  have h1 := rootMultiplicity_comp_X_sq p hp x
  rw [← sqrtPoly_sq, sq, rootMultiplicity_mul (mul_ne_zero hsne hsne)] at h1
  omega

lemma pow_dvd_of_shift_coeff_zero {F : Type*} [Field F] (p : F[X]) (a : F) (m : ℕ)
    (h : ∀ i < m, (p.comp (C a + X)).coeff i = 0) :
    (X - C a) ^ m ∣ p := by
  have hx : X ^ m ∣ p.comp (C a + X) := X_pow_dvd_iff.mpr h
  rcases hx with ⟨q, hq⟩
  refine ⟨q.comp (X - C a), ?_⟩
  have hb := congrArg (fun f : F[X] => f.comp (X - C a)) hq
  simp only [comp_assoc, add_comp, mul_comp, pow_comp, X_comp, C_comp, add_sub_cancel, comp_X] at hb
  exact hb

lemma shift_coeff_zero_of_pow_dvd {F : Type*} [Field F] (p : F[X]) (a : F) (m : ℕ)
    (h : (X - C a) ^ m ∣ p) :
    ∀ i < m, (p.comp (C a + X)).coeff i = 0 := by
  rcases h with ⟨q, rfl⟩
  rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_left]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _)

/-! ### Part 3: Quadratic Char-2 Resultant Identities via `AlgebraicClosure` -/

section QuadResultant

variable {K : Type*} [Field K] [CharP K 2]

private lemma quad_splits_algClosed (g0 g1 g2 : K) (hg2 : g2 ≠ 0) :
    let L := AlgebraicClosure K
    let ι : K →+* L := algebraMap K L
    ∃ (r1 r2 α β : L),
      α ^ 2 = r1 ∧ β ^ 2 = r2 ∧
      r1 + r2 = ι g1 / ι g2 ∧ r1 * r2 = ι g0 / ι g2 ∧
      (C g0 + C g1 * X + C g2 * X ^ 2).map ι = C (ι g2) * (X - C r1) * (X - C r2) ∧
      ((C g0 + C g1 * X + C g2 * X ^ 2).comp (X ^ 2)).map ι =
        C (ι g2) * ((X - C α) ^ 2 * (X - C β) ^ 2) := by
  intro L ι
  haveI : CharP L 2 := charP_of_injective_algebraMap ι.injective 2
  have h2L : (2 : L) = 0 := CharTwo.two_eq_zero
  have hnegL : ∀ u : L, -u = u := CharTwo.neg_eq
  have hg2L : ι g2 ≠ 0 := (map_ne_zero ι).mpr hg2
  set G : L[X] := (C g0 + C g1 * X + C g2 * X ^ 2).map ι
  have hGeq : G = C (ι g0) + C (ι g1) * X + C (ι g2) * X ^ 2 := by
    simp [G, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  have hGdeg : G.degree ≠ 0 := by
    have hnd : G.natDegree = 2 := by
      apply le_antisymm
      · rw [hGeq]
        refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp)
          (natDegree_C_mul_le _ _ |>.trans (by simp)))) (natDegree_C_mul_le _ _ |>.trans (by simp)))
      · apply le_natDegree_of_ne_zero
        rw [hGeq]; simp [coeff_C, coeff_X, coeff_X_pow, hg2L]
    rw [degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hnd; omega), hnd]
    norm_num
  obtain ⟨r1, hr1⟩ := IsAlgClosed.exists_root G hGdeg
  have hr1_eq : ι g0 + ι g1 * r1 + ι g2 * r1 ^ 2 = 0 := by
    have h := hr1; rw [IsRoot.def, hGeq] at h; simpa using h
  set r2 : L := ι g1 / ι g2 + r1
  have hr_sum : r1 + r2 = ι g1 / ι g2 := by
    dsimp [r2]
    calc r1 + (ι g1 / ι g2 + r1) = ι g1 / ι g2 + (r1 + r1) := by ring
      _ = ι g1 / ι g2 := by rw [CharTwo.add_self_eq_zero, add_zero]
  have hr_prod : r1 * r2 = ι g0 / ι g2 := by
    have h1 : ι g2 * (r1 * r2) = ι g1 * r1 + ι g2 * r1 ^ 2 := by
      dsimp [r2]; field_simp [hg2L]
    have h2 : ι g1 * r1 + ι g2 * r1 ^ 2 = ι g0 := by
      have := congrArg (· + ι g0) hr1_eq
      calc ι g1 * r1 + ι g2 * r1 ^ 2
          = (ι g0 + ι g1 * r1 + ι g2 * r1 ^ 2) + ι g0 := by
            rw [show (ι g0 + ι g1 * r1 + ι g2 * r1 ^ 2) + ι g0 = (ι g0 + ι g0) + (ι g1 * r1 + ι g2 * r1 ^ 2) by ring,
              CharTwo.add_self_eq_zero, zero_add]
        _ = 0 + ι g0 := by rw [hr1_eq]
        _ = ι g0 := zero_add _
    rw [eq_div_iff hg2L, mul_comm, h1, h2]
  have hα_deg : (X ^ 2 - C r1 : L[X]).degree ≠ 0 := by
    have hnd : (X ^ 2 - C r1 : L[X]).natDegree = 2 := by
      rw [natDegree_sub_C, natDegree_X_pow]
    rw [degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hnd; omega), hnd]; norm_num
  have hβ_deg : (X ^ 2 - C r2 : L[X]).degree ≠ 0 := by
    have hnd : (X ^ 2 - C r2 : L[X]).natDegree = 2 := by
      rw [natDegree_sub_C, natDegree_X_pow]
    rw [degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hnd; omega), hnd]; norm_num
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (X ^ 2 - C r1 : L[X]) hα_deg
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (X ^ 2 - C r2 : L[X]) hβ_deg
  have hα2 : α ^ 2 = r1 := sub_eq_zero.mp (by simpa [IsRoot.def] using hα)
  have hβ2 : β ^ 2 = r2 := sub_eq_zero.mp (by simpa [IsRoot.def] using hβ)
  have hGfac : G = C (ι g2) * (X - C r1) * (X - C r2) := by
    rw [hGeq]
    have h1 : ι g2 * (r1 + r2) = ι g1 := by rw [hr_sum, mul_div_cancel₀ _ hg2L]
    have h2 : ι g2 * (r1 * r2) = ι g0 := by rw [hr_prod, mul_div_cancel₀ _ hg2L]
    calc C (ι g0) + C (ι g1) * X + C (ι g2) * X ^ 2
        = C (ι g2 * (r1 * r2)) + C (ι g2 * (r1 + r2)) * X + C (ι g2) * X ^ 2 := by rw [h1, h2]
      _ = C (ι g2) * (X ^ 2 + C (r1 + r2) * X + C (r1 * r2)) := by simp only [map_mul, map_add]; ring
      _ = C (ι g2) * (X - C r1) * (X - C r2) := by
          have hneg : ∀ p : L[X], -p = p := CharTwo.neg_eq
          simp only [sub_eq_add_neg, hneg, map_add, map_mul]; ring
  have hG2fac : ((C g0 + C g1 * X + C g2 * X ^ 2).comp (X ^ 2)).map ι =
      C (ι g2) * ((X - C α) ^ 2 * (X - C β) ^ 2) := by
    have hcomp : ((C g0 + C g1 * X + C g2 * X ^ 2).comp (X ^ 2)).map ι = G.comp (X ^ 2) := by
      simp [G, Polynomial.map_comp]
    rw [hcomp, hGfac]
    simp only [mul_comp, C_comp, sub_comp, X_comp]
    have hsq : ∀ u : L, (X - C u : L[X]) ^ 2 = X ^ 2 - C (u ^ 2) := fun u => by
      have h2p : (2 : L[X]) = 0 := CharTwo.two_eq_zero
      have hnegp : ∀ p : L[X], -p = p := CharTwo.neg_eq
      simp only [sub_eq_add_neg, hnegp]
      calc (X + C u : L[X]) ^ 2 = X ^ 2 + 2 * X * C u + C u ^ 2 := by ring
        _ = X ^ 2 + C (u ^ 2) := by rw [h2p, map_pow]; ring
    rw [← hα2, ← hβ2, ← hsq α, ← hsq β]; ring
  exact ⟨r1, r2, α, β, hα2, hβ2, hr_sum, hr_prod, hGfac, hG2fac⟩

/-- **Exact char-2 `(5, 4) ↔ (5, 2)` resultant reduction** (for weighted order bounds):
for `G = g0 + g1 V + g2 V^2` (`g2 ≠ 0`), `deg E, deg O ≤ 2`, and ANY `s : K`:
`s^4 * Res_Y^{(5, 4)}(E(Y^2) + Y O(Y^2), G(Y^2)) = Res_V^{(5, 2)}(s^2 E^2 + V (G + s O)^2, G)`. -/
theorem char2_resultant_5_4_eq_5_2 (E O : K[X]) (g0 g1 g2 s : K) (hg2 : g2 ≠ 0)
    (hE : E.natDegree ≤ 2) (hO : O.natDegree ≤ 2) :
    let G : K[X] := C g0 + C g1 * X + C g2 * X ^ 2
    s ^ 4 * Polynomial.resultant (E.comp (X ^ 2) + X * O.comp (X ^ 2)) (G.comp (X ^ 2)) 5 4 =
      Polynomial.resultant (C (s ^ 2) * E ^ 2 + X * (G + C s * O) ^ 2) G 5 2 := by
  intro G
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  haveI : CharP L 2 := charP_of_injective_algebraMap ι.injective 2
  have hneg1 : (-1 : L) = 1 := by rw [CharTwo.neg_eq]
  obtain ⟨r1, r2, α, β, hα2, hβ2, _, _, hGfac, hG2fac⟩ := quad_splits_algClosed g0 g1 g2 hg2
  apply ι.injective
  rw [map_mul, map_pow, ← Polynomial.resultant_map_map, ← Polynomial.resultant_map_map]
  set f0L : L[X] := (E.comp (X ^ 2) + X * O.comp (X ^ 2)).map ι
  set ΨL : L[X] := (C (s ^ 2) * E ^ 2 + X * (G + C s * O) ^ 2).map ι
  have hf0deg : f0L.natDegree ≤ 5 := by
    refine natDegree_map_le.trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
    · rw [natDegree_comp_X_sq]; omega
    · refine natDegree_mul_le.trans ?_; rw [natDegree_X, natDegree_comp_X_sq]; omega
  have hΨdeg : ΨL.natDegree ≤ 5 := by
    have hGdeg : G.natDegree ≤ 2 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (by simp) (natDegree_C_mul_le _ _ |>.trans (by simp))))
        (natDegree_C_mul_le _ _ |>.trans (by simp)))
    have hGO : (G + C s * O).natDegree ≤ 2 :=
      (natDegree_add_le _ _).trans (max_le hGdeg ((natDegree_C_mul_le _ _).trans hO))
    refine natDegree_map_le.trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
    · exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))
    · have hx1 : (X : K[X]).natDegree ≤ 1 := natDegree_X_le
      have hsq4 : ((G + C s * O) ^ 2).natDegree ≤ 4 := natDegree_pow_le.trans (by omega)
      exact natDegree_mul_le.trans (by omega)
  rw [show (G.comp (X ^ 2)).map ι = C (ι g2) * ((X - C α) ^ 2 * (X - C β) ^ 2) from hG2fac]
  rw [show G.map ι = C (ι g2) * ((X - C r1) * (X - C r2)) by rw [hGfac]; ring]
  have hdegα : ((X - C α : L[X]) ^ 2).natDegree = 2 := by rw [natDegree_pow, natDegree_X_sub_C]
  have hdegβ : ((X - C β : L[X]) ^ 2).natDegree = 2 := by rw [natDegree_pow, natDegree_X_sub_C]
  have hdegr1 : (X - C r1 : L[X]).natDegree = 1 := natDegree_X_sub_C r1
  have hdegr2 : (X - C r2 : L[X]).natDegree = 1 := natDegree_X_sub_C r2
  rw [Polynomial.resultant_C_mul_right, Polynomial.resultant_C_mul_right]
  conv_lhs =>
    rw [show (4 : ℕ) = ((X - C α : L[X]) ^ 2).natDegree + ((X - C β : L[X]) ^ 2).natDegree by omega,
      Polynomial.resultant_mul_right _ _ _ 5 hf0deg]
  conv_rhs =>
    rw [show (2 : ℕ) = (X - C r1 : L[X]).natDegree + (X - C r2 : L[X]).natDegree by omega,
      Polynomial.resultant_mul_right _ _ _ 5 hΨdeg]
  rw [hdegα, hdegβ, hdegr1, hdegr2,
    Polynomial.resultant_X_sub_C_pow_right f0L α 5 2 hf0deg,
    Polynomial.resultant_X_sub_C_pow_right f0L β 5 2 hf0deg,
    Polynomial.resultant_X_sub_C_right ΨL 5 r1 hΨdeg,
    Polynomial.resultant_X_sub_C_right ΨL 5 r2 hΨdeg, hneg1]
  simp only [one_pow, one_mul]
  have heval_pt : ∀ (u r : L), u ^ 2 = r → (G.map ι).eval r = 0 →
      (ι s) ^ 2 * (f0L.eval u) ^ 2 = ΨL.eval r := by
    intro u r hu hr
    have hf0u : f0L.eval u = (E.map ι).eval r + u * (O.map ι).eval r := by
      simp only [f0L, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_comp,
        Polynomial.map_pow, eval_add, eval_mul, eval_X, eval_comp, eval_pow, hu]
    have hΨr : ΨL.eval r = (ι s) ^ 2 * ((E.map ι).eval r) ^ 2 + r * ((G.map ι).eval r + ι s * (O.map ι).eval r) ^ 2 := by
      simp only [ΨL, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X, eval_add, eval_mul, eval_pow, eval_C, eval_X, map_pow]
    rw [hf0u, hΨr, hr, zero_add]
    have h2L : (2 : L) = 0 := CharTwo.two_eq_zero
    calc (ι s) ^ 2 * ((E.map ι).eval r + u * (O.map ι).eval r) ^ 2
        = (ι s) ^ 2 * (((E.map ι).eval r) ^ 2 + 2 * (E.map ι).eval r * (u * (O.map ι).eval r) +
            u ^ 2 * ((O.map ι).eval r) ^ 2) := by ring
      _ = (ι s) ^ 2 * ((E.map ι).eval r) ^ 2 + r * (ι s * (O.map ι).eval r) ^ 2 := by
          rw [h2L, hu]; ring
  have hr1_0 : (G.map ι).eval r1 = 0 := by rw [hGfac]; simp
  have hr2_0 : (G.map ι).eval r2 = 0 := by rw [hGfac]; simp
  have h1 := heval_pt α r1 hα2 hr1_0
  have h2 := heval_pt β r2 hβ2 hr2_0
  calc ι s ^ 4 * (ι g2 ^ 5 * (f0L.eval α ^ 2 * f0L.eval β ^ 2))
      = ι g2 ^ 5 * ((ι s ^ 2 * f0L.eval α ^ 2) * (ι s ^ 2 * f0L.eval β ^ 2)) := by ring
    _ = ι g2 ^ 5 * (ΨL.eval r1 * ΨL.eval r2) := by rw [h1, h2]

/-- **Exact char-2 `det M = 0, p ≠ 0` resultant factorization** over any char-2 field `K`:
`Res_Y^{(5, 4)}(f_0, f_1) = (p^4 g_0 + p^2 r_val^2 g_1 + r_val^4 g_2) * (M20^2 + M21 M10)^2`! -/
theorem char2_resultant_5_4_syzygy_factor
    (P0 P1 P2 C0 C1 C2 B0 B1 B2 p c b xVar M21 M20 M10 : K)
    (hp : p ≠ 0) (hg2 : C2 + xVar * B2 ≠ 0)
    (hsyz0 : p * P0 + c * C0 + b * B0 = 0)
    (hsyz1 : p * P1 + c * C1 + b * B1 = 0)
    (hsyz2 : p * P2 + c * C2 + b * B2 = 0)
    (hM21 : p * M21 = C2 * B1 + C1 * B2)
    (hM20 : p * M20 = C2 * B0 + C0 * B2)
    (hM10 : p * M10 = C1 * B0 + C0 * B1) :
    let g0 := C0 + xVar * B0
    let g1 := C1 + xVar * B1
    let g2 := C2 + xVar * B2
    let rVal := b + xVar * c
    let E : K[X] := C P0 + C P1 * X + C P2 * X ^ 2
    let O : K[X] := C B0 + C B1 * X + C B2 * X ^ 2
    let G : K[X] := C g0 + C g1 * X + C g2 * X ^ 2
    Polynomial.resultant (E.comp (X ^ 2) + X * O.comp (X ^ 2)) (G.comp (X ^ 2)) 5 4 =
      (p ^ 4 * g0 + p ^ 2 * rVal ^ 2 * g1 + rVal ^ 4 * g2) * (M20 ^ 2 + M21 * M10) ^ 2 := by
  intro g0 g1 g2 rVal E O G
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  haveI : CharP L 2 := charP_of_injective_algebraMap ι.injective 2
  have h2L : (2 : L) = 0 := CharTwo.two_eq_zero
  have hneg1 : (-1 : L) = 1 := by rw [CharTwo.neg_eq]
  have hpL : ι p ≠ 0 := by simp [hp]
  have hg2L : ι g2 ≠ 0 := (map_ne_zero ι).mpr hg2
  obtain ⟨r1, r2, α, β, hα2, hβ2, hr_sum, hr_prod, hGfac, hG2fac⟩ := quad_splits_algClosed g0 g1 g2 hg2
  apply ι.injective
  rw [← Polynomial.resultant_map_map]
  set f0L : L[X] := (E.comp (X ^ 2) + X * O.comp (X ^ 2)).map ι
  have hf0deg : f0L.natDegree ≤ 5 := by
    have hE : E.natDegree ≤ 2 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (by simp) (natDegree_C_mul_le _ _ |>.trans (by simp))))
        (natDegree_C_mul_le _ _ |>.trans (by simp)))
    have hO : O.natDegree ≤ 2 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (by simp) (natDegree_C_mul_le _ _ |>.trans (by simp))))
        (natDegree_C_mul_le _ _ |>.trans (by simp)))
    refine natDegree_map_le.trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
    · rw [natDegree_comp_X_sq]; omega
    · refine natDegree_mul_le.trans ?_; rw [natDegree_X, natDegree_comp_X_sq]; omega
  rw [show (G.comp (X ^ 2)).map ι = C (ι g2) * ((X - C α) ^ 2 * (X - C β) ^ 2) from hG2fac]
  have hdegα : ((X - C α : L[X]) ^ 2).natDegree = 2 := by rw [natDegree_pow, natDegree_X_sub_C]
  have hdegβ : ((X - C β : L[X]) ^ 2).natDegree = 2 := by rw [natDegree_pow, natDegree_X_sub_C]
  rw [Polynomial.resultant_C_mul_right,
    show (4 : ℕ) = ((X - C α : L[X]) ^ 2).natDegree + ((X - C β : L[X]) ^ 2).natDegree by omega,
    Polynomial.resultant_mul_right _ _ _ 5 hf0deg, hdegα, hdegβ,
    Polynomial.resultant_X_sub_C_pow_right f0L α 5 2 hf0deg,
    Polynomial.resultant_X_sub_C_pow_right f0L β 5 2 hf0deg, hneg1]
  simp only [one_pow, one_mul]
  -- At any root u (u^2 = r) of G, p^2 * f0(u)^2 = (p^2 * r + rVal^2) * O(r)^2!
  have hroot_sq : ∀ (u r : L), u ^ 2 = r → (G.map ι).eval r = 0 →
      (ι p) ^ 2 * (f0L.eval u) ^ 2 = ((ι p) ^ 2 * r + (ι rVal) ^ 2) * ((O.map ι).eval r) ^ 2 := by
    intro u r hu hr
    have hGr : ι g0 + ι g1 * r + ι g2 * r ^ 2 = 0 := by
      simpa [G, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow] using hr
    have hE_eq : ι p * (E.map ι).eval r = ι c * (ι g0 + ι g1 * r + ι g2 * r ^ 2) + ι rVal * (O.map ι).eval r := by
      have hs0 : ι p * ι P0 = ι c * ι C0 + ι b * ι B0 := by
        have := congrArg ι hsyz0; simp only [map_add, map_mul, map_zero] at this
        have hadd := congrArg (· + (ι c * ι C0 + ι b * ι B0)) this
        have hca : (ι c * ι C0 + ι b * ι B0) + (ι c * ι C0 + ι b * ι B0) = 0 := CharTwo.add_self_eq_zero _
        linear_combination hadd - hca
      have hs1 : ι p * ι P1 = ι c * ι C1 + ι b * ι B1 := by
        have := congrArg ι hsyz1; simp only [map_add, map_mul, map_zero] at this
        have hadd := congrArg (· + (ι c * ι C1 + ι b * ι B1)) this
        have hca : (ι c * ι C1 + ι b * ι B1) + (ι c * ι C1 + ι b * ι B1) = 0 := CharTwo.add_self_eq_zero _
        linear_combination hadd - hca
      have hs2 : ι p * ι P2 = ι c * ι C2 + ι b * ι B2 := by
        have := congrArg ι hsyz2; simp only [map_add, map_mul, map_zero] at this
        have hadd := congrArg (· + (ι c * ι C2 + ι b * ι B2)) this
        have hca : (ι c * ι C2 + ι b * ι B2) + (ι c * ι C2 + ι b * ι B2) = 0 := CharTwo.add_self_eq_zero _
        linear_combination hadd - hca
      simp only [E, O, g0, g1, g2, rVal, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, eval_add, eval_mul, eval_pow, eval_C, eval_X, map_add, map_mul]
      have h2x : ∀ t : L, t + t = 0 := CharTwo.add_self_eq_zero
      have hz0 : ι c * ι xVar * ι B0 + ι c * ι xVar * ι B0 = 0 := h2x _
      have hz1 : ι c * ι xVar * ι B1 * r + ι c * ι xVar * ι B1 * r = 0 := h2x _
      have hz2 : ι c * ι xVar * ι B2 * r ^ 2 + ι c * ι xVar * ι B2 * r ^ 2 = 0 := h2x _
      linear_combination hs0 + r * hs1 + r ^ 2 * hs2 - hz0 - hz1 - hz2
    have hpf0 : ι p * f0L.eval u = (ι p * u + ι rVal) * (O.map ι).eval r := by
      have hf0u : f0L.eval u = (E.map ι).eval r + u * (O.map ι).eval r := by
        simp only [f0L, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_comp,
          Polynomial.map_pow, eval_add, eval_mul, eval_X, eval_comp, eval_pow, hu]
      rw [hf0u, mul_add, hE_eq, hGr, mul_zero, zero_add]; ring
    have hsq : (ι p * u + ι rVal) ^ 2 = (ι p) ^ 2 * r + (ι rVal) ^ 2 := by
      calc (ι p * u + ι rVal) ^ 2 = (ι p) ^ 2 * u ^ 2 + 2 * (ι p * u) * ι rVal + (ι rVal) ^ 2 := by ring
        _ = (ι p) ^ 2 * r + (ι rVal) ^ 2 := by rw [h2L, hu]; ring
    calc (ι p) ^ 2 * (f0L.eval u) ^ 2 = (ι p * f0L.eval u) ^ 2 := by ring
      _ = ((ι p * u + ι rVal) * (O.map ι).eval r) ^ 2 := by rw [hpf0]
      _ = ((ι p) ^ 2 * r + (ι rVal) ^ 2) * ((O.map ι).eval r) ^ 2 := by rw [mul_pow, hsq]
  have hr1_0 : (G.map ι).eval r1 = 0 := by rw [hGfac]; simp
  have hr2_0 : (G.map ι).eval r2 = 0 := by rw [hGfac]; simp
  have hsq1 := hroot_sq α r1 hα2 hr1_0
  have hsq2 := hroot_sq β r2 hβ2 hr2_0
  -- Vieta part 1: g2 * (p^2 r1 + rVal^2) * (p^2 r2 + rVal^2) = p^4 g0 + p^2 rVal^2 g1 + rVal^4 g2
  have hV1 : ι g2 * ((ι p) ^ 2 * r1 + (ι rVal) ^ 2) * ((ι p) ^ 2 * r2 + (ι rVal) ^ 2) =
      (ι p) ^ 4 * ι g0 + (ι p) ^ 2 * (ι rVal) ^ 2 * ι g1 + (ι rVal) ^ 4 * ι g2 := by
    have h1 : ι g2 * (r1 + r2) = ι g1 := by rw [hr_sum, mul_div_cancel₀ _ hg2L]
    have h2 : ι g2 * (r1 * r2) = ι g0 := by rw [hr_prod, mul_div_cancel₀ _ hg2L]
    linear_combination (ι p) ^ 4 * h2 + (ι p) ^ 2 * (ι rVal) ^ 2 * h1
  -- Vieta part 2: g2^2 * O(r1) * O(r2) = p^2 * (M20^2 + M21 * M10)
  have hV2 : (ι g2) ^ 2 * (O.map ι).eval r1 * (O.map ι).eval r2 =
      (ι p) ^ 2 * ((ι M20) ^ 2 + ι M21 * ι M10) := by
    have h1 : ι g2 * (r1 + r2) = ι g1 := by rw [hr_sum, mul_div_cancel₀ _ hg2L]
    have h2 : ι g2 * (r1 * r2) = ι g0 := by rw [hr_prod, mul_div_cancel₀ _ hg2L]
    have hsq_sum : (ι g2) ^ 2 * (r1 ^ 2 + r2 ^ 2) = (ι g1) ^ 2 := by
      have : (r1 + r2) ^ 2 = r1 ^ 2 + r2 ^ 2 := by
        calc (r1 + r2) ^ 2 = r1 ^ 2 + 2 * r1 * r2 + r2 ^ 2 := by ring
          _ = r1 ^ 2 + r2 ^ 2 := by rw [h2L]; ring
      calc (ι g2) ^ 2 * (r1 ^ 2 + r2 ^ 2) = (ι g2 * (r1 + r2)) ^ 2 := by rw [mul_pow, this]
        _ = (ι g1) ^ 2 := by rw [h1]
    have hO1 : (O.map ι).eval r1 = ι B0 + ι B1 * r1 + ι B2 * r1 ^ 2 := by
      simp [O, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
    have hO2 : (O.map ι).eval r2 = ι B0 + ι B1 * r2 + ι B2 * r2 ^ 2 := by
      simp [O, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
    have hM21L : ι g2 * ι B1 + ι g1 * ι B2 = ι p * ι M21 := by
      have := congrArg ι hM21; simp only [map_add, map_mul] at this
      simp only [g1, g2, map_add, map_mul]
      have hz := CharTwo.add_self_eq_zero (ι xVar * ι B2 * ι B1)
      linear_combination -this + hz
    have hM20L : ι g2 * ι B0 + ι g0 * ι B2 = ι p * ι M20 := by
      have := congrArg ι hM20; simp only [map_add, map_mul] at this
      simp only [g0, g2, map_add, map_mul]
      have hz := CharTwo.add_self_eq_zero (ι xVar * ι B2 * ι B0)
      linear_combination -this + hz
    have hM10L : ι g1 * ι B0 + ι g0 * ι B1 = ι p * ι M10 := by
      have := congrArg ι hM10; simp only [map_add, map_mul] at this
      simp only [g0, g1, map_add, map_mul]
      have hz := CharTwo.add_self_eq_zero (ι xVar * ι B1 * ι B0)
      linear_combination -this + hz
    rw [hO1, hO2]
    have hexp : (ι g2) ^ 2 * (ι B0 + ι B1 * r1 + ι B2 * r1 ^ 2) * (ι B0 + ι B1 * r2 + ι B2 * r2 ^ 2) =
        (ι g2 * ι B0 + ι g0 * ι B2) ^ 2 + (ι g2 * ι B1 + ι g1 * ι B2) * (ι g1 * ι B0 + ι g0 * ι B1) := by
      have h2m : ∀ t : L, 2 * t = 0 := fun t => by rw [h2L, zero_mul]
      have hz1 := h2m (ι g2 * ι g0 * ι B0 * ι B2)
      have hz2 := h2m (ι g2 * ι g1 * ι g0 * ι B1 * ι B2)
      -- Wait: simplify using (g2 * (r1 + r2) = g1, g2 * (r1 * r2) = g0, g2^2 * (r1^2 + r2^2) = g1^2)!
      have hr12_cube : (ι g2) ^ 2 * (r1 * r2 * (r1 + r2)) = ι g0 * ι g1 := by
        calc (ι g2) ^ 2 * (r1 * r2 * (r1 + r2)) = (ι g2 * (r1 * r2)) * (ι g2 * (r1 + r2)) := by ring
          _ = ι g0 * ι g1 := by rw [h2, h1]
      have hr12_sq : (ι g2) ^ 2 * (r1 * r2) ^ 2 = (ι g0) ^ 2 := by
        calc (ι g2) ^ 2 * (r1 * r2) ^ 2 = (ι g2 * (r1 * r2)) ^ 2 := by ring
          _ = (ι g0) ^ 2 := by rw [h2]
      have hmid : (ι g2) ^ 2 * (ι B0 + ι B1 * r1 + ι B2 * r1 ^ 2) * (ι B0 + ι B1 * r2 + ι B2 * r2 ^ 2) =
          (ι g2) ^ 2 * (ι B0) ^ 2 + ι g2 * ι B0 * ι B1 * (ι g2 * (r1 + r2)) +
          ι B0 * ι B2 * ((ι g2) ^ 2 * (r1 ^ 2 + r2 ^ 2)) + ι g2 * (ι B1) ^ 2 * (ι g2 * (r1 * r2)) +
          ι B1 * ι B2 * ((ι g2) ^ 2 * (r1 * r2 * (r1 + r2))) + (ι B2) ^ 2 * ((ι g2) ^ 2 * (r1 * r2) ^ 2) := by ring
      rw [hmid, h1, h2, hsq_sum, hr12_cube, hr12_sq]
      linear_combination -hz1
    rw [hexp, hM20L, hM21L, hM10L]; ring
  apply mul_left_cancel₀ (pow_ne_zero 4 hpL)
  simp only [map_mul, map_add, map_pow]
  calc ι p ^ 4 * (ι g2 ^ 5 * (f0L.eval α ^ 2 * f0L.eval β ^ 2))
      = ι g2 ^ 5 * ((ι p ^ 2 * f0L.eval α ^ 2) * (ι p ^ 2 * f0L.eval β ^ 2)) := by ring
    _ = ι g2 ^ 5 * ((((ι p) ^ 2 * r1 + (ι rVal) ^ 2) * ((O.map ι).eval r1) ^ 2) *
          (((ι p) ^ 2 * r2 + (ι rVal) ^ 2) * ((O.map ι).eval r2) ^ 2)) := by rw [hsq1, hsq2]
    _ = (ι g2 * ((ι p) ^ 2 * r1 + (ι rVal) ^ 2) * ((ι p) ^ 2 * r2 + (ι rVal) ^ 2)) *
          ((ι g2) ^ 2 * (O.map ι).eval r1 * (O.map ι).eval r2) ^ 2 := by ring
    _ = ((ι p) ^ 4 * ι g0 + (ι p) ^ 2 * (ι rVal) ^ 2 * ι g1 + (ι rVal) ^ 4 * ι g2) *
          ((ι p) ^ 2 * ((ι M20) ^ 2 + ι M21 * ι M10)) ^ 2 := by rw [hV1, hV2]
    _ = ι p ^ 4 * (((ι p) ^ 4 * ι g0 + (ι p) ^ 2 * (ι rVal) ^ 2 * ι g1 + (ι rVal) ^ 4 * ι g2) *
          ((ι M20) ^ 2 + ι M21 * ι M10) ^ 2) := by ring

end QuadResultant

lemma res_5_4_eq_5_2_of_inj {K : Type*} [Field K] [CharP K 2]
    (ι : Fld[X] →+* K) (hι : Function.Injective ι)
    (Esh Osh A1s Gsh Ψ : BiPoly Fld)
    (hEdeg : Esh.natDegree ≤ 2) (hOdeg : Osh.natDegree ≤ 2) (hGdeg : Gsh.natDegree ≤ 2)
    (hg2_sh_ne : Gsh.coeff 2 ≠ 0)
    (hG_add : Gsh + C X * Osh = A1s)
    (hΨ_eq : Ψ = C (X ^ 2) * Esh ^ 2 + X * A1s ^ 2) :
    X ^ 4 * Polynomial.resultant (Esh.comp (X ^ 2) + X * Osh.comp (X ^ 2)) (Gsh.comp (X ^ 2)) 5 4 =
      Polynomial.resultant Ψ Gsh 5 2 := by
  apply hι
  rw [map_mul, map_pow, ← Polynomial.resultant_map_map, ← Polynomial.resultant_map_map]
  have hG_exp : Gsh = C (Gsh.coeff 0) + C (Gsh.coeff 1) * X + C (Gsh.coeff 2) * X ^ 2 := by
    ext m; cases m with
    | zero => simp [coeff_C, coeff_X, coeff_X_pow]
    | succ m' => cases m' with
      | zero => simp [coeff_C, coeff_X, coeff_X_pow]
      | succ m'' => cases m'' with
        | zero => simp [coeff_C, coeff_X, coeff_X_pow]
        | succ m''' =>
            rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hGdeg (by omega))]
            simp [coeff_C, coeff_X, coeff_X_pow]
  have hid := char2_resultant_5_4_eq_5_2 (Esh.map ι) (Osh.map ι)
    (ι (Gsh.coeff 0)) (ι (Gsh.coeff 1)) (ι (Gsh.coeff 2)) (ι X)
    (by intro h0; exact hg2_sh_ne (hι (by rw [map_zero]; exact h0)))
    (natDegree_map_le.trans hEdeg) (natDegree_map_le.trans hOdeg)
  have hGmap : Gsh.map ι = C (ι (Gsh.coeff 0)) + C (ι (Gsh.coeff 1)) * X + C (ι (Gsh.coeff 2)) * X ^ 2 := by
    conv_lhs => rw [hG_exp]
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  have hf0map : (Esh.comp (X ^ 2) + X * Osh.comp (X ^ 2)).map ι =
      (Esh.map ι).comp (X ^ 2) + X * (Osh.map ι).comp (X ^ 2) := by
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_pow]
  have hf1map : (Gsh.comp (X ^ 2)).map ι = (Gsh.map ι).comp (X ^ 2) := by
    simp [Polynomial.map_comp, Polynomial.map_pow]
  have hΨmap : Ψ.map ι = C ((ι X) ^ 2) * (Esh.map ι) ^ 2 + X * (Gsh.map ι + C (ι X) * Osh.map ι) ^ 2 := by
    have hA1map : A1s.map ι = Gsh.map ι + C (ι X) * Osh.map ι := by
      rw [← hG_add]; simp [Polynomial.map_add, Polynomial.map_mul]
    rw [hΨ_eq, ← hA1map]; simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  rw [hf0map, hf1map, hΨmap, hGmap]
  exact hid

lemma exists_poly_syzygy_of_det_zero {K : Type*} [Field K]
    (ι : Fld[X] →+* K) (hι : Function.Injective ι)
    (hsurj : ∀ x : K, ∃ n d : Fld[X], d ≠ 0 ∧ x * ι d = ι n)
    (M : Matrix (Fin 3) (Fin 3) Fld[X]) (hdet0 : M.det = 0) :
    ∃ p0 c0 b0 : Fld[X],
      (p0 ≠ 0 ∨ c0 ≠ 0 ∨ b0 ≠ 0) ∧
      ∀ j : Fin 3, p0 * M j 0 + c0 * M j 1 + b0 * M j 2 = 0 := by
  let MK : Matrix (Fin 3) (Fin 3) K := M.map ι
  have hdetK : MK.det = 0 := by
    change (ι.mapMatrix M).det = 0
    rw [← RingHom.map_det, hdet0, map_zero]
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetK
  obtain ⟨n0, d0, hd0_ne, hd0⟩ := hsurj (v 0)
  obtain ⟨n1, d1, hd1_ne, hd1⟩ := hsurj (v 1)
  obtain ⟨n2, d2, hd2_ne, hd2⟩ := hsurj (v 2)
  set p0 : Fld[X] := n0 * d1 * d2
  set c0 : Fld[X] := d0 * n1 * d2
  set b0 : Fld[X] := d0 * d1 * n2
  refine ⟨p0, c0, b0, ?_, ?_⟩
  · by_contra hall; push Not at hall
    rcases hall with ⟨hp0, hc0, hb0⟩
    apply hv_ne; ext r; fin_cases r
    · have hn0 : n0 = 0 := by
        rcases mul_eq_zero.mp hp0 with h | h
        · exact (mul_eq_zero.mp h).resolve_right hd1_ne
        · exact absurd h hd2_ne
      rw [hn0, map_zero] at hd0
      exact (mul_eq_zero.mp hd0).resolve_right (fun h => hd0_ne (hι (by rw [map_zero]; exact h)))
    · have hn1 : n1 = 0 := by
        rcases mul_eq_zero.mp hc0 with h | h
        · exact (mul_eq_zero.mp h).resolve_left hd0_ne
        · exact absurd h hd2_ne
      rw [hn1, map_zero] at hd1
      exact (mul_eq_zero.mp hd1).resolve_right (fun h => hd1_ne (hι (by rw [map_zero]; exact h)))
    · have hn2 : n2 = 0 := by
        rcases mul_eq_zero.mp hb0 with h | h
        · exact absurd h (mul_ne_zero hd0_ne hd1_ne)
        · exact h
      rw [hn2, map_zero] at hd2
      exact (mul_eq_zero.mp hd2).resolve_right (fun h => hd2_ne (hι (by rw [map_zero]; exact h)))
  · intro j
    apply hι; rw [map_zero, map_add, map_add, map_mul ι p0, map_mul ι c0, map_mul ι b0]
    have hrow := congrFun hv_mul j
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, MK, Matrix.map_apply, Pi.zero_apply] at hrow
    have hm := congrArg (· * (ι d0 * ι d1 * ι d2)) hrow
    rw [zero_mul] at hm
    have h0' : ι p0 = v 0 * (ι d0 * ι d1 * ι d2) := by dsimp [p0]; simp only [map_mul]; rw [← hd0]; ring
    have h1' : ι c0 = v 1 * (ι d0 * ι d1 * ι d2) := by dsimp [c0]; simp only [map_mul]; rw [← hd1]; ring
    have h2' : ι b0 = v 2 * (ι d0 * ι d1 * ι d2) := by dsimp [b0]; simp only [map_mul]; rw [← hd2]; ring
    rw [h0', h1', h2']
    linear_combination hm

lemma isCoprime_of_forall_dvd_isUnit_poly {K : Type*} [Field K] [DecidableEq K]
    {a b : K[X]} (h : ∀ d : K[X], d ∣ a → d ∣ b → IsUnit d) : IsCoprime a b := by
  have hu := h (EuclideanDomain.gcd a b) (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
  obtain ⟨u, hu'⟩ := hu
  have hbez := EuclideanDomain.gcd_eq_gcd_ab a b
  rw [← hu'] at hbez
  refine ⟨EuclideanDomain.gcdA a b * (u⁻¹ : K[X]ˣ), EuclideanDomain.gcdB a b * (u⁻¹ : K[X]ˣ), ?_⟩
  calc EuclideanDomain.gcdA a b * ↑u⁻¹ * a + EuclideanDomain.gcdB a b * ↑u⁻¹ * b
      = (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) * ↑u⁻¹ := by ring
    _ = ↑u * ↑u⁻¹ := by rw [← hbez]
    _ = 1 := Units.mul_inv u

lemma coprime_triple_of_nonzero_poly {K : Type*} [Field K] [DecidableEq K]
    {p0 c0 b0 : K[X]} (hne0 : p0 ≠ 0 ∨ c0 ≠ 0 ∨ b0 ≠ 0) :
    ∃ g p c b : K[X],
      g ≠ 0 ∧ p0 = g * p ∧ c0 = g * c ∧ b0 = g * b ∧
      (p ≠ 0 ∨ c ≠ 0 ∨ b ≠ 0) ∧ (∀ d : K[X], d ∣ p → d ∣ c → d ∣ b → IsUnit d) := by
  obtain ⟨g, hg_eq⟩ : ∃ g : K[X], g = EuclideanDomain.gcd p0 (EuclideanDomain.gcd c0 b0) := ⟨_, rfl⟩
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg_eq] at hg0
    have h1 := EuclideanDomain.gcd_eq_zero_iff.mp hg0
    have h2 := EuclideanDomain.gcd_eq_zero_iff.mp h1.2
    rcases hne0 with h | h | h
    · exact h h1.1
    · exact h h2.1
    · exact h h2.2
  have hg_p : g ∣ p0 := by rw [hg_eq]; exact EuclideanDomain.gcd_dvd_left p0 (EuclideanDomain.gcd c0 b0)
  have hg_c : g ∣ c0 := by rw [hg_eq]; exact (EuclideanDomain.gcd_dvd_right p0 (EuclideanDomain.gcd c0 b0)).trans (EuclideanDomain.gcd_dvd_left c0 b0)
  have hg_b : g ∣ b0 := by rw [hg_eq]; exact (EuclideanDomain.gcd_dvd_right p0 (EuclideanDomain.gcd c0 b0)).trans (EuclideanDomain.gcd_dvd_right c0 b0)
  rcases hg_p with ⟨p, hp⟩
  rcases hg_c with ⟨c, hc⟩
  rcases hg_b with ⟨b, hb⟩
  refine ⟨g, p, c, b, hg_ne, hp, hc, hb, ?_, ?_⟩
  · rcases hne0 with h | h | h
    · left; intro hp0; rw [hp0, mul_zero] at hp; exact h hp
    · right; left; intro hc0; rw [hc0, mul_zero] at hc; exact h hc
    · right; right; intro hb0; rw [hb0, mul_zero] at hb; exact h hb
  · intro d hdp hdc hdb
    have hd_all : g * d ∣ g := by
      conv_rhs => rw [hg_eq]
      apply EuclideanDomain.dvd_gcd
      · rw [hp]; exact mul_dvd_mul_left g hdp
      · apply EuclideanDomain.dvd_gcd
        · rw [hc]; exact mul_dvd_mul_left g hdc
        · rw [hb]; exact mul_dvd_mul_left g hdb
    rcases hd_all with ⟨u, hu⟩
    have hdu : d * u = 1 := mul_left_cancel₀ hg_ne (by
      calc g * (d * u) = g * d * u := by ring
        _ = g := hu.symm
        _ = g * 1 := (mul_one g).symm)
    exact isUnit_iff_exists_inv.mpr ⟨u, hdu⟩

lemma dvd_of_syzygy_coprime_poly {K : Type*} [Field K] [DecidableEq K]
    {p c b N X1 X2 : K[X]} (hp : p ≠ 0)
    (hcop : ∀ d : K[X], d ∣ p → d ∣ c → d ∣ b → IsUnit d)
    (hpc : p * X1 = c * N) (hpb : p * X2 = b * N) : p ∣ N := by
  obtain ⟨g, hg_eq⟩ : ∃ g : K[X], g = EuclideanDomain.gcd p N := ⟨_, rfl⟩
  have hg_ne : g ≠ 0 := fun h0 => hp (EuclideanDomain.gcd_eq_zero_iff.mp (hg_eq ▸ h0)).1
  rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_left p N) with ⟨p', hp'⟩
  rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_right p N) with ⟨N', hN'⟩
  have hp'_cop : IsCoprime p' N' := by
    have hbez : g = p * EuclideanDomain.gcdA p N + N * EuclideanDomain.gcdB p N :=
      hg_eq.trans (EuclideanDomain.gcd_eq_gcd_ab p N)
    refine ⟨EuclideanDomain.gcdA p N, EuclideanDomain.gcdB p N, ?_⟩
    apply mul_left_cancel₀ hg_ne
    calc g * (EuclideanDomain.gcdA p N * p' + EuclideanDomain.gcdB p N * N')
        = (g * p') * EuclideanDomain.gcdA p N + (g * N') * EuclideanDomain.gcdB p N := by ring
      _ = p * EuclideanDomain.gcdA p N + N * EuclideanDomain.gcdB p N := by rw [← hp', ← hN']
      _ = g := hbez.symm
      _ = g * 1 := (mul_one g).symm
  have hp'_c : p' ∣ c := by
    have hd : p' ∣ c * N' := by
      refine ⟨X1, ?_⟩
      apply mul_left_cancel₀ hg_ne
      calc g * (c * N') = c * (g * N') := by ring
        _ = c * N := by rw [← hN']
        _ = p * X1 := hpc.symm
        _ = g * (p' * X1) := by rw [hp']; ring
    exact hp'_cop.dvd_of_dvd_mul_right hd
  have hp'_b : p' ∣ b := by
    have hd : p' ∣ b * N' := by
      refine ⟨X2, ?_⟩
      apply mul_left_cancel₀ hg_ne
      calc g * (b * N') = b * (g * N') := by ring
        _ = b * N := by rw [← hN']
        _ = p * X2 := hpb.symm
        _ = g * (p' * X2) := by rw [hp']; ring
    exact hp'_cop.dvd_of_dvd_mul_right hd
  have hp'_u : IsUnit p' := hcop p' ⟨g, by rw [hp', mul_comm]⟩ hp'_c hp'_b
  obtain ⟨u, hu⟩ := hp'_u
  refine ⟨(u⁻¹ : K[X]ˣ) * N', ?_⟩
  calc N = g * N' := hN'
    _ = g * (↑u * ↑u⁻¹) * N' := by rw [Units.mul_inv, mul_one]
    _ = (g * ↑u) * (↑u⁻¹ * N') := by ring
    _ = p * (↑u⁻¹ * N') := by rw [hu, ← hp']

lemma dvd_of_sq_dvd_sq_poly {K : Type*} [Field K] [DecidableEq K]
    {a b : K[X]} (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  by_cases ha : a = 0
  · subst ha; simp at h; rw [h]
  · obtain ⟨g, hg_eq⟩ : ∃ g : K[X], g = EuclideanDomain.gcd a b := ⟨_, rfl⟩
    have hg_ne : g ≠ 0 := fun h0 => ha (EuclideanDomain.gcd_eq_zero_iff.mp (hg_eq ▸ h0)).1
    rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_left a b) with ⟨a', ha'⟩
    rcases (hg_eq ▸ EuclideanDomain.gcd_dvd_right a b) with ⟨b', hb'⟩
    have hcop : IsCoprime a' b' := by
      have hbez : g = a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b :=
        hg_eq.trans (EuclideanDomain.gcd_eq_gcd_ab a b)
      refine ⟨EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b, ?_⟩
      apply mul_left_cancel₀ hg_ne
      calc g * (EuclideanDomain.gcdA a b * a' + EuclideanDomain.gcdB a b * b')
          = (g * a') * EuclideanDomain.gcdA a b + (g * b') * EuclideanDomain.gcdB a b := by ring
        _ = a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b := by rw [← ha', ← hb']
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    have hd2 : a' ^ 2 ∣ b' ^ 2 := by
      rcases h with ⟨w, hw⟩
      refine ⟨w, mul_left_cancel₀ (pow_ne_zero 2 hg_ne) ?_⟩
      calc g ^ 2 * b' ^ 2 = (g * b') ^ 2 := by ring
        _ = b ^ 2 := by rw [← hb']
        _ = a ^ 2 * w := hw
        _ = (g * a') ^ 2 * w := by rw [ha']
        _ = g ^ 2 * (a' ^ 2 * w) := by ring
    have hu : IsUnit a' := hcop.pow_right.isUnit_of_dvd' dvd_rfl ((dvd_pow_self a' (by norm_num)).trans hd2)
    obtain ⟨u, hu'⟩ := hu
    refine ⟨(u⁻¹ : K[X]ˣ) * b', ?_⟩
    calc b = g * b' := hb'
      _ = g * (↑u * ↑u⁻¹) * b' := by rw [Units.mul_inv, mul_one]
      _ = (g * ↑u) * (↑u⁻¹ * b') := by ring
      _ = a * (↑u⁻¹ * b') := by rw [hu', ← ha']

lemma syzygy_res_factor_of_inj {K : Type*} [Field K] [CharP K 2]
    (ι : Fld[X] →+* K) (hι : Function.Injective ι)
    (P0 P1 P2 C0 C1 C2 B0 B1 B2 p c b M21 M20 M10 : Fld[X])
    (hp : p ≠ 0) (hg2 : C2.comp (X ^ 2) + X * B2.comp (X ^ 2) ≠ 0)
    (hsyz0 : p * P0 + c * C0 + b * B0 = 0)
    (hsyz1 : p * P1 + c * C1 + b * B1 = 0)
    (hsyz2 : p * P2 + c * C2 + b * B2 = 0)
    (hM21 : p * M21 = C2 * B1 + C1 * B2)
    (hM20 : p * M20 = C2 * B0 + C0 * B2)
    (hM10 : p * M10 = C1 * B0 + C0 * B1) :
    let g0 := C0.comp (X ^ 2) + X * B0.comp (X ^ 2)
    let g1 := C1.comp (X ^ 2) + X * B1.comp (X ^ 2)
    let g2 := C2.comp (X ^ 2) + X * B2.comp (X ^ 2)
    let R := b.comp (X ^ 2) + X * c.comp (X ^ 2)
    let f0 : BiPoly Fld :=
      (C (P0.comp (X ^ 2)) + C (P1.comp (X ^ 2)) * X + C (P2.comp (X ^ 2)) * X ^ 2).comp (X ^ 2) +
      X * (C (B0.comp (X ^ 2)) + C (B1.comp (X ^ 2)) * X + C (B2.comp (X ^ 2)) * X ^ 2).comp (X ^ 2)
    let f1 : BiPoly Fld := (C g0 + C g1 * X + C g2 * X ^ 2).comp (X ^ 2)
    Polynomial.resultant f0 f1 5 4 =
      (p.comp (X ^ 2) ^ 4 * g0 + p.comp (X ^ 2) ^ 2 * R ^ 2 * g1 + R ^ 4 * g2) *
      ((M20 ^ 2 + M21 * M10).comp (X ^ 2)) ^ 2 := by
  intro g0 g1 g2 R f0 f1
  apply hι
  rw [← Polynomial.resultant_map_map]
  have hp_ne : ι (p.comp (X ^ 2)) ≠ 0 := fun h0 =>
    hp ((comp_X_sq_eq_zero_iff p).mp (hι (by rw [map_zero]; exact h0)))
  have hg2_ne : ι (C2.comp (X ^ 2)) + ι X * ι (B2.comp (X ^ 2)) ≠ 0 := by
    intro h0; apply hg2; apply hι
    rw [map_add, map_mul, map_zero]; exact h0
  have hsyz_lift : ∀ Pj Cj Bj : Fld[X], p * Pj + c * Cj + b * Bj = 0 →
      ι (p.comp (X ^ 2)) * ι (Pj.comp (X ^ 2)) + ι (c.comp (X ^ 2)) * ι (Cj.comp (X ^ 2)) +
      ι (b.comp (X ^ 2)) * ι (Bj.comp (X ^ 2)) = 0 := fun Pj Cj Bj h => by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, ← mul_comp, ← mul_comp, ← mul_comp,
      ← add_comp, ← add_comp, h, zero_comp, map_zero]
  have hM_lift : ∀ Ca Ba Cb Bb M : Fld[X], p * M = Ca * Bb + Cb * Ba →
      ι (p.comp (X ^ 2)) * ι (M.comp (X ^ 2)) =
      ι (Ca.comp (X ^ 2)) * ι (Bb.comp (X ^ 2)) + ι (Cb.comp (X ^ 2)) * ι (Ba.comp (X ^ 2)) := fun Ca Ba Cb Bb M hM => by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← mul_comp, ← mul_comp, ← mul_comp, ← add_comp, hM]
  have hid := char2_resultant_5_4_syzygy_factor
    (ι (P0.comp (X ^ 2))) (ι (P1.comp (X ^ 2))) (ι (P2.comp (X ^ 2)))
    (ι (C0.comp (X ^ 2))) (ι (C1.comp (X ^ 2))) (ι (C2.comp (X ^ 2)))
    (ι (B0.comp (X ^ 2))) (ι (B1.comp (X ^ 2))) (ι (B2.comp (X ^ 2)))
    (ι (p.comp (X ^ 2))) (ι (c.comp (X ^ 2))) (ι (b.comp (X ^ 2))) (ι X)
    (ι (M21.comp (X ^ 2))) (ι (M20.comp (X ^ 2))) (ι (M10.comp (X ^ 2)))
    hp_ne hg2_ne
    (hsyz_lift P0 C0 B0 hsyz0) (hsyz_lift P1 C1 B1 hsyz1) (hsyz_lift P2 C2 B2 hsyz2)
    (hM_lift C2 B2 C1 B1 M21 hM21) (hM_lift C2 B2 C0 B0 M20 hM20) (hM_lift C1 B1 C0 B0 M10 hM10)
  have hf0m : f0.map ι =
      (C (ι (P0.comp (X ^ 2))) + C (ι (P1.comp (X ^ 2))) * X + C (ι (P2.comp (X ^ 2))) * X ^ 2).comp (X ^ 2) +
      X * (C (ι (B0.comp (X ^ 2))) + C (ι (B1.comp (X ^ 2))) * X + C (ι (B2.comp (X ^ 2))) * X ^ 2).comp (X ^ 2) := by
    dsimp only [f0]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
  have hf1m : f1.map ι =
      (C (ι (C0.comp (X ^ 2)) + ι X * ι (B0.comp (X ^ 2))) +
       C (ι (C1.comp (X ^ 2)) + ι X * ι (B1.comp (X ^ 2))) * X +
       C (ι (C2.comp (X ^ 2)) + ι X * ι (B2.comp (X ^ 2))) * X ^ 2).comp (X ^ 2) := by
    dsimp only [f1, g0, g1, g2]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, map_add, map_mul]
  rw [hf0m, hf1m, hid]
  simp only [g0, g1, g2, R, add_comp, mul_comp, pow_comp, map_add, map_mul, map_pow]

lemma shifted_minor_identities_ring {R : Type*} [CommRing R] [CharP R 2]
    (p c b x y y2 y4 P0 P1 P2 C0 C1 C2 B0 B1 B2 M21 M20 M10 : R)
    (hp21 : p * M21 = C2 * B1 + C1 * B2) (hc21 : c * M21 = P2 * B1 + P1 * B2) (hb21 : b * M21 = P2 * C1 + P1 * C2)
    (hp20 : p * M20 = C2 * B0 + C0 * B2) (hc20 : c * M20 = P2 * B0 + P0 * B2) (hb20 : b * M20 = P2 * C0 + P0 * C2)
    (hp10 : p * M10 = C1 * B0 + C0 * B1) (hc10 : c * M10 = P1 * B0 + P0 * B1) (hb10 : b * M10 = P1 * C0 + P0 * C1) :
    let Bsh0 := B0 + y2 * B1 + y4 * B2
    let A0sh0 := P0 + y2 * P1 + y4 * P2 + y * Bsh0
    let A0sh1 := P1 + y * B1
    let A0sh2 := P2 + y * B2
    let A1sh0 := C0 + y2 * C1 + y4 * C2 + x * Bsh0
    let A1sh1 := C1 + x * B1
    let A1sh2 := C2 + x * B2
    let Ush := b + x * c + y * p
    let M20sh := M20 + y2 * M21
    let M10sh := M10 + y4 * M21
    (p * M21 = A1sh2 * B1 + A1sh1 * B2 ∧
     c * M21 = A0sh2 * B1 + A0sh1 * B2 ∧
     Ush * M21 = A0sh2 * A1sh1 + A0sh1 * A1sh2) ∧
    (p * M20sh = A1sh2 * Bsh0 + A1sh0 * B2 ∧
     c * M20sh = A0sh2 * Bsh0 + A0sh0 * B2 ∧
     Ush * M20sh = A0sh2 * A1sh0 + A0sh0 * A1sh2) ∧
    (p * M10sh = A1sh1 * Bsh0 + A1sh0 * B1 ∧
     c * M10sh = A0sh1 * Bsh0 + A0sh0 * B1 ∧
     Ush * M10sh = A0sh1 * A1sh0 + A0sh0 * A1sh1) := by
  intro Bsh0 A0sh0 A0sh1 A0sh2 A1sh0 A1sh1 A1sh2 Ush M20sh M10sh
  have h2z : ∀ f : R, f + f = 0 := CharTwo.add_self_eq_zero
  dsimp only [Bsh0, A0sh0, A0sh1, A0sh2, A1sh0, A1sh1, A1sh2, Ush, M20sh, M10sh]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · linear_combination hp21 - h2z (x * B2 * B1)
  · linear_combination hc21 - h2z (y * B2 * B1)
  · linear_combination hb21 + x * hc21 + y * hp21 - h2z (x * y * B2 * B1)
  · linear_combination hp20 + y2 * hp21 - h2z (y4 * C2 * B2) - h2z (x * B2 * (B0 + y2 * B1 + y4 * B2))
  · linear_combination hc20 + y2 * hc21 - h2z (y4 * P2 * B2) - h2z (y * B2 * (B0 + y2 * B1 + y4 * B2))
  · linear_combination hb20 + x * hc20 + y * hp20 + y2 * (hb21 + x * hc21 + y * hp21) -
      h2z (y4 * P2 * C2) - h2z (x * y4 * P2 * B2) - h2z (y * y4 * C2 * B2) -
      h2z (x * y * B2 * (B0 + y2 * B1 + y4 * B2))
  · have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
    linear_combination hp10 + y4 * hp21 -
      (y2 * C1 * B1 + x * B1 * (B0 + y2 * B1 + y4 * B2)) * h2
  · have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
    linear_combination hc10 + y4 * hc21 -
      (y2 * P1 * B1 + y * B1 * (B0 + y2 * B1 + y4 * B2)) * h2
  · have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
    linear_combination hb10 + x * hc10 + y * hp10 +
      y4 * (hb21 + x * hc21 + y * hp21) -
      (y2 * P1 * C1 + x * y2 * P1 * B1 + y * y2 * C1 * B1 +
        x * y * B1 * (B0 + y2 * B1 + y4 * B2)) * h2

/-! ### Part 4: `ker(D)` `(d₁ = 4, d₀ ≤ 5)` Data Structure (`KerD45Data`) & Universal Bounds -/


end B6401Table4Common
end ProximityPrize.SubmissionBinaryLower
