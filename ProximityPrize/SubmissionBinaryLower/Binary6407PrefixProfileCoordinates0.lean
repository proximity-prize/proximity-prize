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

namespace B6407Table4Common
namespace KerD45Data
variable (D : KerD45Data)
theorem table4_det_sat_fullFits (hdet : D.detM ≠ 0)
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
      x ⟨4, by decide⟩ = (D.nt : ℚ) / (N : ℚ) ∧
        x ⟨5, by decide⟩ = (D.a0 : ℚ) / (N : ℚ) ∧ x ⟨6, by decide⟩ = (D.a1 : ℚ) / (N : ℚ) ∧ x ⟨7, by decide⟩ = (D.a2 : ℚ) / (N : ℚ) ∧ x ⟨8, by decide⟩ = (D.a3 : ℚ) / (N : ℚ) ∧ x ⟨9, by decide⟩ = (D.W_F : ℚ) / (wY : ℚ) ∧
      (∀ r ∈ rows.1.toList, RowValid (t4aNumVars .det) r ∧ RowSatLe x r) ∧
      (∀ r ∈ rows.2.toList, RowValid (t4aNumVars .det) r ∧ RowSatEq x r) := by
  let x := D.detCoordinates6407
  refine ⟨x, fun j => by dsimp only [x,detCoordinates6407,rawDetCoordinates]; split <;> positivity, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  dsimp only [t4aNumVars]
  have hBV := baseT4Rows_valid (nv := 10) (ic := 9) (by omega) (by omega)
    cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen hcLoD hcHiD hloGD hhiGD
  have hBS := D.baseT4Rows_sat (nv := 10) (ic := 9) (by omega) (by omega)
    cLoNum cLoDen cHiNum cHiDen loGNum loGDen hiGNum hiGDen hcLoD hcHiD hloGD hhiGD x
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcLo hcHi hloG hhiG
  have hc_nn : (0 : ℚ) ≤ (D.W_F : ℚ) / (wY : ℚ) := by positivity
  have hN_eq : (N : ℚ) = 2 * (wY : ℚ) + 2 := by exact_mod_cast two_mul_wY_add_two.symm
  constructor
  · intro r hr
    simp only [buildT4ARows, t4aNumVars, t4aStaticRows, List.toList_toArray, List.mem_append] at hr
    rcases hr with hr | hr
    · exact ⟨hBV.1 r hr, hBS.1 r hr⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · refine ⟨rowValid_mkStat _ _ _ (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> omega), ?_⟩
        exact D.detResRow6407
      · refine ⟨rowValid_mkStat _ _ _ (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> omega), ?_⟩
        exact D.detDegreeRow6407 hdet
  · intro r hr
    simp only [buildT4ARows, t4aNumVars, t4aStaticRows, List.toList_toArray, List.append_nil] at hr
    exact ⟨hBV.2 r hr, hBS.2 r hr⟩
theorem table4_p0Zero_sat_fullFits {c b : Fld[X]}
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
      x ⟨4, by decide⟩ = (D.nt : ℚ) / (N : ℚ) ∧
        x ⟨5, by decide⟩ = (D.a0 : ℚ) / (N : ℚ) ∧ x ⟨6, by decide⟩ = (D.a1 : ℚ) / (N : ℚ) ∧ x ⟨7, by decide⟩ = (D.a2 : ℚ) / (N : ℚ) ∧ x ⟨8, by decide⟩ = (D.a3 : ℚ) / (N : ℚ) ∧ x ⟨9, by decide⟩ = (D.W_F : ℚ) / (wY : ℚ) ∧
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
        simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
        unfold a1 a2 a3; ring
      rw [hrew]; apply Finset.sum_le_sum; intro i _; split_ifs <;> omega
    exact hsum.trans ((sum_ord_le_natDegree_of_dvd D.Az BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
      ((R * S) ^ 2) hRS_ne _ hdvd_even).trans hRS_deg)
  -- Assemble x : Fin 10 → ℚ and prove buildT4ARows .p0Zero satisfaction!
  let x := D.detCoordinates6407
  refine ⟨x, fun j => by dsimp only [x,detCoordinates6407,rawDetCoordinates]; split <;> positivity, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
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
        exact D.detResRow6407
      · refine ⟨rowValid_mkStat _ _ _ (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> omega), ?_⟩
        exact pZeroRow6407Numeric D.n0 D.n1 D.n2 D.n3 D.nt D.a0 D.a1 D.a2 D.a3 D.W_F D.hWF_lo h2a_le
  · intro r hr
    simp only [buildT4ARows, t4aNumVars, t4aStaticRows, List.toList_toArray, List.append_nil] at hr
    exact ⟨hBV.2 r hr, hBS.2 r hr⟩

end KerD45Data
end B6407Table4Common
end ProximityPrize.SubmissionBinaryLower
