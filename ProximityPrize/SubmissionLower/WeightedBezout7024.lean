import ProximityPrize.SubmissionLower.FloorBeforeFrob7000

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Four-Cap Mode-1 Two-Donor Decoupled Cascade (`CascadePair7014.lean`)

Upgrades the two-donor decoupled cascade pair theorem `(26.C)` to KoalaBear `70.49` bits
(`T = 178953`, `H = 35309`, `391 ≤ M.overhead ≤ 4164`), using:

1. Four-cap intersection combinatorics (`Koala7014.Bezout4Cap`: `Cap4`, `Class4`, `Chamber4`,
   `env4`, `M4`, `I4`, `mixedDeg4`, `curveDeg4`, `deg4Cap`, `HasCap4`) and 5-coordinate axis
   decomposition (`eAxis : Fin 5 → Class4`, `coord5 : Class4 → Fin 5 → ℕ`).
2. Mode 1 isolated-jet curve multiplier (`Koala7014.IsolatedJet22J`: `lamMode1`, `Kcost1`,
   `IsolatedCurve22J_7014`, `IsolatedJet22JSpec7014`).
3. Both pure-`Nat` axis rates (`pairRatesNat : Fin 5 → ℕ`) and ceiling-rounded bilinear
   Stage-1 reverse-assignment matrix (`pairMatInt : Fin 5 → Fin 5 → ℤ`, supporting the
   negative diagonal entries via `Int.ediv` ceiling).
4. Unconditional `sum_surfs_mixedDeg4_le_I4` via the `P2 ^ N` multiplicity-scaling limit
   (requiring zero `u_y ≥ 1` or `CoversCoords4` assumption on `(x, y, E0, E1)`), 5-ray
   `curveDeg4_decomp` and `curveDeg4_envelope_26C` over `{U, Y0, Z0, J0, K0}`, and the main
   pair bounds `cascade_pair_bound_Q`, `cascade_pair_bound`, and `cascade_pair_bound_mat`.
-/

namespace Koala7014.CascadePair

open Polynomial MvPolynomial Finset
open K1 (I K)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues)
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent)
open K1_13_6_2_4_1 (Grade)
open Low48BentCycle (Family diagonalExponents mixedDegree gradedIdeal diagonalIdeal
  gradedIdeal_homogeneous diagonal_hilbert)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7014.IsolatedJet22J (T7014 H7014 n7014 b7014 lamMode1 Kcost1
  IsolatedCurve22J_7014 IsolatedJet22JSpec7014)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 addCap4 scaleCap4 addClass4 scaleClass4
  zeroCap4 unitCap4 zeroClass4 unitClass4 UClass4 J0Class4 Y0Class4 ray1 ray2 ray3 ray4
  leCap4 leClass4 maxCap4 maxClass4 env4 J4 M4 M4Z cap4Z I4
  chamber4_zero chamber4_unit chamber4_U chamber4_J0 chamber4_Y0
  chamber4_ray1 chamber4_ray2 chamber4_ray3 chamber4_ray4
  chamber4_add chamber4_scale chamber4_max chamber4_env4 env4_ge
  leCap4_refl leCap4_trans leClass4_refl leClass4_trans
  leClass4_max_left leClass4_max_right M4_diag M4_symm12 M4_symm23 M4_add_left M4_scale_left
  M4Z_axis_nonneg M4_nonneg M4_mono_right M4_mono J4_nonneg J4_mono I4_nonneg I4_symm01 I4_symm12
  I4_symm23 I4_add_left I4_scale_left I4_mono_left I4_mono
  Support4Cap5 family4 family4_castSucc family4_last zero_mem_family4
  CoversCoords4 coversCoords4_of_unit mixedDeg4 HasCap4 hasCap4_mono hasCap4_pow
  sumClass4 chamber4_sumClass4 mixedDeg4_bot_eq_I4 mixedDeg4_nonneg
  properCut4_poly4 cycleComparison4_poly4 divisorBound4_poly4
  mixedDeg4_pointKer4 curveDeg4 mixedDeg4_curve_eq_curveDeg4
  curveDeg4_add curveDeg4_zero curveDeg4_scale curveDeg4_mono deg4Cap_eq_curveDeg4)
open Koala7000.Bezout3Cap (ext5 LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le dimLE4_after_section
  one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7000.StaticDiff (T7000 n7000 b7000 Cstat csConst cpConst Cstat_le_cpConst
  jetPoint_injOn mixedDeg4_comp_equiv
  vertical_prime_count constY_prime_count dimLE4_iff_hilbert_le natDegree_ext5_principalCut
  one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ
  one_le_mixedDeg4_J0J0_of_vertical_surf zCoeff IsProductZ product_1D_surface_count
  algY_surface_count)
open Koala7000.FloorBeforeFrob (Poly3 Poly5 Z0Class4 K0Class4 chamber4_Z0 chamber4_K0
  emb34 hasseZ4 hasseZ5 hasseDeriv_C_mul_poly5 specFrob swapZVConj hasseDeriv_swapZVConj
  aeval_jetPoint_specFrob_swapZVConj IsResidualSurf IsTypeI select_typeI_typeII
  not_dimLE4_zero_of_domZ isolatedCurve22J_of_minimalPrime exists_combined_H0_cut
  surface_proper_cut FiveSliceData exists_five_slice_data CurveFull CurveGood
  hasCap4_specFrob surface_cycle_mult_gen surface_25V_exc_gen surface_26F_good_gen
  curve_nonfull_count)
open scoped Polynomial BigOperators Pointwise

noncomputable local instance : CommRing Poly4 := inferInstance

/-! ### Section 1: Computable 4-Cap Mode-1 Pair Rates and Stage-1 Bilinear Matrix -/

/-- Exact integer ceiling division `⌈a / d⌉` for `a : ℤ` and `d : ℕ` (`0 < d`), valid for both
nonnegative and negative numerators via Euclidean division `Int.ediv`. -/
def ceilDivInt (a : ℤ) (d : ℕ) : ℤ :=
  (a + (d : ℤ) - 1) / (d : ℤ)

lemma div_le_ceilDivInt (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (a : ℚ) / (d : ℚ) ≤ (ceilDivInt a d : ℚ) := by
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdQ]
  have h1 := Int.emod_add_mul_ediv (a + (d : ℤ) - 1) (d : ℤ)
  have h2 := Int.emod_lt_of_pos (a + (d : ℤ) - 1) hdZ
  have hZ : a ≤ ceilDivInt a d * (d : ℤ) := by
    unfold ceilDivInt; linarith
  exact_mod_cast hZ

/-- The five ordinary coordinate-axis classes `e_d, e_t, e_u, e_w, e_a`. -/
def eAxis : Fin 5 → Class4 :=
  ![((1, 0, 0, 0), 0), ((0, 1, 0, 0), 0), ((0, 0, 1, 0), 0), ((0, 0, 0, 1), 0), ((0, 0, 0, 0), 1)]

/-- Extract the 5 ordinary coordinates `(d, t, u, w, a)` of a `Class4`. -/
def coord5 (c : Class4) : Fin 5 → ℕ :=
  ![c.1.1, c.1.2.1, c.1.2.2.1, c.1.2.2.2, c.2]

theorem I4_decomp_left (x y c3 c4 : Class4) :
    I4 x y c3 c4 =
      (x.1.1 : ℤ) * I4 (eAxis 0) y c3 c4 +
      (x.1.2.1 : ℤ) * I4 (eAxis 1) y c3 c4 +
      (x.1.2.2.1 : ℤ) * I4 (eAxis 2) y c3 c4 +
      (x.1.2.2.2 : ℤ) * I4 (eAxis 3) y c3 c4 +
      (x.2 : ℤ) * I4 (eAxis 4) y c3 c4 := by
  unfold I4 M4 M4Z cap4Z eAxis
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem I4_decomp_bilinear (x y c3 c4 : Class4) :
    I4 x y c3 c4 =
      ∑ i : Fin 5, ∑ j : Fin 5,
        (coord5 x i : ℤ) * (coord5 y j : ℤ) * I4 (eAxis i) (eAxis j) c3 c4 := by
  rw [Fin.sum_univ_five]
  simp_rw [Fin.sum_univ_five]
  unfold coord5 I4 M4 M4Z cap4Z eAxis
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem I4_axis_nonneg (i : Fin 5) {y c3 c4 : Class4}
    (hy : Chamber4 y.1) (h3 : Chamber4 c3.1) (h4 : Chamber4 c4.1) :
    0 ≤ I4 (eAxis i) y c3 c4 := by
  have h01 := M4Z_axis_nonneg hy h3
  have h02 := M4Z_axis_nonneg hy h4
  have h12 := M4Z_axis_nonneg h3 h4
  have hm := M4_nonneg hy h3 h4
  have hsym : ∀ a b e : ℤ × ℤ × ℤ × ℤ, M4Z e a b = M4Z a b e := fun a b e => by unfold M4Z; ring
  fin_cases i
  · change 0 ≤ I4 ((1, 0, 0, 0), 0) y c3 c4
    unfold I4 M4
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hA : M4Z (cap4Z (1, 0, 0, 0)) (cap4Z c3.1) (cap4Z c4.1) = M4Z (cap4Z c3.1) (cap4Z c4.1) (1, 0, 0, 0) :=
      hsym _ _ _
    have hB : M4Z (cap4Z (1, 0, 0, 0)) (cap4Z y.1) (cap4Z c4.1) = M4Z (cap4Z y.1) (cap4Z c4.1) (1, 0, 0, 0) :=
      hsym _ _ _
    have hC : M4Z (cap4Z (1, 0, 0, 0)) (cap4Z y.1) (cap4Z c3.1) = M4Z (cap4Z y.1) (cap4Z c3.1) (1, 0, 0, 0) :=
      hsym _ _ _
    rw [hA, hB, hC]; have := h12.1; have := h02.1; have := h01.1; positivity
  · change 0 ≤ I4 ((0, 1, 0, 0), 0) y c3 c4
    unfold I4 M4
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hA : M4Z (cap4Z (0, 1, 0, 0)) (cap4Z c3.1) (cap4Z c4.1) = M4Z (cap4Z c3.1) (cap4Z c4.1) (0, 1, 0, 0) :=
      hsym _ _ _
    have hB : M4Z (cap4Z (0, 1, 0, 0)) (cap4Z y.1) (cap4Z c4.1) = M4Z (cap4Z y.1) (cap4Z c4.1) (0, 1, 0, 0) :=
      hsym _ _ _
    have hC : M4Z (cap4Z (0, 1, 0, 0)) (cap4Z y.1) (cap4Z c3.1) = M4Z (cap4Z y.1) (cap4Z c3.1) (0, 1, 0, 0) :=
      hsym _ _ _
    rw [hA, hB, hC]; have := h12.2.1; have := h02.2.1; have := h01.2.1; positivity
  · change 0 ≤ I4 ((0, 0, 1, 0), 0) y c3 c4
    unfold I4 M4
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hA : M4Z (cap4Z (0, 0, 1, 0)) (cap4Z c3.1) (cap4Z c4.1) = M4Z (cap4Z c3.1) (cap4Z c4.1) (0, 0, 1, 0) :=
      hsym _ _ _
    have hB : M4Z (cap4Z (0, 0, 1, 0)) (cap4Z y.1) (cap4Z c4.1) = M4Z (cap4Z y.1) (cap4Z c4.1) (0, 0, 1, 0) :=
      hsym _ _ _
    have hC : M4Z (cap4Z (0, 0, 1, 0)) (cap4Z y.1) (cap4Z c3.1) = M4Z (cap4Z y.1) (cap4Z c3.1) (0, 0, 1, 0) :=
      hsym _ _ _
    rw [hA, hB, hC]; have := h12.2.2.1; have := h02.2.2.1; have := h01.2.2.1; positivity
  · change 0 ≤ I4 ((0, 0, 0, 1), 0) y c3 c4
    unfold I4 M4
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hA : M4Z (cap4Z (0, 0, 0, 1)) (cap4Z c3.1) (cap4Z c4.1) = M4Z (cap4Z c3.1) (cap4Z c4.1) (0, 0, 0, 1) :=
      hsym _ _ _
    have hB : M4Z (cap4Z (0, 0, 0, 1)) (cap4Z y.1) (cap4Z c4.1) = M4Z (cap4Z y.1) (cap4Z c4.1) (0, 0, 0, 1) :=
      hsym _ _ _
    have hC : M4Z (cap4Z (0, 0, 0, 1)) (cap4Z y.1) (cap4Z c3.1) = M4Z (cap4Z y.1) (cap4Z c3.1) (0, 0, 0, 1) :=
      hsym _ _ _
    rw [hA, hB, hC]; have := h12.2.2.2; have := h02.2.2.2; have := h01.2.2.2; positivity
  · change 0 ≤ I4 ((0, 0, 0, 0), 1) y c3 c4
    unfold I4 M4
    simp only [Nat.cast_one, one_mul]
    have h0a : M4Z (cap4Z (0, 0, 0, 0)) (cap4Z c3.1) (cap4Z c4.1) = 0 := by unfold M4Z cap4Z; ring
    have h0b : M4Z (cap4Z (0, 0, 0, 0)) (cap4Z y.1) (cap4Z c4.1) = 0 := by unfold M4Z cap4Z; ring
    have h0c : M4Z (cap4Z (0, 0, 0, 0)) (cap4Z y.1) (cap4Z c3.1) = 0 := by unfold M4Z cap4Z; ring
    rw [h0a, h0b, h0c]; simp [M4] at hm ⊢; exact hm

/-- Isolated-jet 4-cap envelope `L_0 = env4(p + q + C_0 - (3, 2, 1, 3))`. -/
def pairL0 (p q C0 : Cap4) : Cap4 :=
  env4 ((p.1 + q.1 + C0.1 : ℤ) - 3)
       ((p.2.1 + q.2.1 + C0.2.1 : ℤ) - 2)
       ((p.2.2.1 + q.2.2.1 + C0.2.2.1 : ℤ) - 1)
       ((p.2.2.2 + q.2.2.2 + C0.2.2.2 : ℤ) - 3)

/-- Envelope class `D = max(r_0 * a_1, A_1)` in ordinary 4-cap coordinates. -/
-- The second surface cut can have larger degree in the original seed.
-- Its Frobenius degree is controlled separately by B1.
def pairDcl (C0 : Cap4) (B0 g0 : ℕ) (C1 : Cap4) (B1 : ℕ) : Class4 :=
  let r0 := g0 + 1
  (maxCap4 (scaleCap4 r0 C0) C1, max (r0 * (B0 + (B0 - 1) * p7000)) (25000 + B1 * p7000))

/-- Clipped residual 4-cap envelope `N = env4(K * L_0 - 10000 * D_jet)`. -/
def pairN (k : ℕ) (p q C0 : Cap4) (B0 g0 : ℕ) (C1 : Cap4) (B1 : ℕ) : Cap4 :=
  let L0 := pairL0 p q C0
  let K := Kcost1 T7014 k L0
  let Djet := (pairDcl C0 B0 g0 C1 B1).1
  env4 ((K : ℤ) * L0.1 - 10000 * Djet.1)
       ((K : ℤ) * L0.2.1 - 10000 * Djet.2.1)
       ((K : ℤ) * L0.2.2.1 - 10000 * Djet.2.2.1)
       ((K : ℤ) * L0.2.2.2 - 10000 * Djet.2.2.2)

/-- Numerator of `r_1 * A_1^hat`: `(C_1, B_1 + floor(B_1 / r_1) * r_1 * p7000)`. -/
def pairA1hat (C1 : Cap4) (B1 g1 : ℕ) : Class4 :=
  let r1 := g1 + 1
  (C1, 25000 + (B1 / r1) * r1 * p7000)

/-- Exact computable guard predicate for a 4-cap Mode-1 pair step with comparison caps `(xbar, ybar)`. -/
def pairGuardsBool (k : ℕ) (xbar ybar : Class4) (C0 : Cap4) (B0 g0 : ℕ) (C1 : Cap4) (B1 g1 : ℕ) : Bool :=
  let L0 := pairL0 xbar.1 ybar.1 C0
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, 25000)
  decide (1 ≤ g0) &&
  decide (1 ≤ g1) &&
  decide (1 ≤ B0) &&
  decide (B0 < p7000) &&
  decide (1 ≤ B1) &&
  decide (B1 < p7000) &&
  decide (1 ≤ xbar.1.2.2.1) &&
  decide (xbar.1.1 < p7000) &&
  decide (1 ≤ L0.1) &&
  decide (1000 * lamMode1 T7014 k L0 < 129 * p7000) &&
  decide (M4 xbar.1 ybar.1 ray4 < (p7000 : ℤ)) &&
  decide (I4 xbar ybar Y0Class4 J0Class4 < (p7000 : ℤ)) &&
  decide (M4 xbar.1 ybar.1 C0 < (p7000 : ℤ)) &&
  decide (I4 xbar ybar R0 Y0Class4 < (p7000 : ℤ)) &&
  decide (I4 xbar ybar R1 Y0Class4 < (p7000 : ℤ))

/-- Pure-`Nat` ceiling-safe ordinary-basis rates `(r_d, r_t, r_u, r_w, r_a)` at comparison cap `ybar`. -/
def pairRatesNat (k : ℕ) (xbar ybar : Class4) (C0 : Cap4) (B0 g0 : ℕ) (C1 : Cap4) (B1 g1 : ℕ) : Fin 5 → ℕ :=
  let r0 := g0 + 1
  let r1 := g1 + 1
  let L0 := pairL0 xbar.1 ybar.1 C0
  let K := Kcost1 T7014 k L0
  let A0 : Class4 := (C0, B0 * (p7000 + 1))
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, 25000)
  let Dcl := pairDcl C0 B0 g0 C1 B1
  let N := pairN k xbar.1 ybar.1 C0 B0 g0 C1 B1
  let A1hat := pairA1hat C1 B1 g1
  let b0n := max g0 (2 * B0 - 2)
  let b1n := max g1 (2 * B1 - 2) + 12*g1
  let den := r0 * r1 * g0 * g1 * 10000
  fun i =>
    let z := eAxis i
    let off := (I4 z ybar J0Class4 J0Class4 + I4 z ybar J0Class4 Y0Class4 +
      (p7000 : ℤ) * I4 z ybar J0Class4 UClass4 + (Cstat k : ℤ) * I4 z ybar UClass4 (xbar.1, 0) +
      I4 z ybar A0 J0Class4 + I4 z ybar A0 UClass4).toNat
    let num := (I4 z ybar A0 Dcl).toNat * (r1 * g0 * g1 * 10000) +
      (I4 z ybar A1hat (N, 0)).toNat * (r0 * g0 * g1) +
      ((b0n * g1 * (I4 z ybar R0 (L0, 0)).toNat + b1n * g0 * (I4 z ybar R1 (L0, 0)).toNat) * K) * (r0 * r1)
    off + (num + den - 1) / den

/-- Ceiling-rounded 5×5 bilinear Stage-1 matrix `⌈A_{ij}⌉ : ℤ` (holding comparison caps fixed at
`(xbar, ybar)`, permitting negative diagonal entries for `i = j ∈ {1, 2, 3}`). -/
def pairMatInt (k : ℕ) (xbar ybar : Class4) (C0 : Cap4) (B0 g0 : ℕ) (C1 : Cap4) (B1 g1 : ℕ) :
    Fin 5 → Fin 5 → ℤ :=
  let r0 := g0 + 1
  let r1 := g1 + 1
  let L0 := pairL0 xbar.1 ybar.1 C0
  let K := Kcost1 T7014 k L0
  let A0 : Class4 := (C0, B0 * (p7000 + 1))
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, 25000)
  let Dcl := pairDcl C0 B0 g0 C1 B1
  let N := pairN k xbar.1 ybar.1 C0 B0 g0 C1 B1
  let A1hat := pairA1hat C1 B1 g1
  let b0n := max g0 (2 * B0 - 2)
  let b1n := max g1 (2 * B1 - 2) + 12*g1
  let den := r0 * r1 * g0 * g1 * 10000
  fun i j =>
    let xi := eAxis i
    let yj := eAxis j
    let off : ℤ := I4 xi yj J0Class4 J0Class4 + I4 xi yj J0Class4 Y0Class4 +
      (p7000 : ℤ) * I4 xi yj J0Class4 UClass4 + (Cstat k : ℤ) * I4 xi yj UClass4 (xbar.1, 0) +
      I4 xi yj A0 J0Class4 + I4 xi yj A0 UClass4
    let num : ℤ := I4 xi yj A0 Dcl * ((r1 * g0 * g1 * 10000 : ℕ) : ℤ) +
      I4 xi yj A1hat (N, 0) * ((r0 * g0 * g1 : ℕ) : ℤ) +
      (((b0n * g1 : ℕ) : ℤ) * I4 xi yj R0 (L0, 0) + ((b1n * g0 : ℕ) : ℤ) * I4 xi yj R1 (L0, 0)) *
        ((K * r0 * r1 : ℕ) : ℤ)
    off + ceilDivInt num den

/-- Exact rational 4-cap Mode-1 pair cost expression on actual classes `(x, y)` with fixed
comparison caps `(xbar, ybar)`. -/
noncomputable def pairCostQ (k : ℕ) (x y xbar ybar : Class4) (C0 : Cap4) (B0 g0 : ℕ)
    (C1 : Cap4) (B1 g1 : ℕ) : ℚ :=
  let r0 := g0 + 1
  let r1 := g1 + 1
  let L0 := pairL0 xbar.1 ybar.1 C0
  let K := Kcost1 T7014 k L0
  let A0 : Class4 := (C0, B0 * (p7000 + 1))
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, 25000)
  let Dcl := pairDcl C0 B0 g0 C1 B1
  let N := pairN k xbar.1 ybar.1 C0 B0 g0 C1 B1
  let A1hat := pairA1hat C1 B1 g1
  let beta0 : ℚ := max (1 : ℚ) (((2 * B0 : ℚ) - 2) / (g0 : ℚ))
  let beta1 : ℚ := (max (1 : ℚ) (((2 * B1 : ℚ) - 2) / (g1 : ℚ)) + 12)
  (I4 x y J0Class4 J0Class4 : ℚ) + (I4 x y J0Class4 Y0Class4 : ℚ) +
    (p7000 : ℚ) * (I4 x y J0Class4 UClass4 : ℚ) +
    (Cstat k : ℚ) * (I4 x y UClass4 (xbar.1, 0) : ℚ) +
    (I4 x y A0 J0Class4 : ℚ) + (I4 x y A0 UClass4 : ℚ) +
    (I4 x y A0 Dcl : ℚ) / (r0 : ℚ) +
    (I4 x y A1hat (N, 0) : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
    (K : ℚ) / 10000 * (beta0 * (I4 x y R0 (L0, 0) : ℚ) + beta1 * (I4 x y R1 (L0, 0) : ℚ))

private lemma beta_eq_div {B g : ℕ} (hg : 1 ≤ g) (hB : 1 ≤ B) :
    max (1 : ℚ) (((2 * B : ℚ) - 2) / (g : ℚ)) = ((max g (2 * B - 2) : ℕ) : ℚ) / (g : ℚ) := by
  have hgQ : (0 : ℚ) < (g : ℚ) := by exact_mod_cast hg
  rcases le_total g (2 * B - 2) with hle | hle
  · rw [max_eq_right hle, max_eq_right]
    · push_cast [show 2 ≤ 2 * B by omega]; ring
    · rw [le_div_iff₀ hgQ, one_mul]
      have : (g : ℚ) ≤ ((2 * B - 2 : ℕ) : ℚ) := by exact_mod_cast hle
      rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
  · rw [max_eq_left hle, div_self hgQ.ne', max_eq_left]
    rw [div_le_iff₀ hgQ, one_mul]
    have : ((2 * B - 2 : ℕ) : ℚ) ≤ (g : ℚ) := by exact_mod_cast hle
    rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith

private lemma plus_beta {B g : ℕ} (hg : 1 ≤ g) (hB : 1 ≤ B) :
    max (1 : ℚ) (((2 * B : ℚ) - 2) / (g : ℚ)) + 12 =
    ((max g (2 * B - 2) + 12*g : ℕ) : ℚ) / (g : ℚ) := by
  have hp : 0 < (g:ℚ) := by exact_mod_cast hg
  rw [beta_eq_div hg hB,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  field_simp


theorem pairCostQ_mono_y {k : ℕ} {x y ybar xbar : Class4} {C0 C1 : Cap4} {B0 g0 B1 g1 : ℕ}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hybar : Chamber4 ybar.1) (hxbar : Chamber4 xbar.1)
    (hC0 : Chamber4 C0) (hC1 : Chamber4 C1) (hle_y : leClass4 y ybar) :
    pairCostQ k x y xbar ybar C0 B0 g0 C1 B1 g1 ≤
      pairCostQ k x ybar xbar ybar C0 B0 g0 C1 B1 g1 := by
  unfold pairCostQ
  dsimp only
  have hL0 : Chamber4 (pairL0 xbar.1 ybar.1 C0) := chamber4_env4 _ _ _ _
  have hDcl : Chamber4 (pairDcl C0 B0 g0 C1 B1).1 := chamber4_max (chamber4_scale hC0 (g0 + 1)) hC1
  have hN : Chamber4 (pairN k xbar.1 ybar.1 C0 B0 g0 C1 B1) := chamber4_env4 _ _ _ _
  have hI : ∀ c3 c4 : Class4, Chamber4 c3.1 → Chamber4 c4.1 →
      (I4 x y c3 c4 : ℚ) ≤ (I4 x ybar c3 c4 : ℚ) := fun c3 c4 h3 h4 => by
    have := I4_mono hx hy hybar h3 h3 h4 (leClass4_refl x) hle_y (leClass4_refl c3) (leClass4_refl c4)
    exact_mod_cast this
  have h1 := hI J0Class4 J0Class4 chamber4_J0 chamber4_J0
  have h2 := hI J0Class4 Y0Class4 chamber4_J0 chamber4_Y0
  have h3 := hI J0Class4 UClass4 chamber4_J0 chamber4_U
  have h4 := hI UClass4 (xbar.1, 0) chamber4_U hxbar
  have h5 := hI (C0, B0 * (p7000 + 1)) J0Class4 hC0 chamber4_J0
  have h6 := hI (C0, B0 * (p7000 + 1)) UClass4 hC0 chamber4_U
  have h7 := hI (C0, B0 * (p7000 + 1)) (pairDcl C0 B0 g0 C1 B1) hC0 hDcl
  have h8 := hI (pairA1hat C1 B1 g1) (pairN k xbar.1 ybar.1 C0 B0 g0 C1 B1, 0) hC1 hN
  have h9 := hI (C0, B0) (pairL0 xbar.1 ybar.1 C0, 0) hC0 hL0
  have h10 := hI (C1, 25000) (pairL0 xbar.1 ybar.1 C0, 0) hC1 hL0
  have hb0_nn : 0 ≤ max (1 : ℚ) (((2 * B0 : ℚ) - 2) / (g0 : ℚ)) := le_trans (by norm_num) (le_max_left _ _)
  have hb1_nn : 0 ≤ (max (1 : ℚ) (((2 * B1 : ℚ) - 2) / (g1 : ℚ)) + 12) := by linarith [le_max_left (1 : ℚ) (((2 * B1 : ℚ) - 2) / (g1 : ℚ))]
  have hK_nn : (0 : ℚ) ≤ (Kcost1 T7014 k (pairL0 xbar.1 ybar.1 C0) : ℚ) / 10000 := by positivity
  have hr0_nn : (0 : ℚ) ≤ ((g0 + 1 : ℕ) : ℚ) := by positivity
  have hr1_nn : (0 : ℚ) ≤ (((g1 + 1) * 10000 : ℕ) : ℚ) := by positivity
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 h2)
    (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)))
    (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))) h5) h6)
    (div_le_div_of_nonneg_right h7 hr0_nn))
    (div_le_div_of_nonneg_right h8 hr1_nn))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h9 hb0_nn)
      (mul_le_mul_of_nonneg_left h10 hb1_nn)) hK_nn)

theorem pairCostQ_le_ratesNat {k : ℕ} {x xbar ybar : Class4} {C0 C1 : Cap4} {B0 g0 B1 g1 : ℕ}
    (hxbar : Chamber4 xbar.1) (hybar : Chamber4 ybar.1) (hC0 : Chamber4 C0) (hC1 : Chamber4 C1)
    (hg0 : 1 ≤ g0) (hg1 : 1 ≤ g1) (hB0 : 1 ≤ B0) (hB1 : 1 ≤ B1) :
    pairCostQ k x ybar xbar ybar C0 B0 g0 C1 B1 g1 ≤
      ∑ i : Fin 5, (pairRatesNat k xbar ybar C0 B0 g0 C1 B1 g1 i : ℚ) * (coord5 x i : ℚ) := by
  let r0 := g0 + 1
  let r1 := g1 + 1
  let L0 := pairL0 xbar.1 ybar.1 C0
  let K := Kcost1 T7014 k L0
  let A0 : Class4 := (C0, B0 * (p7000 + 1))
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, 25000)
  let Dcl := pairDcl C0 B0 g0 C1 B1
  let N := pairN k xbar.1 ybar.1 C0 B0 g0 C1 B1
  let A1hat := pairA1hat C1 B1 g1
  let b0n := max g0 (2 * B0 - 2)
  let b1n := max g1 (2 * B1 - 2) + 12*g1
  let den := r0 * r1 * g0 * g1 * 10000
  have hden_pos : 0 < den := by dsimp only [den, r0, r1]; positivity
  have hL0_ch : Chamber4 L0 := chamber4_env4 _ _ _ _
  have hDcl_ch : Chamber4 Dcl.1 := chamber4_max (chamber4_scale hC0 r0) hC1
  have hN_ch : Chamber4 N := chamber4_env4 _ _ _ _
  have hb0 := beta_eq_div hg0 hB0
  have hb1 := plus_beta hg1 hB1
  have hterm : ∀ i : Fin 5,
      let z := eAxis i
      (I4 z ybar J0Class4 J0Class4 : ℚ) + (I4 z ybar J0Class4 Y0Class4 : ℚ) +
        (p7000 : ℚ) * (I4 z ybar J0Class4 UClass4 : ℚ) +
        (Cstat k : ℚ) * (I4 z ybar UClass4 (xbar.1, 0) : ℚ) +
        (I4 z ybar A0 J0Class4 : ℚ) + (I4 z ybar A0 UClass4 : ℚ) +
        (I4 z ybar A0 Dcl : ℚ) / (r0 : ℚ) +
        (I4 z ybar A1hat (N, 0) : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
        (K : ℚ) / 10000 * ((b0n : ℚ) / (g0 : ℚ) * (I4 z ybar R0 (L0, 0) : ℚ) +
          (b1n : ℚ) / (g1 : ℚ) * (I4 z ybar R1 (L0, 0) : ℚ)) ≤
      (pairRatesNat k xbar ybar C0 B0 g0 C1 B1 g1 i : ℚ) := fun i => by
    let z := eAxis i
    have hnn1 : 0 ≤ I4 z ybar J0Class4 J0Class4 := I4_axis_nonneg i hybar chamber4_J0 chamber4_J0
    have hnn2 : 0 ≤ I4 z ybar J0Class4 Y0Class4 := I4_axis_nonneg i hybar chamber4_J0 chamber4_Y0
    have hnn3 : 0 ≤ I4 z ybar J0Class4 UClass4 := I4_axis_nonneg i hybar chamber4_J0 chamber4_U
    have hnn4 : 0 ≤ I4 z ybar UClass4 (xbar.1, 0) := I4_axis_nonneg i hybar chamber4_U hxbar
    have hnn5 : 0 ≤ I4 z ybar A0 J0Class4 := I4_axis_nonneg i hybar hC0 chamber4_J0
    have hnn6 : 0 ≤ I4 z ybar A0 UClass4 := I4_axis_nonneg i hybar hC0 chamber4_U
    have hnn7 : 0 ≤ I4 z ybar A0 Dcl := I4_axis_nonneg i hybar hC0 hDcl_ch
    have hnn8 : 0 ≤ I4 z ybar A1hat (N, 0) := I4_axis_nonneg i hybar hC1 hN_ch
    have hnn9 : 0 ≤ I4 z ybar R0 (L0, 0) := I4_axis_nonneg i hybar hC0 hL0_ch
    have hnn10 : 0 ≤ I4 z ybar R1 (L0, 0) := I4_axis_nonneg i hybar hC1 hL0_ch
    have hcastZ : ∀ t : ℤ, 0 ≤ t → ((t.toNat : ℕ) : ℚ) = (t : ℚ) := fun t ht => by
      have : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht
      exact_mod_cast this
    have hoff_nn : 0 ≤ I4 z ybar J0Class4 J0Class4 + I4 z ybar J0Class4 Y0Class4 +
        (p7000 : ℤ) * I4 z ybar J0Class4 UClass4 + (Cstat k : ℤ) * I4 z ybar UClass4 (xbar.1, 0) +
        I4 z ybar A0 J0Class4 + I4 z ybar A0 UClass4 := by positivity
    let off := (I4 z ybar J0Class4 J0Class4 + I4 z ybar J0Class4 Y0Class4 +
      (p7000 : ℤ) * I4 z ybar J0Class4 UClass4 + (Cstat k : ℤ) * I4 z ybar UClass4 (xbar.1, 0) +
      I4 z ybar A0 J0Class4 + I4 z ybar A0 UClass4).toNat
    let num := (I4 z ybar A0 Dcl).toNat * (r1 * g0 * g1 * 10000) +
      (I4 z ybar A1hat (N, 0)).toNat * (r0 * g0 * g1) +
      ((b0n * g1 * (I4 z ybar R0 (L0, 0)).toNat + b1n * g0 * (I4 z ybar R1 (L0, 0)).toNat) * K) * (r0 * r1)
    have hoff_eq : (off : ℚ) = (I4 z ybar J0Class4 J0Class4 : ℚ) + (I4 z ybar J0Class4 Y0Class4 : ℚ) +
        (p7000 : ℚ) * (I4 z ybar J0Class4 UClass4 : ℚ) +
        (Cstat k : ℚ) * (I4 z ybar UClass4 (xbar.1, 0) : ℚ) +
        (I4 z ybar A0 J0Class4 : ℚ) + (I4 z ybar A0 UClass4 : ℚ) := by
      dsimp only [off]; rw [hcastZ _ hoff_nn]; push_cast; ring
    have hfrac_eq : (I4 z ybar A0 Dcl : ℚ) / (r0 : ℚ) +
        (I4 z ybar A1hat (N, 0) : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
        (K : ℚ) / 10000 * ((b0n : ℚ) / (g0 : ℚ) * (I4 z ybar R0 (L0, 0) : ℚ) +
          (b1n : ℚ) / (g1 : ℚ) * (I4 z ybar R1 (L0, 0) : ℚ)) = (num : ℚ) / (den : ℚ) := by
      dsimp only [num, den]
      rw [← hcastZ _ hnn7, ← hcastZ _ hnn8, ← hcastZ _ hnn9, ← hcastZ _ hnn10]
      have hr0 : (r0 : ℚ) ≠ 0 := by positivity
      have hr1 : (r1 : ℚ) ≠ 0 := by positivity
      have hg0' : (g0 : ℚ) ≠ 0 := by positivity
      have hg1' : (g1 : ℚ) ≠ 0 := by positivity
      push_cast; field_simp [hr0, hr1, hg0', hg1']
    have hceil : (num : ℚ) / (den : ℚ) ≤ (((num + den - 1) / den : ℕ) : ℚ) := by
      rw [div_le_iff₀ (by exact_mod_cast hden_pos : (0 : ℚ) < (den : ℚ))]
      have hnat : num ≤ ((num + den - 1) / den) * den := by
        have h1 := Nat.div_add_mod (num + den - 1) den
        have h2 := Nat.mod_lt (num + den - 1) hden_pos
        rw [mul_comm] at h1; omega
      exact_mod_cast hnat
    have hr_eq : (pairRatesNat k xbar ybar C0 B0 g0 C1 B1 g1 i : ℚ) =
        (off : ℚ) + (((num + den - 1) / den : ℕ) : ℚ) := by
      change ((off + (num + den - 1) / den : ℕ) : ℚ) = _
      push_cast; rfl
    rw [hr_eq, hoff_eq]
    linarith [hfrac_eq, hceil]
  have hdecomp : pairCostQ k x ybar xbar ybar C0 B0 g0 C1 B1 g1 =
      ∑ i : Fin 5,
        (let z := eAxis i
         (I4 z ybar J0Class4 J0Class4 : ℚ) + (I4 z ybar J0Class4 Y0Class4 : ℚ) +
           (p7000 : ℚ) * (I4 z ybar J0Class4 UClass4 : ℚ) +
           (Cstat k : ℚ) * (I4 z ybar UClass4 (xbar.1, 0) : ℚ) +
           (I4 z ybar A0 J0Class4 : ℚ) + (I4 z ybar A0 UClass4 : ℚ) +
           (I4 z ybar A0 Dcl : ℚ) / (r0 : ℚ) +
           (I4 z ybar A1hat (N, 0) : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
           (K : ℚ) / 10000 * ((b0n : ℚ) / (g0 : ℚ) * (I4 z ybar R0 (L0, 0) : ℚ) +
             (b1n : ℚ) / (g1 : ℚ) * (I4 z ybar R1 (L0, 0) : ℚ))) * (coord5 x i : ℚ) := by
    unfold pairCostQ
    dsimp only
    rw [hb0, hb1, Fin.sum_univ_five]
    simp only [coord5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hI : ∀ c3 c4 : Class4, (I4 x ybar c3 c4 : ℚ) =
        (x.1.1 : ℚ) * (I4 (eAxis 0) ybar c3 c4 : ℚ) +
        (x.1.2.1 : ℚ) * (I4 (eAxis 1) ybar c3 c4 : ℚ) +
        (x.1.2.2.1 : ℚ) * (I4 (eAxis 2) ybar c3 c4 : ℚ) +
        (x.1.2.2.2 : ℚ) * (I4 (eAxis 3) ybar c3 c4 : ℚ) +
        (x.2 : ℚ) * (I4 (eAxis 4) ybar c3 c4 : ℚ) := fun c3 c4 => by
      rw [I4_decomp_left]; push_cast; ring
    rw [hI J0Class4 J0Class4, hI J0Class4 Y0Class4, hI J0Class4 UClass4, hI UClass4 (xbar.1, 0),
      hI A0 J0Class4, hI A0 UClass4, hI A0 Dcl, hI A1hat (N, 0), hI R0 (L0, 0), hI R1 (L0, 0)]
    ring
  rw [hdecomp]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hterm i) (Nat.cast_nonneg _)

/-- Bilinear Stage-1 ceiling bound: for arbitrary actual classes `(x, y)` (with nonnegative
coordinates `coord5`), `pairCostQ k x y xbar ybar ... ≤ ∑ i, (∑ j, pairMatInt ... i j * y_j) * x_i`. -/
theorem pairCostQ_le_matInt {k : ℕ} {x y xbar ybar : Class4} {C0 C1 : Cap4} {B0 g0 B1 g1 : ℕ}
    (hg0 : 1 ≤ g0) (hg1 : 1 ≤ g1) (hB0 : 1 ≤ B0) (hB1 : 1 ≤ B1) :
    pairCostQ k x y xbar ybar C0 B0 g0 C1 B1 g1 ≤
      ∑ i : Fin 5, (∑ j : Fin 5, (pairMatInt k xbar ybar C0 B0 g0 C1 B1 g1 i j : ℚ) * (coord5 y j : ℚ)) *
        (coord5 x i : ℚ) := by
  let r0 := g0 + 1
  let r1 := g1 + 1
  let L0 := pairL0 xbar.1 ybar.1 C0
  let K := Kcost1 T7014 k L0
  let A0 : Class4 := (C0, B0 * (p7000 + 1))
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, 25000)
  let Dcl := pairDcl C0 B0 g0 C1 B1
  let N := pairN k xbar.1 ybar.1 C0 B0 g0 C1 B1
  let A1hat := pairA1hat C1 B1 g1
  let b0n := max g0 (2 * B0 - 2)
  let b1n := max g1 (2 * B1 - 2) + 12*g1
  let den := r0 * r1 * g0 * g1 * 10000
  have hden_pos : 0 < den := by dsimp only [den, r0, r1]; positivity
  have hb0 := beta_eq_div hg0 hB0
  have hb1 := plus_beta hg1 hB1
  let exactEntry (i j : Fin 5) : ℚ :=
    let xi := eAxis i; let yj := eAxis j
    (I4 xi yj J0Class4 J0Class4 : ℚ) + (I4 xi yj J0Class4 Y0Class4 : ℚ) +
      (p7000 : ℚ) * (I4 xi yj J0Class4 UClass4 : ℚ) +
      (Cstat k : ℚ) * (I4 xi yj UClass4 (xbar.1, 0) : ℚ) +
      (I4 xi yj A0 J0Class4 : ℚ) + (I4 xi yj A0 UClass4 : ℚ) +
      (I4 xi yj A0 Dcl : ℚ) / (r0 : ℚ) +
      (I4 xi yj A1hat (N, 0) : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
      (K : ℚ) / 10000 * ((b0n : ℚ) / (g0 : ℚ) * (I4 xi yj R0 (L0, 0) : ℚ) +
        (b1n : ℚ) / (g1 : ℚ) * (I4 xi yj R1 (L0, 0) : ℚ))
  have hentry_le : ∀ i j : Fin 5,
      exactEntry i j ≤ (pairMatInt k xbar ybar C0 B0 g0 C1 B1 g1 i j : ℚ) := fun i j => by
    let xi := eAxis i; let yj := eAxis j
    let off : ℤ := I4 xi yj J0Class4 J0Class4 + I4 xi yj J0Class4 Y0Class4 +
      (p7000 : ℤ) * I4 xi yj J0Class4 UClass4 + (Cstat k : ℤ) * I4 xi yj UClass4 (xbar.1, 0) +
      I4 xi yj A0 J0Class4 + I4 xi yj A0 UClass4
    let num : ℤ := I4 xi yj A0 Dcl * ((r1 * g0 * g1 * 10000 : ℕ) : ℤ) +
      I4 xi yj A1hat (N, 0) * ((r0 * g0 * g1 : ℕ) : ℤ) +
      (((b0n * g1 : ℕ) : ℤ) * I4 xi yj R0 (L0, 0) + ((b1n * g0 : ℕ) : ℤ) * I4 xi yj R1 (L0, 0)) *
        ((K * r0 * r1 : ℕ) : ℤ)
    have hfrac : (I4 xi yj A0 Dcl : ℚ) / (r0 : ℚ) +
        (I4 xi yj A1hat (N, 0) : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
        (K : ℚ) / 10000 * ((b0n : ℚ) / (g0 : ℚ) * (I4 xi yj R0 (L0, 0) : ℚ) +
          (b1n : ℚ) / (g1 : ℚ) * (I4 xi yj R1 (L0, 0) : ℚ)) = (num : ℚ) / (den : ℚ) := by
      have hr0 : (r0 : ℚ) ≠ 0 := by positivity
      have hr1 : (r1 : ℚ) ≠ 0 := by positivity
      have hg0' : (g0 : ℚ) ≠ 0 := by positivity
      have hg1' : (g1 : ℚ) ≠ 0 := by positivity
      dsimp only [num, den]; push_cast; field_simp [hr0, hr1, hg0', hg1']
    have hceil := div_le_ceilDivInt num hden_pos
    have hm_eq : (pairMatInt k xbar ybar C0 B0 g0 C1 B1 g1 i j : ℚ) = (off : ℚ) + (ceilDivInt num den : ℚ) := by
      change ((off + ceilDivInt num den : ℤ) : ℚ) = _; push_cast; rfl
    have he_eq : exactEntry i j = (off : ℚ) + (num : ℚ) / (den : ℚ) := by
      dsimp only [exactEntry, off, xi, yj] at hfrac ⊢; push_cast at hfrac ⊢; linarith
    rw [hm_eq, he_eq]; linarith
  have hdecomp : pairCostQ k x y xbar ybar C0 B0 g0 C1 B1 g1 =
      ∑ i : Fin 5, (∑ j : Fin 5, exactEntry i j * (coord5 y j : ℚ)) * (coord5 x i : ℚ) := by
    have hI : ∀ c3 c4 : Class4, (I4 x y c3 c4 : ℚ) =
        ∑ i : Fin 5, (∑ j : Fin 5, (I4 (eAxis i) (eAxis j) c3 c4 : ℚ) * (coord5 y j : ℚ)) * (coord5 x i : ℚ) := fun c3 c4 => by
      rw [I4_decomp_bilinear]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    unfold pairCostQ
    dsimp only
    rw [hb0, hb1]
    rw [hI J0Class4 J0Class4, hI J0Class4 Y0Class4, hI J0Class4 UClass4, hI UClass4 (xbar.1, 0),
      hI A0 J0Class4, hI A0 UClass4, hI A0 Dcl, hI A1hat (N, 0), hI R0 (L0, 0), hI R1 (L0, 0)]
    simp only [exactEntry, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hdecomp]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hentry_le i j) (Nat.cast_nonneg _)

/-! ### Section 2: 2D Unused-Slot Independence, Unconditional `P2^N` Bound, and 5-Ray Curve Envelope -/

noncomputable section

private lemma finrank_restrictSupport_mono_mod_X4' (I : Ideal Poly4) {S T : Set Exponent}
    [Finite S] [Finite T] (hsub : ∀ m ∈ S, m 4 = 0 → m ∈ T) :
    Module.finrank GeoField
      ((MvPolynomial.restrictSupport GeoField S).map (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap) ≤
    Module.finrank GeoField
      ((MvPolynomial.restrictSupport GeoField T).map (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap) := by
  have hfinT : Module.Finite GeoField (MvPolynomial.restrictSupport GeoField T) :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictSupport GeoField T)
  haveI : Module.Finite GeoField
      ((MvPolynomial.restrictSupport GeoField T).map (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap) :=
    Module.Finite.map _ _
  refine Submodule.finrank_mono ?_
  rintro _ ⟨p, hp, rfl⟩
  let q : GeoJets5 := ∑ m ∈ p.support.filter (fun m => m 4 = 0), MvPolynomial.monomial m (p.coeff m)
  refine ⟨q, ?_, ?_⟩
  · rw [SetLike.mem_coe, MvPolynomial.mem_restrictSupport_iff]
    intro m hm
    have hsup : q.support ⊆ p.support.filter (fun m => m 4 = 0) := by
      intro k hk
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hk
      obtain ⟨k', hk', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
      rw [MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with heq
      · exact heq ▸ hk'
      · exact (hne rfl).elim
    have hms := Finset.mem_filter.mp (hsup hm)
    exact hsub m (((MvPolynomial.mem_restrictSupport_iff GeoField).mp (SetLike.mem_coe.mp hp)) hms.1) hms.2
  · change Ideal.Quotient.mk (ext5 I) q = Ideal.Quotient.mk (ext5 I) p
    symm
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Koala7000.Bezout3Cap.mem_ext5_iff, map_sub]
    have hpq : Koala7000.Bezout3Cap.proj54 p = Koala7000.Bezout3Cap.proj54 q := by
      conv_lhs => rw [← p.support_sum_monomial_coeff]
      rw [map_sum, map_sum, ← Finset.sum_filter_add_sum_filter_not p.support (fun m => m 4 = 0)]
      have hzero : ∑ m ∈ p.support.filter (fun m => ¬m 4 = 0),
          Koala7000.Bezout3Cap.proj54 (MvPolynomial.monomial m (p.coeff m)) = 0 :=
        Finset.sum_eq_zero fun m hm => by
          have hm4 : m 4 ≠ 0 := (Finset.mem_filter.mp hm).2
          rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
          have h4mem : (4 : Fin 5) ∈ m.support := Finsupp.mem_support_iff.mpr hm4
          rw [← Finset.mul_prod_erase _ _ h4mem, map_pow, Koala7000.Bezout3Cap.proj54_X_last,
            zero_pow hm4, zero_mul, mul_zero]
      rw [hzero, add_zero]
    rw [hpq, sub_self]; exact Submodule.zero_mem _

private lemma m4_zero_of_mem_support4Cap5_add_last' {c : Class4} {k : ℕ} {m : Exponent}
    (hm : m ∈ Support4Cap5 c + k • Koala7000.Bezout3Cap.lastSlotSet) (hm4 : m 4 = 0) :
    m ∈ Support4Cap5 c := by
  rcases hm with ⟨a, ha, b, hb, rfl⟩
  have hlast : ∀ (n : ℕ) {b : Exponent}, b ∈ n • Koala7000.Bezout3Cap.lastSlotSet → ∀ i : Fin 4, b i.castSucc = 0 := by
    intro n
    induction n with
    | zero => intro b hb i; simp only [zero_smul, Set.mem_zero] at hb; subst hb; simp
    | succ n ih =>
      intro b hb i; rw [succ_nsmul] at hb
      rcases hb with ⟨x, hx, y, hy, rfl⟩
      rw [Finsupp.add_apply, ih hx i, zero_add]
      rcases hy with rfl | rfl
      · simp
      · exact Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)
  have hb4 : b 4 = 0 := by rw [Finsupp.add_apply, ha.2.2.2.2.2, zero_add] at hm4; exact hm4
  have hb0 : b = 0 := by ext i; exact Fin.lastCases hb4 (fun j => hlast k hb j) i
  simpa [hb0] using ha

private lemma quad_coeff2_le_of_eventually_le {a0 b0 c0 a1 b1 c1 : ℚ} {N0 : ℕ}
    (hle : ∀ N : ℕ, N0 ≤ N → a0 * (N : ℚ) ^ 2 + b0 * N + c0 ≤ a1 * (N : ℚ) ^ 2 + b1 * N + c1) :
    a0 ≤ a1 := by
  by_contra hgt; push Not at hgt
  have hdiff : 0 < a0 - a1 := sub_pos.mpr hgt
  obtain ⟨K, hK⟩ := exists_nat_gt ((|b1 - b0| + |c1 - c0| + 1) / (a0 - a1))
  let N : ℕ := max (max N0 K) 1
  have hN1 : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast le_max_right (max N0 K) 1
  have hNK : (K : ℚ) ≤ (N : ℚ) := by exact_mod_cast (le_max_right N0 K).trans (le_max_left _ 1)
  have hN0 : N0 ≤ N := (le_max_left N0 K).trans (le_max_left _ 1)
  have h1 := hle N hN0
  have hmul : |b1 - b0| + |c1 - c0| + 1 < (a0 - a1) * (N : ℚ) := by
    have := (div_lt_iff₀ hdiff).mp (hK.trans_le hNK)
    linarith
  have hNsq : (a0 - a1) * (N : ℚ) ^ 2 ≥ (a0 - a1) * (N : ℚ) * (N : ℚ) := by linarith [sq (N : ℚ)]
  have hb : (b1 - b0) * (N : ℚ) ≤ |b1 - b0| * (N : ℚ) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have hc : c1 - c0 ≤ |c1 - c0| * (N : ℚ) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hN1)
  nlinarith

private def grade5' (a0 a1 a2 a3 a4 : ℕ) : Grade :=
  Finsupp.equivFunOnFinite.symm ![a0, a1, a2, a3, a4]

@[simp] private lemma grade5'_0 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 0 = a0 := rfl
@[simp] private lemma grade5'_1 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 1 = a1 := rfl
@[simp] private lemma grade5'_2 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 2 = a2 := rfl
@[simp] private lemma grade5'_3 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 3 = a3 := rfl
@[simp] private lemma grade5'_4 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 4 = a4 := rfl
@[simp] private lemma grade5'_cs0 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 (Fin.castSucc (0 : Fin 4)) = a0 := rfl
@[simp] private lemma grade5'_cs1 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 (Fin.castSucc (1 : Fin 4)) = a1 := rfl
@[simp] private lemma grade5'_cs2 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 (Fin.castSucc (2 : Fin 4)) = a2 := rfl
@[simp] private lemma grade5'_cs3 (a0 a1 a2 a3 a4 : ℕ) : grade5' a0 a1 a2 a3 a4 (Fin.castSucc (3 : Fin 4)) = a3 := rfl

private lemma finset_sum_mem_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → Exponent} {S : ι → Set Exponent} (h : ∀ i ∈ s, f i ∈ S i) :
    (∑ i ∈ s, f i) ∈ ∑ i ∈ s, S i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact Set.add_mem_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma diagonalExponents_family4' (cs : Fin 4 → Class4) (hc : ∀ i, Chamber4 (cs i).1)
    (t : Grade) :
    diagonalExponents (family4 cs) t =
      Support4Cap5 (scaleClass4 2 (sumClass4 cs (fun i => t i.castSucc))) +
        (t (Fin.last 4)) • Koala7000.Bezout3Cap.lastSlotSet := by
  classical
  have hsum4 : ∀ (s : Finset (Fin 4)),
      (∑ i ∈ s, (t i.castSucc) • Support4Cap5 (scaleClass4 2 (cs i))) =
        Support4Cap5 (scaleClass4 2
          ((∑ i ∈ s, t i.castSucc * (cs i).1.1,
            ∑ i ∈ s, t i.castSucc * (cs i).1.2.1,
            ∑ i ∈ s, t i.castSucc * (cs i).1.2.2.1,
            ∑ i ∈ s, t i.castSucc * (cs i).1.2.2.2),
           ∑ i ∈ s, t i.castSucc * (cs i).2)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa [scaleClass4, scaleCap4, zeroClass4, zeroCap4] using Koala7014.Bezout4Cap.support4Cap5_zero.symm
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, ih, Koala7014.Bezout4Cap.support4Cap5_nsmul (chamber4_scale (hc i) 2)]
      have hch1 : Chamber4 (scaleClass4 (t i.castSucc) (scaleClass4 2 (cs i))).1 :=
        chamber4_scale (chamber4_scale (hc i) 2) _
      have hch2 : Chamber4 (scaleClass4 2
          ((∑ j ∈ s, t j.castSucc * (cs j).1.1,
            ∑ j ∈ s, t j.castSucc * (cs j).1.2.1,
            ∑ j ∈ s, t j.castSucc * (cs j).1.2.2.1,
            ∑ j ∈ s, t j.castSucc * (cs j).1.2.2.2),
           ∑ j ∈ s, t j.castSucc * (cs j).2)).1 := by
        apply chamber4_scale
        refine ⟨Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hc j).1,
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hc j).2.1, ?_, ?_⟩
        · refine max_le (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (le_trans (le_max_left _ _) (hc j).2.2.1)) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          calc 2 * (t j.castSucc * (cs j).1.2.2.1) = t j.castSucc * (2 * (cs j).1.2.2.1) := by ring
            _ ≤ t j.castSucc * (cs j).1.2.2.2 := Nat.mul_le_mul_left _ (le_trans (le_max_right _ _) (hc j).2.2.1)
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left _ (hc j).2.2.2
      rw [Koala7014.Bezout4Cap.support4Cap5_add hch1 hch2]
      congr 1
      simp only [addClass4, addCap4, scaleClass4, scaleCap4, Finset.sum_insert hi]
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;> ring
  have hdiag : diagonalExponents (family4 cs) t =
      ∑ i : Fin 5, (t i) • family4 cs i := by
    ext m
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hmem : ∀ i : Fin 5, (∑ j : Fin (t i), u i j) ∈ (t i) • family4 cs i := by
        intro i
        have hstep : ∀ (k : ℕ) (f : Fin k → Exponent), (∀ j, f j ∈ family4 cs i) →
            (∑ j : Fin k, f j) ∈ k • family4 cs i := by
          intro k
          induction k with
          | zero => intro f _; simp
          | succ k ih =>
            intro f hf
            rw [Fin.sum_univ_castSucc, succ_nsmul]
            exact Set.add_mem_add (ih _ fun j => hf j.castSucc) (hf (Fin.last k))
        exact hstep (t i) (u i) (hu i)
      exact finset_sum_mem_sum' Finset.univ (fun i _ => hmem i)
    · intro hm
      have hex : ∀ (s : Finset (Fin 5)) {m : Exponent}, m ∈ ∑ i ∈ s, (t i) • family4 cs i →
          ∃ u : (i : Fin 5) → Fin (t i) → Exponent,
            (∀ i ∈ s, ∀ j, u i j ∈ family4 cs i) ∧ m = ∑ i ∈ s, ∑ j, u i j := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro m hm; simp only [Finset.sum_empty, Set.mem_zero] at hm; subst hm
          exact ⟨fun _ _ => 0, fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
        | insert i s hi ih =>
          intro m hm
          rw [Finset.sum_insert hi] at hm
          rcases hm with ⟨a, ha, b, hb, rfl⟩
          obtain ⟨u, hu, rfl⟩ := ih hb
          have h1 : ∀ (k : ℕ) {a : Exponent}, a ∈ k • family4 cs i →
              ∃ v : Fin k → Exponent, (∀ j, v j ∈ family4 cs i) ∧ a = ∑ j, v j := by
            intro k
            induction k with
            | zero =>
              intro a ha; simp only [zero_smul, Set.mem_zero] at ha; subst ha
              exact ⟨fun j => j.elim0, fun j => j.elim0, by simp⟩
            | succ k ihk =>
              intro a ha; rw [succ_nsmul] at ha
              rcases ha with ⟨a1, ha1, a2, ha2, rfl⟩
              obtain ⟨v, hv, rfl⟩ := ihk ha1
              refine ⟨Fin.snoc v a2, fun j => Fin.lastCases (by simpa using ha2) (fun j' => by simpa using hv j') j, ?_⟩
              rw [Fin.sum_univ_castSucc]; simp
          obtain ⟨v, hv, rfl⟩ := h1 (t i) ha
          refine ⟨Function.update u i v, ?_, ?_⟩
          · intro k hk j
            rcases Finset.mem_insert.mp hk with rfl | hks
            · simp [hv j]
            · have hne : k ≠ i := fun he => hi (he ▸ hks)
              simp [Function.update_of_ne hne, hu k hks j]
          · rw [Finset.sum_insert hi, Function.update_self]
            congr 1
            refine Finset.sum_congr rfl fun k hk => ?_
            have hne : k ≠ i := fun he => hi (he ▸ hk)
            simp [Function.update_of_ne hne]
      obtain ⟨u, hu, rfl⟩ := hex Finset.univ hm
      exact ⟨u, fun i j => hu i (Finset.mem_univ i) j, rfl⟩
  rw [hdiag, Fin.sum_univ_castSucc]
  have hcast : (∑ i : Fin 4, (t i.castSucc) • family4 cs i.castSucc) =
      ∑ i : Fin 4, (t i.castSucc) • Support4Cap5 (scaleClass4 2 (cs i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [family4_castSucc]
  rw [hcast, hsum4 Finset.univ, family4_last]
  rfl

private lemma eval_quad_ray (P : MvPolynomial (Fin 5) ℚ) (hdeg : P.totalDegree ≤ 2)
    (k c : ℕ) :
    ∃ b0 c0 : ℚ, ∀ N : ℕ,
      P.eval (fun i => ((grade5' N (k * N) c c c i : ℕ) : ℚ)) =
        (P.coeff (Finsupp.single 0 2) + P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * (k : ℚ) +
          P.coeff (Finsupp.single 1 2) * (k : ℚ) ^ 2) * (N : ℚ) ^ 2 + b0 * (N : ℚ) + c0 := by
  let qN : Polynomial ℚ :=
    ∑ α ∈ P.support,
      Polynomial.C (P.coeff α * (k : ℚ) ^ α 1 * (c : ℚ) ^ (α 2 + α 3 + α 4)) *
        Polynomial.X ^ (α 0 + α 1)
  have hqN_deg : qN.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun α hα => ?_)
    have hle := (MvPolynomial.le_totalDegree hα).trans hdeg
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_five] at hle
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hqN_ev : ∀ N : ℕ, qN.eval (N : ℚ) = P.eval (fun i => ((grade5' N (k * N) c c c i : ℕ) : ℚ)) := fun N => by
    dsimp only [qN]; rw [← Polynomial.coe_evalRingHom, map_sum, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Fin.prod_univ_five,
      grade5'_0, grade5'_1, grade5'_2, grade5'_3, grade5'_4, Nat.cast_mul]
    rw [mul_pow, pow_add, pow_add, pow_add]; ring
  have hqN_c2 : qN.coeff 2 =
      P.coeff (Finsupp.single 0 2) + P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * (k : ℚ) +
        P.coeff (Finsupp.single 1 2) * (k : ℚ) ^ 2 := by
    dsimp only [qN]; rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    let e20 : Fin 5 →₀ ℕ := Finsupp.single 0 2
    let e11 : Fin 5 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    let e02 : Fin 5 →₀ ℕ := Finsupp.single 1 2
    have hsub : P.support.filter (fun α => α 0 + α 1 = 2) ⊆ ({e20, e11, e02} : Finset (Fin 5 →₀ ℕ)) := by
      intro α hα
      obtain ⟨hαs, h01⟩ := Finset.mem_filter.mp hα
      have hle := (MvPolynomial.le_totalDegree hαs).trans hdeg
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_five] at hle
      have h2 : α 2 = 0 := by omega
      have h3 : α 3 = 0 := by omega
      have h4 : α 4 = 0 := by omega
      have hcases : (α 0 = 2 ∧ α 1 = 0) ∨ (α 0 = 1 ∧ α 1 = 1) ∨ (α 0 = 0 ∧ α 1 = 2) := by omega
      rcases hcases with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩
      · have hEq : α = e20 := by ext j; fin_cases j <;> simp [e20, ha0, ha1, h2, h3, h4]
        rw [hEq]; exact Finset.mem_insert_self _ _
      · have hEq : α = e11 := by ext j; fin_cases j <;> simp [e11, ha0, ha1, h2, h3, h4]
        rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have hEq : α = e02 := by ext j; fin_cases j <;> simp [e02, ha0, ha1, h2, h3, h4]
        rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hsplit : ∑ α ∈ P.support, P.coeff α * (k : ℚ) ^ α 1 * (c : ℚ) ^ (α 2 + α 3 + α 4) *
        (if 2 = α 0 + α 1 then (1 : ℚ) else 0) =
        ∑ α ∈ P.support.filter (fun α => α 0 + α 1 = 2),
          P.coeff α * (k : ℚ) ^ α 1 * (c : ℚ) ^ (α 2 + α 3 + α 4) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases h : α 0 + α 1 = 2
      · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
    rw [hsplit]
    rw [Finset.sum_subset hsub (fun α _ hnot => by
      have h0 : P.coeff α = 0 := by
        by_contra hne
        have hmem : α ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
        have h01 : α 0 + α 1 = 2 := by
          rcases Finset.mem_insert.mp ‹_› with rfl | h'
          · simp [e20]
          · rcases Finset.mem_insert.mp h' with rfl | h''
            · simp [e11]
            · rw [Finset.mem_singleton.mp h'']; simp [e02]
        exact hnot (Finset.mem_filter.mpr ⟨hmem, h01⟩)
      simp [h0])]
    have hne1 : e20 ≠ e11 := fun h => by have := congrArg (fun f : Fin 5 →₀ ℕ => f 0) h; simp [e20, e11] at this
    have hne2 : e20 ≠ e02 := fun h => by have := congrArg (fun f : Fin 5 →₀ ℕ => f 0) h; simp [e20, e02] at this
    have hne3 : e11 ≠ e02 := fun h => by have := congrArg (fun f : Fin 5 →₀ ℕ => f 0) h; simp [e11, e02] at this
    rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]), Finset.sum_singleton]
    simp only [e20, e11, e02, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add, pow_zero, pow_one, mul_one]; ring
  refine ⟨qN.coeff 1, qN.coeff 0, fun N => ?_⟩
  rw [← hqN_ev N, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hqN_deg), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, hqN_c2]
  simp only [pow_zero, pow_one, mul_one]; ring

/-- **2D Unused-Slot Independence (`mixedDeg4_surf_indep`):**
For any 2-dimensional ideal `S` (`DimLE4 S 2`), `mixedDeg4 ![c0, c1, unitClass4, unitClass4] S {0, 1}`
equals `mixedDeg4 ![p1, p2, c0, c1] S {2, 3}` whenever `c0, c1, p1, p2` are `Chamber4` classes and
`p1 + p2` covers `unitClass4`. -/
theorem mixedDeg4_surf_indep {S : Ideal Poly4} (hdim : DimLE4 S 2)
    {c0 c1 p1 p2 : Class4} (hc0 : Chamber4 c0.1) (hc1 : Chamber4 c1.1)
    (hp1 : Chamber4 p1.1) (hp2 : Chamber4 p2.1)
    (hcov : leClass4 unitClass4 (addClass4 p1 p2)) :
    mixedDeg4 ![c0, c1, unitClass4, unitClass4] S {0, 1} =
      mixedDeg4 ![p1, p2, c0, c1] S {2, 3} := by
  let e : Fin 4 ≃ Fin 4 :=
    { toFun := ![2, 3, 0, 1]
      invFun := ![2, 3, 0, 1]
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  have hswap : mixedDeg4 ![p1, p2, c0, c1] S {2, 3} = mixedDeg4 ![c0, c1, p1, p2] S {0, 1} := by
    have hcomp : (![p1, p2, c0, c1] : Fin 4 → Class4) ∘ e = ![c0, c1, p1, p2] := by
      funext i; fin_cases i <;> rfl
    have himg : ({2, 3} : Finset (Fin 4)).map e.symm.toEmbedding = {0, 1} := by decide
    have h := mixedDeg4_comp_equiv e ![p1, p2, c0, c1] S {2, 3}
    rw [hcomp, himg] at h; exact h.symm
  rw [hswap]
  let cs0 : Fin 4 → Class4 := ![c0, c1, unitClass4, unitClass4]
  let cs1 : Fin 4 → Class4 := ![c0, c1, p1, p2]
  have hch0 : ∀ i, Chamber4 (cs0 i).1 := fun i => by
    fin_cases i <;> first | exact hc0 | exact hc1 | exact chamber4_unit
  have hch1 : ∀ i, Chamber4 (cs1 i).1 := fun i => by
    fin_cases i <;> first | exact hc0 | exact hc1 | exact hp1 | exact hp2
  have hex_poly : ∀ (cs : Fin 4 → Class4),
      ∃ (P : MvPolynomial (Fin 5) ℚ) (N0 : ℕ),
        P.totalDegree ≤ 2 ∧
        mixedDeg4 cs S {0, 1} = P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) / 4 ∧
        ∀ t : Grade, (∀ i, N0 ≤ t i) →
          P.eval (fun i => (t i : ℚ)) =
            (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family4 cs) t)).map
              (Ideal.Quotient.mkₐ GeoField (ext5 S)).toLinearMap) : ℚ) := fun cs => by
    obtain ⟨P, _, hp, _, _⟩ := K1_13_6_2_4_1.forms_of_counts K1_13_6_2_4_1_1.proof
      (Low48BentCycle.Generator (family4 cs)) (Low48BentCycle.slot (family4 cs))
      (gradedIdeal (family4 cs) (ext5 S)) (gradedIdeal (family4 cs) (ext5 S))
      (gradedIdeal_homogeneous (family4 cs) (ext5 S))
      (gradedIdeal_homogeneous (family4 cs) (ext5 S)) le_rfl
    have hdiag (t : Grade) (_ : ∀ j, 0 < t j) (n : ℕ) :=
      diagonal_hilbert (family4 cs) (zero_mem_family4 cs) (ext5 S) t n
    have hP_deg : P.totalDegree ≤ 2 :=
      Low48BentCycle.gradedIdeal_degree_le (family4 cs) (ext5 S) hdim hp hdiag
    obtain ⟨N0, hN0⟩ := hp
    have hmd_eq : mixedDeg4 cs S {0, 1} = P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) / 4 := by
      unfold mixedDeg4
      rw [Low48BentCycle.mixedDegree_eq (family4 cs) (ext5 S) _ ⟨N0, hN0⟩ hdiag]
      have hcard : (({0, 1} : Finset (Fin 4)).image Fin.castSucc).card = 2 := by decide
      have hsq : K1_13_6_2_4_1.squarefree (({0, 1} : Finset (Fin 4)).image Fin.castSucc) =
          Finsupp.single 0 1 + Finsupp.single 1 1 := by
        have himg : (({0, 1} : Finset (Fin 4)).image Fin.castSucc) = ({0, 1} : Finset (Fin 5)) := by decide
        rw [himg, K1_13_6_2_4_1.squarefree, Finset.sum_pair (by decide)]; rfl
      rw [hcard, hsq]; norm_num
    refine ⟨P, N0, hP_deg, hmd_eq, fun t ht => ?_⟩
    rw [hN0 t ht]
    have h1 := diagonal_hilbert (family4 cs) (zero_mem_family4 cs) (ext5 S) t 1
    rw [one_smul] at h1
    have haff := K1_13_6_2_4_1_2.quotient_image_finrank
      (MvPolynomial.restrictTotalDegree (diagonalExponents (family4 cs) t) GeoField 1)
      (diagonalIdeal (family4 cs) (ext5 S) t) (ext5 S)
      (MvPolynomial.monomialMap GeoField (diagonalExponents (family4 cs) t)) le_rfl (fun _ _ h => h)
    have hzero_d : (0 : Exponent) ∈ diagonalExponents (family4 cs) t :=
      ⟨fun _ _ => 0, fun i _ => zero_mem_family4 cs i, by simp⟩
    have himg := K1_13_6_2_4_1_2.affine_image (diagonalExponents (family4 cs) t) hzero_d 1
    rw [one_smul] at himg
    change (K1_13_6_2_4_1.gradedHilbert (Low48BentCycle.slot (family4 cs)) (gradedIdeal (family4 cs) (ext5 S)) t : ℚ) = _
    rw [h1]
    change (Module.finrank GeoField
      ((MvPolynomial.restrictTotalDegree (diagonalExponents (family4 cs) t) GeoField 1).map
        (Ideal.Quotient.mkₐ GeoField (diagonalIdeal (family4 cs) (ext5 S) t)).toLinearMap) : ℚ) = _
    rw [haff, himg]
  obtain ⟨P0, N0, hdeg0, hmd0, hev0⟩ := hex_poly cs0
  obtain ⟨P1, N1, hdeg1, hmd1, hev1⟩ := hex_poly cs1
  let R := addClass4 p1 p2
  let M : ℕ := max (max R.1.1 (max R.1.2.2.2 R.2)) 1
  have hR_le : leClass4 R (scaleClass4 M unitClass4) := by
    have hchR : Chamber4 R.1 := chamber4_add hp1 hp2
    have h1 := hchR.1; have h2 := hchR.2.1; have h3 := hchR.2.2.1; have h4 := hchR.2.2.2
    simp only [leClass4, leCap4, scaleClass4, scaleCap4, unitClass4, unitCap4, M]
    omega
  let B0 : ℕ := max (max N0 N1) 1
  have hray_eq : ∀ k : ℕ, 1 ≤ k →
      P0.coeff (Finsupp.single 0 2) + P0.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * (k : ℚ) +
        P0.coeff (Finsupp.single 1 2) * (k : ℚ) ^ 2 =
      P1.coeff (Finsupp.single 0 2) + P1.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * (k : ℚ) +
        P1.coeff (Finsupp.single 1 2) * (k : ℚ) ^ 2 := fun k hk => by
    apply le_antisymm
    · obtain ⟨b0, d0, hq0⟩ := eval_quad_ray P0 hdeg0 k B0
      obtain ⟨b1, d1, hq1⟩ := eval_quad_ray P1 hdeg1 k (2 * B0)
      apply quad_coeff2_le_of_eventually_le (b0 := b0) (c0 := d0) (b1 := b1) (c1 := d1) (N0 := B0)
      intro N hN
      rw [← hq0 N, ← hq1 N]
      let t0 := grade5' N (k * N) B0 B0 B0
      let t1 := grade5' N (k * N) (2 * B0) (2 * B0) (2 * B0)
      have hB0_N0 : N0 ≤ B0 := (le_max_left N0 N1).trans (le_max_left _ 1)
      have hB0_N1 : N1 ≤ B0 := (le_max_right N0 N1).trans (le_max_left _ 1)
      have ht0 : ∀ i, N0 ≤ t0 i := fun i => by
        fin_cases i
        · change N0 ≤ N; omega
        · change N0 ≤ k * N; nlinarith
        · change N0 ≤ B0; omega
        · change N0 ≤ B0; omega
        · change N0 ≤ B0; omega
      have ht1 : ∀ i, N1 ≤ t1 i := fun i => by
        fin_cases i
        · change N1 ≤ N; omega
        · change N1 ≤ k * N; nlinarith
        · change N1 ≤ 2 * B0; omega
        · change N1 ≤ 2 * B0; omega
        · change N1 ≤ 2 * B0; omega
      rw [hev0 t0 ht0, hev1 t1 ht1]
      exact_mod_cast finrank_restrictSupport_mono_mod_X4' S fun m hm hm4 => by
        rw [diagonalExponents_family4' cs0 hch0 t0] at hm
        rw [diagonalExponents_family4' cs1 hch1 t1]
        have hm0 := m4_zero_of_mem_support4Cap5_add_last' hm hm4
        have hle_sum : leClass4 (scaleClass4 2 (sumClass4 cs0 fun i => t0 i.castSucc))
            (scaleClass4 2 (sumClass4 cs1 fun i => t1 i.castSucc)) := by
          have h1 := hcov.1.1; have h2 := hcov.1.2.1; have h3 := hcov.1.2.2.1
          have h4 := hcov.1.2.2.2; have h5 := hcov.2
          simp only [addClass4, addCap4, unitClass4, unitCap4] at h1 h2 h3 h4 h5
          simp only [leClass4, leCap4, scaleClass4, scaleCap4, sumClass4, Fin.sum_univ_four,
            cs0, cs1, t0, t1, unitClass4, unitCap4, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, grade5'_cs0, grade5'_cs1, grade5'_cs2, grade5'_cs3]
          refine ⟨⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩, by nlinarith⟩
        simpa using Set.add_mem_add (Koala7014.Bezout4Cap.support4Cap5_mono hle_sum hm0)
          (Koala7000.Bezout3Cap.zero_mem_nsmul_lastSlotSet _)
    · obtain ⟨b1, d1, hq1⟩ := eval_quad_ray P1 hdeg1 k B0
      obtain ⟨b0, d0, hq0⟩ := eval_quad_ray P0 hdeg0 k (M * B0)
      apply quad_coeff2_le_of_eventually_le (b0 := b1) (c0 := d1) (b1 := b0) (c1 := d0) (N0 := B0)
      intro N hN
      rw [← hq1 N, ← hq0 N]
      let t1 := grade5' N (k * N) B0 B0 B0
      let t0 := grade5' N (k * N) (M * B0) (M * B0) (M * B0)
      have hM1 : 1 ≤ M := le_max_right _ 1
      have hB0_N0 : N0 ≤ B0 := (le_max_left N0 N1).trans (le_max_left _ 1)
      have hB0_N1 : N1 ≤ B0 := (le_max_right N0 N1).trans (le_max_left _ 1)
      have ht1 : ∀ i, N1 ≤ t1 i := fun i => by
        fin_cases i
        · change N1 ≤ N; omega
        · change N1 ≤ k * N; nlinarith
        · change N1 ≤ B0; omega
        · change N1 ≤ B0; omega
        · change N1 ≤ B0; omega
      have ht0 : ∀ i, N0 ≤ t0 i := fun i => by
        fin_cases i
        · change N0 ≤ N; omega
        · change N0 ≤ k * N; nlinarith
        · change N0 ≤ M * B0; nlinarith
        · change N0 ≤ M * B0; nlinarith
        · change N0 ≤ M * B0; nlinarith
      rw [hev1 t1 ht1, hev0 t0 ht0]
      exact_mod_cast finrank_restrictSupport_mono_mod_X4' S fun m hm hm4 => by
        rw [diagonalExponents_family4' cs1 hch1 t1] at hm
        rw [diagonalExponents_family4' cs0 hch0 t0]
        have hm0 := m4_zero_of_mem_support4Cap5_add_last' hm hm4
        have hle_sum : leClass4 (scaleClass4 2 (sumClass4 cs1 fun i => t1 i.castSucc))
            (scaleClass4 2 (sumClass4 cs0 fun i => t0 i.castSucc)) := by
          have h1 := hR_le.1.1; have h2 := hR_le.1.2.1; have h3 := hR_le.1.2.2.1
          have h4 := hR_le.1.2.2.2; have h5 := hR_le.2
          simp only [R, addClass4, addCap4, scaleClass4, scaleCap4, unitClass4, unitCap4] at h1 h2 h3 h4 h5
          simp only [leClass4, leCap4, scaleClass4, scaleCap4, sumClass4, Fin.sum_univ_four,
            cs0, cs1, t0, t1, unitClass4, unitCap4, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, grade5'_cs0, grade5'_cs1, grade5'_cs2, grade5'_cs3]
          refine ⟨⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩, by nlinarith⟩
        simpa using Set.add_mem_add (Koala7014.Bezout4Cap.support4Cap5_mono hle_sum hm0)
          (Koala7000.Bezout3Cap.zero_mem_nsmul_lastSlotSet _)
  have h1 := hray_eq 1 (by decide)
  have h2 := hray_eq 2 (by decide)
  have h3 := hray_eq 3 (by decide)
  rw [hmd0, hmd1]
  push_cast at h1 h2 h3
  linarith

/-- Decomposition of `curveDeg4 C c` into the 5 nonnegative generator degrees `{U, Y0, Z0, J0, K0}`. -/
theorem curveDeg4_decomp {C : Ideal Poly4} (hdim : DimLE4 C 1) {c : Class4} (hc : Chamber4 c.1) :
    curveDeg4 C c =
      (c.2 : ℚ) * curveDeg4 C UClass4 +
      ((c.1.1 - c.1.2.1 : ℕ) : ℚ) * curveDeg4 C Y0Class4 +
      ((c.1.2.2.2 - 2 * c.1.2.2.1 : ℕ) : ℚ) * curveDeg4 C Z0Class4 +
      ((c.1.2.2.2 - c.1.2.1 : ℕ) : ℚ) * curveDeg4 C J0Class4 +
      ((c.1.2.1 + c.1.2.2.1 - c.1.2.2.2 : ℕ) : ℚ) * curveDeg4 C K0Class4 := by
  have heq : c = addClass4 (addClass4 (addClass4 (addClass4
      (scaleClass4 c.2 UClass4)
      (scaleClass4 (c.1.1 - c.1.2.1) Y0Class4))
      (scaleClass4 (c.1.2.2.2 - 2 * c.1.2.2.1) Z0Class4))
      (scaleClass4 (c.1.2.2.2 - c.1.2.1) J0Class4))
      (scaleClass4 (c.1.2.1 + c.1.2.2.1 - c.1.2.2.2) K0Class4) := by
    rcases c with ⟨⟨d, t, u, w⟩, a⟩
    unfold Chamber4 at hc
    simp only [addClass4, addCap4, scaleClass4, scaleCap4, UClass4, Y0Class4, Z0Class4,
      J0Class4, K0Class4, ray2, ray4, mul_zero, mul_one, zero_add, add_zero] at hc ⊢
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;> dsimp only <;> omega
  conv_lhs => rw [heq]
  have hch1 := chamber4_scale chamber4_U c.2
  have hch2 := chamber4_scale chamber4_Y0 (c.1.1 - c.1.2.1)
  have hch3 := chamber4_scale chamber4_Z0 (c.1.2.2.2 - 2 * c.1.2.2.1)
  have hch4 := chamber4_scale chamber4_J0 (c.1.2.2.2 - c.1.2.1)
  have hch5 := chamber4_scale chamber4_K0 (c.1.2.1 + c.1.2.2.1 - c.1.2.2.2)
  rw [curveDeg4_add hdim (chamber4_add (chamber4_add (chamber4_add hch1 hch2) hch3) hch4) hch5,
    curveDeg4_add hdim (chamber4_add (chamber4_add hch1 hch2) hch3) hch4,
    curveDeg4_add hdim (chamber4_add hch1 hch2) hch3,
    curveDeg4_add hdim hch1 hch2,
    curveDeg4_scale hdim chamber4_U c.2,
    curveDeg4_scale hdim chamber4_Y0 (c.1.1 - c.1.2.1),
    curveDeg4_scale hdim chamber4_Z0 (c.1.2.2.2 - 2 * c.1.2.2.1),
    curveDeg4_scale hdim chamber4_J0 (c.1.2.2.2 - c.1.2.1),
    curveDeg4_scale hdim chamber4_K0 (c.1.2.1 + c.1.2.2.1 - c.1.2.2.2)]

/-- Improved 4-cap Mode-1 curve envelope inequality:
`(K / 10000) * curveDeg4 C (L0, 0) ≤ curveDeg4 C Dcl + (1 / 10000) * curveDeg4 C (N, 0)`. -/
theorem curveDeg4_envelope_26C {C : Ideal Poly4} (hdim : DimLE4 C 1)
    {k : ℕ} {p q C0 C1 : Cap4} {B0 g0 B1 : ℕ}
    (hC0 : Chamber4 C0) (hC1 : Chamber4 C1) :
    ((Kcost1 T7014 k (pairL0 p q C0) : ℚ) / 10000) * curveDeg4 C (pairL0 p q C0, 0) ≤
      curveDeg4 C (pairDcl C0 B0 g0 C1 B1) +
        (1 / 10000 : ℚ) * curveDeg4 C (pairN k p q C0 B0 g0 C1 B1, 0) := by
  let L0 := pairL0 p q C0
  let K := Kcost1 T7014 k L0
  let Dcl := pairDcl C0 B0 g0 C1 B1
  let N := pairN k p q C0 B0 g0 C1 B1
  have hL0 : Chamber4 L0 := chamber4_env4 _ _ _ _
  have hD_ch : Chamber4 Dcl.1 := chamber4_max (chamber4_scale hC0 (g0 + 1)) hC1
  have hN_ch : Chamber4 N := chamber4_env4 _ _ _ _
  have hU_nn : 0 ≤ curveDeg4 C UClass4 := mixedDeg4_nonneg _ C {0} (by simpa using hdim)
  have hY_nn : 0 ≤ curveDeg4 C Y0Class4 := mixedDeg4_nonneg _ C {0} (by simpa using hdim)
  -- Nonnegativity of all 4 ordinary-coordinate slopes `(y1, y4 - y1 - y3, y4 - 2*y2, y2 + y3 - y4)`:
  have h13_le_4 : curveDeg4 C Y0Class4 + curveDeg4 C J0Class4 ≤ curveDeg4 C K0Class4 := by
    rw [← curveDeg4_add hdim chamber4_Y0 chamber4_J0]
    exact curveDeg4_mono hdim (chamber4_add chamber4_Y0 chamber4_J0) chamber4_K0
      ⟨⟨by decide, by decide, by decide, by decide⟩, le_rfl⟩
  have h2_le_4 : 2 * curveDeg4 C Z0Class4 ≤ curveDeg4 C K0Class4 := by
    have hsc := curveDeg4_scale hdim chamber4_Z0 2
    rw [Nat.cast_ofNat] at hsc; rw [← hsc]
    exact curveDeg4_mono hdim (chamber4_scale chamber4_Z0 2) chamber4_K0
      ⟨⟨by decide, by decide, by decide, by decide⟩, le_rfl⟩
  have h4_le_23 : curveDeg4 C K0Class4 ≤ curveDeg4 C Z0Class4 + curveDeg4 C J0Class4 := by
    rw [← curveDeg4_add hdim chamber4_Z0 chamber4_J0]
    exact curveDeg4_mono hdim chamber4_K0 (chamber4_add chamber4_Z0 chamber4_J0)
      ⟨⟨by decide, by decide, by decide, by decide⟩, le_rfl⟩
  have hN_ge := env4_ge ((K : ℤ) * L0.1 - 10000 * Dcl.1.1)
    ((K : ℤ) * L0.2.1 - 10000 * Dcl.1.2.1)
    ((K : ℤ) * L0.2.2.1 - 10000 * Dcl.1.2.2.1)
    ((K : ℤ) * L0.2.2.2 - 10000 * Dcl.1.2.2.2)
  have h1 : (K : ℚ) * L0.1 ≤ 10000 * Dcl.1.1 + N.1 := by
    have hZ : (K : ℤ) * L0.1 - 10000 * Dcl.1.1 ≤ N.1 := hN_ge.1
    exact_mod_cast (show (K : ℤ) * L0.1 ≤ 10000 * Dcl.1.1 + N.1 by omega)
  have h2 : (K : ℚ) * L0.2.1 ≤ 10000 * Dcl.1.2.1 + N.2.1 := by
    have hZ : (K : ℤ) * L0.2.1 - 10000 * Dcl.1.2.1 ≤ N.2.1 := hN_ge.2.1
    exact_mod_cast (show (K : ℤ) * L0.2.1 ≤ 10000 * Dcl.1.2.1 + N.2.1 by omega)
  have h3 : (K : ℚ) * L0.2.2.1 ≤ 10000 * Dcl.1.2.2.1 + N.2.2.1 := by
    have hZ : (K : ℤ) * L0.2.2.1 - 10000 * Dcl.1.2.2.1 ≤ N.2.2.1 := hN_ge.2.2.1
    exact_mod_cast (show (K : ℤ) * L0.2.2.1 ≤ 10000 * Dcl.1.2.2.1 + N.2.2.1 by omega)
  have h4 : (K : ℚ) * L0.2.2.2 ≤ 10000 * Dcl.1.2.2.2 + N.2.2.2 := by
    have hZ : (K : ℤ) * L0.2.2.2 - 10000 * Dcl.1.2.2.2 ≤ N.2.2.2 := hN_ge.2.2.2
    exact_mod_cast (show (K : ℤ) * L0.2.2.2 ≤ 10000 * Dcl.1.2.2.2 + N.2.2.2 by omega)
  have hlin_cap : ∀ (c : Class4) (hc : Chamber4 c.1),
      curveDeg4 C c = (c.2 : ℚ) * curveDeg4 C UClass4 +
        (c.1.1 : ℚ) * curveDeg4 C Y0Class4 +
        (c.1.2.1 : ℚ) * (curveDeg4 C K0Class4 - curveDeg4 C Y0Class4 - curveDeg4 C J0Class4) +
        (c.1.2.2.1 : ℚ) * (curveDeg4 C K0Class4 - 2 * curveDeg4 C Z0Class4) +
        (c.1.2.2.2 : ℚ) * (curveDeg4 C Z0Class4 + curveDeg4 C J0Class4 - curveDeg4 C K0Class4) := fun c hc => by
    rw [curveDeg4_decomp hdim hc]
    have hs1 : ((c.1.1 - c.1.2.1 : ℕ) : ℚ) = (c.1.1 : ℚ) - c.1.2.1 := Nat.cast_sub hc.2.1
    have hs2 : ((c.1.2.2.2 - 2 * c.1.2.2.1 : ℕ) : ℚ) = (c.1.2.2.2 : ℚ) - 2 * c.1.2.2.1 := by
      rw [Nat.cast_sub (le_trans (le_max_right _ _) hc.2.2.1)]; push_cast; ring
    have hs3 : ((c.1.2.2.2 - c.1.2.1 : ℕ) : ℚ) = (c.1.2.2.2 : ℚ) - c.1.2.1 :=
      Nat.cast_sub (le_trans (le_max_left _ _) hc.2.2.1)
    have hs4 : ((c.1.2.1 + c.1.2.2.1 - c.1.2.2.2 : ℕ) : ℚ) = (c.1.2.1 : ℚ) + c.1.2.2.1 - c.1.2.2.2 := by
      rw [Nat.cast_sub hc.2.2.2]; push_cast; ring
    rw [hs1, hs2, hs3, hs4]; ring
  change ((K : ℚ) / 10000) * curveDeg4 C (L0, 0) ≤ curveDeg4 C Dcl + (1 / 10000 : ℚ) * curveDeg4 C (N, 0)
  rw [hlin_cap (L0, 0) hL0, hlin_cap Dcl hD_ch, hlin_cap (N, 0) hN_ch]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have hD2_nn : (0 : ℚ) ≤ (Dcl.2 : ℚ) * curveDeg4 C UClass4 := mul_nonneg (Nat.cast_nonneg _) hU_nn
  nlinarith

/-- Helper: `I4` linearity in slot 3 across the 5 generator classes `{U, Y0, Z0, J0, K0}`. -/
lemma I4_decomp_slot2 (p1 p2 c E : Class4) (hc : Chamber4 c.1) :
    (I4 p1 p2 c E : ℚ) =
      (c.2 : ℚ) * (I4 p1 p2 UClass4 E : ℚ) +
      ((c.1.1 - c.1.2.1 : ℕ) : ℚ) * (I4 p1 p2 Y0Class4 E : ℚ) +
      ((c.1.2.2.2 - 2 * c.1.2.2.1 : ℕ) : ℚ) * (I4 p1 p2 Z0Class4 E : ℚ) +
      ((c.1.2.2.2 - c.1.2.1 : ℕ) : ℚ) * (I4 p1 p2 J0Class4 E : ℚ) +
      ((c.1.2.1 + c.1.2.2.1 - c.1.2.2.2 : ℕ) : ℚ) * (I4 p1 p2 K0Class4 E : ℚ) := by
  have hs1 : ((c.1.1 - c.1.2.1 : ℕ) : ℚ) = (c.1.1 : ℚ) - c.1.2.1 := Nat.cast_sub hc.2.1
  have hs2 : ((c.1.2.2.2 - 2 * c.1.2.2.1 : ℕ) : ℚ) = (c.1.2.2.2 : ℚ) - 2 * c.1.2.2.1 := by
    rw [Nat.cast_sub (le_trans (le_max_right _ _) hc.2.2.1)]; push_cast; ring
  have hs3 : ((c.1.2.2.2 - c.1.2.1 : ℕ) : ℚ) = (c.1.2.2.2 : ℚ) - c.1.2.1 :=
    Nat.cast_sub (le_trans (le_max_left _ _) hc.2.2.1)
  have hs4 : ((c.1.2.1 + c.1.2.2.1 - c.1.2.2.2 : ℕ) : ℚ) = (c.1.2.1 : ℚ) + c.1.2.2.1 - c.1.2.2.2 := by
    rw [Nat.cast_sub hc.2.2.2]; push_cast; ring
  rw [hs1, hs2, hs3, hs4]
  unfold I4 M4 M4Z cap4Z UClass4 Y0Class4 Z0Class4 J0Class4 K0Class4 ray2 ray4
  push_cast; ring

/-- Helper: `I4` linearity in slot 4 for `A1hat = R1 / r1 + (B1 / r1) * p7000 * UClass4`. -/
lemma I4_A1hat_decomp (p1 p2 c : Class4) (C1 : Cap4) (B1 g1 : ℕ) :
    (I4 p1 p2 c (C1, 25000) : ℚ) / ((g1 + 1 : ℕ) : ℚ) +
      ((B1 / (g1 + 1) * p7000 : ℕ) : ℚ) * (I4 p1 p2 c UClass4 : ℚ) =
    (I4 p1 p2 c (pairA1hat C1 B1 g1) : ℚ) / ((g1 + 1 : ℕ) : ℚ) := by
  have hr : ((g1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  unfold pairA1hat
  dsimp only
  set q := B1 / (g1 + 1)
  unfold I4 M4 M4Z cap4Z UClass4
  push_cast; field_simp [hr]; ring

/-! ### Section 3: Unconditional `sum_surfs_mixedDeg4_le_I4` and Mode-1 Pair Bound -/

/-- Exact local length multiplicity on powers `(P1, P2^N)`: for irreducible `P1`, `¬ (P1 ∣ P2)`,
and any minimal prime `S` of `(P1, P2)`, `N ≤ LengthAt4 (Ideal.span {P1, P2^N}) S`. -/
private lemma lengthAt4_pow_ge {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    {S : Ideal Poly4} (hmin : (Ideal.span {P1, P2}).IsMinimalPrime S)
    (w : ℕ) (h1 : (w : ℕ∞) ≤ LengthAt4 (Ideal.span {P1, P2}) S hmin.isPrime) :
    ∀ N : ℕ, ((N * w : ℕ) : ℕ∞) ≤ LengthAt4 (Ideal.span {P1, P2 ^ N}) S hmin.isPrime := by
  have hP1_prime : (Ideal.span {P1}).IsPrime :=
    (Ideal.span_singleton_prime hP1_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP1_irr)
  have hP2_not : P2 ∉ Ideal.span {P1} := fun h => hndvd (Ideal.mem_span_singleton.mp h)
  intro N
  induction N with
  | zero => simp
  | succ k ih =>
    have := hmin.isPrime
    let A := Localization.AtPrime S
    let f : Poly4 →+* A := algebraMap Poly4 A
    have ha : ∀ x : Poly4, x * P2 ^ k ∈ Ideal.span {P1, P2 ^ (k + 1)} ↔ x ∈ Ideal.span {P1, P2} := fun x => by
      constructor
      · intro hx
        rw [Ideal.mem_span_pair] at hx ⊢
        obtain ⟨u, v, huv⟩ := hx
        have hmem1 : (x - v * P2) * P2 ^ k ∈ Ideal.span {P1} := by
          rw [Ideal.mem_span_singleton]
          refine ⟨u, ?_⟩
          rw [pow_succ'] at huv
          linear_combination -huv
        have hpow_not : P2 ^ k ∉ Ideal.span {P1} := fun hp => hP2_not (hP1_prime.mem_of_pow_mem k hp)
        have hsub : x - v * P2 ∈ Ideal.span {P1} := (hP1_prime.mem_or_mem hmem1).resolve_right hpow_not
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hsub
        exact ⟨w, v, by linear_combination -hw⟩
      · intro hx
        rw [Ideal.mem_span_pair] at hx ⊢
        obtain ⟨u, v, huv⟩ := hx
        refine ⟨u * P2 ^ k, v, ?_⟩
        rw [pow_succ']
        linear_combination huv * P2 ^ k
    have hsup : Ideal.span {P1, P2 ^ (k + 1)} ⊔ Ideal.span {P2 ^ k} = Ideal.span {P1, P2 ^ k} := by
      apply le_antisymm
      · refine sup_le ?_ ?_
        · rw [Ideal.span_le]; rintro g (rfl | rfl)
          · exact Ideal.subset_span (by simp)
          · rw [pow_succ']; exact Ideal.mul_mem_left _ P2 (Ideal.subset_span (by simp))
        · rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.subset_span (by simp)
      · rw [Ideal.span_le]; rintro g (rfl | rfl)
        · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
        · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
    have hf := K1_13_7_6_1.length_factor (K1_13_7_6_1.factor_localizes (S := A) S.primeCompl ha)
    have hlen_eq : LengthAt4 (Ideal.span {P1, P2 ^ (k + 1)}) S hmin.isPrime =
        LengthAt4 (Ideal.span {P1, P2}) S hmin.isPrime +
        LengthAt4 (Ideal.span {P1, P2 ^ k}) S hmin.isPrime := by
      change Module.length A (A ⧸ (Ideal.span {P1, P2 ^ (k + 1)}).map f) =
        Module.length A (A ⧸ (Ideal.span {P1, P2}).map f) +
        Module.length A (A ⧸ (Ideal.span {P1, P2 ^ k}).map f)
      rw [← hsup, Ideal.map_sup]
      rw [Ideal.map_span f {P2 ^ k}, Set.image_singleton]
      exact hf
    rw [hlen_eq, Nat.succ_mul, Nat.cast_add, add_comm]
    exact add_le_add h1 ih

/-- Each surface may be charged up to its local intersection length.
Apply the comparison to the N-th power of the second equation, then let N grow. -/
lemma sum_surfs_weighted {x y E0 E1 : Class4}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hE0 : Chamber4 E0.1) (hE1 : Chamber4 E1.1)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 x) (hP2_cap : HasCap4 P2 y)
    (Surfs : Finset (Ideal Poly4))
    (hSurfs : ∀ S ∈ Surfs, (Ideal.span {P1, P2}).IsMinimalPrime S)
    (W : Ideal Poly4 → ℕ)
    (hw : ∀ S, ∀ hS : S ∈ Surfs,
      (W S : ℕ∞) ≤ LengthAt4 (Ideal.span {P1, P2}) S (hSurfs S hS).isPrime) :
    ∑ S ∈ Surfs, (W S : ℚ) * mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1} ≤ (I4 x y E0 E1 : ℚ) := by
  have hP1_prime : (Ideal.span {P1}).IsPrime :=
    (Ideal.span_singleton_prime hP1_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP1_irr)
  have hP2_not : P2 ∉ Ideal.span {P1} := fun h => hndvd (Ideal.mem_span_singleton.mp h)
  have hdim_P1 : DimLE4 (Ideal.span {P1}) 3 := by
    have hr : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) P1) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hP1_irr.ne_zero))
    simpa using dimLE4_after_section hr dimLE4_bot
  -- For every `N ≥ 1`, apply `cycleComparison4_poly4` to `(P1, P2^N)` with `y_N = N*y + unitClass4`!
  have hstepN : ∀ N : ℕ, 1 ≤ N →
      (N : ℚ) * (∑ S ∈ Surfs, (W S : ℚ) * mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1}) ≤
        (N : ℚ) * (I4 x y E0 E1 : ℚ) + (I4 x unitClass4 E0 E1 : ℚ) := fun N hN => by
    let yN : Class4 := addClass4 (scaleClass4 N y) unitClass4
    have hyN_ch : Chamber4 yN.1 := chamber4_add (chamber4_scale hy N) chamber4_unit
    have hcov_yN : leClass4 unitClass4 yN := by
      simp only [yN, leClass4, leCap4, addClass4, addCap4, scaleClass4, scaleCap4, unitClass4, unitCap4]; omega
    have hcov_xyN : leClass4 unitClass4 (addClass4 x yN) := by
      have h1 := hcov_yN.1.1; have h2 := hcov_yN.1.2.1; have h3 := hcov_yN.1.2.2.1
      have h4 := hcov_yN.1.2.2.2; have h5 := hcov_yN.2
      simp only [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4] at h1 h2 h3 h4 h5 ⊢; omega
    let cs : Fin 4 → Class4 := ![x, yN, E0, E1]
    have hcov_cs : CoversCoords4 cs := coversCoords4_of_unit (i := 1) hcov_yN
    have hch_cs : ∀ i, Chamber4 (cs i).1 := fun i => by
      fin_cases i <;> first | exact hx | exact hyN_ch | exact hE0 | exact hE1
    have hP2N_not : P2 ^ N ∉ Ideal.span {P1} := fun hp => hP2_not (hP1_prime.mem_of_pow_mem N hp)
    have hspan_eq : Ideal.span {P1, P2 ^ N} = Ideal.span {P1} ⊔ Ideal.span {P2 ^ N} := by
      rw [Ideal.span_insert, sup_comm]
    have hdim_12N : DimLE4 (Ideal.span {P1, P2 ^ N}) 2 := by
      rw [hspan_eq]
      have hr : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {P1}) (P2 ^ N)) :=
        IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hP2N_not)
      exact dimLE4_after_section hr hdim_P1
    have hmin_iff : ∀ Q : Ideal Poly4, Q.IsPrime →
        (Ideal.span {P1, P2 ^ N} ≤ Q ↔ Ideal.span {P1, P2} ≤ Q) := fun Q hQ => by
      simp only [Ideal.span_le, Set.subset_def, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hQ.mem_of_pow_mem N h2⟩, fun ⟨h1, h2⟩ => ⟨h1, Q.pow_mem_of_mem h2 N (by omega)⟩⟩
    have hSurfsN : ∀ S ∈ Surfs, (Ideal.span {P1, P2 ^ N}).IsMinimalPrime S := fun S hS => by
      have hm := hSurfs S hS
      refine ⟨⟨hm.isPrime, (hmin_iff S hm.isPrime).mpr hm.le⟩, fun Q ⟨hQp, hQle⟩ hQS =>
        hm.2 ⟨hQp, (hmin_iff Q hQp).mp hQle⟩ hQS⟩
    have hsum_eq : (N : ℚ) * (∑ S ∈ Surfs, (W S : ℚ) * mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1}) =
        ∑ S ∈ Surfs, ((N * W S : ℕ) : ℚ) * mixedDeg4 cs S {2, 3} := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Nat.cast_mul, mul_assoc]
      congr 1
      congr 1
      exact mixedDeg4_surf_indep (dimLE4_of_le (hSurfsN S hS).le hdim_12N) hE0 hE1 hx hyN_ch hcov_xyN
    rw [hsum_eq]
    have hstep1 := cycleComparison4_poly4 hcov_cs (Ideal.span {P1, P2 ^ N}) {2, 3} (by simpa using hdim_12N)
      Surfs id (fun S => N * W S) (Set.injOn_id _)
      (fun S hS => ⟨hSurfsN S hS, lengthAt4_pow_ge hP1_irr hndvd (hSurfs S hS) (W S) (hw S hS) N⟩)
    have hP2N_cap : HasCap4 (P2 ^ N) yN := by
      have hp := hasCap4_pow hP2_cap N
      exact hasCap4_mono (by
        simp only [yN, leClass4, leCap4, addClass4, addCap4, scaleClass4, scaleCap4, unitClass4, unitCap4]; omega) hp
    have hstep2 : mixedDeg4 cs (Ideal.span {P1, P2 ^ N}) {2, 3} ≤ mixedDeg4 cs (Ideal.span {P1}) {1, 2, 3} := by
      rw [hspan_eq]
      have hr : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {P1}) (P2 ^ N)) :=
        IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hP2N_not)
      simpa [show insert (1 : Fin 4) ({2, 3} : Finset (Fin 4)) = {1, 2, 3} by decide] using
        properCut4_poly4 cs (Ideal.span {P1}) {2, 3} 1 (by decide) (by simpa using hdim_P1) (P2 ^ N) (by simpa [cs] using hP2N_cap) hr
    have hstep3 : mixedDeg4 cs (Ideal.span {P1}) {1, 2, 3} ≤ mixedDeg4 cs ⊥ {0, 1, 2, 3} := by
      have hr : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) P1) :=
        IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hP1_irr.ne_zero))
      simpa [show insert (0 : Fin 4) ({1, 2, 3} : Finset (Fin 4)) = {0, 1, 2, 3} by decide] using
        properCut4_poly4 cs ⊥ {1, 2, 3} 0 (by decide) (by simpa using dimLE4_bot) P1 (by simpa [cs] using hP1_cap) hr
    have hbot : mixedDeg4 cs ⊥ {0, 1, 2, 3} = (I4 x yN E0 E1 : ℚ) := by
      simpa [cs, show ({0, 1, 2, 3} : Finset (Fin 4)) = Finset.univ by decide] using mixedDeg4_bot_eq_I4 cs hch_cs
    have hI4_lin : (I4 x yN E0 E1 : ℚ) = (N : ℚ) * (I4 x y E0 E1 : ℚ) + (I4 x unitClass4 E0 E1 : ℚ) := by
      have hZ : I4 x yN E0 E1 = (N : ℤ) * I4 x y E0 E1 + I4 x unitClass4 E0 E1 := by
        rw [I4_symm01 x yN, I4_add_left, I4_scale_left, I4_symm01 y x, I4_symm01 unitClass4 x]
      exact_mod_cast hZ
    dsimp only [id] at hstep1
    linarith [hstep1, hstep2, hstep3, hbot, hI4_lin]
  by_contra hgt; push Not at hgt
  set S_val := ∑ S ∈ Surfs, (W S : ℚ) * mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1}
  set diff := S_val - (I4 x y E0 E1 : ℚ)
  have hdiff_pos : 0 < diff := sub_pos.mpr hgt
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((I4 x unitClass4 E0 E1 : ℚ) / diff)
  let N := max N0 1
  have hN_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast le_max_right N0 1
  have hN_gt : (I4 x unitClass4 E0 E1 : ℚ) / diff < (N : ℚ) :=
    hN0.trans_le (by exact_mod_cast le_max_left N0 1)
  have hmul : (I4 x unitClass4 E0 E1 : ℚ) < (N : ℚ) * diff := by
    have := (div_lt_iff₀ hdiff_pos).mp hN_gt; linarith
  have hbd := hstepN N (le_max_right N0 1)
  dsimp only [S_val, diff] at hmul
  linarith

lemma sum_surfs_mixedDeg4_le_I4 {x y E0 E1 : Class4}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hE0 : Chamber4 E0.1) (hE1 : Chamber4 E1.1)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 x) (hP2_cap : HasCap4 P2 y)
    (Surfs : Finset (Ideal Poly4))
    (hSurfs : ∀ S ∈ Surfs, (Ideal.span {P1, P2}).IsMinimalPrime S) :
    ∑ S ∈ Surfs, mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1} ≤ (I4 x y E0 E1 : ℚ) := by
  simpa using sum_surfs_weighted hx hy hE0 hE1 hP1_irr hndvd hP1_cap hP2_cap
    Surfs hSurfs (fun _ => 1) (fun S hS => by simpa using one_le_lengthAt4 (hSurfs S hS))

/-- Helper: every minimal prime `S` of `Ideal.span {P1, P2}` (with `P1` irreducible, `¬ P1 ∣ P2`)
has exact dimension 2 (`DimLE4 S 2 ∧ ¬ DimLE4 S 1`). -/
lemma minimalPrime_pair_dim2 {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    {S : Ideal Poly4} (hmin : (Ideal.span {P1, P2}).IsMinimalPrime S) :
    DimLE4 S 2 ∧ ¬ DimLE4 S 1 := by
  have hP1_prime : (Ideal.span {P1}).IsPrime :=
    (Ideal.span_singleton_prime hP1_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP1_irr)
  have hP2_not : P2 ∉ Ideal.span {P1} := fun h => hndvd (Ideal.mem_span_singleton.mp h)
  have hdeg0 : (MvPolynomial.affineHilbertPolynomial (ext5 (⊥ : Ideal Poly4))).natDegree = 4 := by
    rw [Koala7000.StaticDiff.natDegree_affineHilbertPolynomial_ext5_eq,
      MvPolynomial.natDegree_affineHilbertPolynomial_bot]
    simp
  have hmin1 : ((⊥ : Ideal Poly4) ⊔ Ideal.span {P1}).IsMinimalPrime (Ideal.span {P1}) := by
    rw [bot_sup_eq]
    exact ⟨⟨hP1_prime, le_rfl⟩, fun _ hQ _ => hQ.2⟩
  have hbot_prime : (⊥ : Ideal Poly4).IsPrime :=
    ⟨by simp, fun {a b} h => by simpa using mul_eq_zero.mp (by simpa using h)⟩
  have hdeg1 := natDegree_ext5_principalCut hbot_prime
    (by simpa using hP1_irr.ne_zero : P1 ∉ (⊥ : Ideal Poly4)) hmin1
  have hspan_eq : Ideal.span {P1, P2} = Ideal.span {P1} ⊔ Ideal.span {P2} := by
    rw [Ideal.span_insert, sup_comm]
  rw [hspan_eq] at hmin
  have hdeg2 := natDegree_ext5_principalCut hP1_prime hP2_not hmin
  have hdegS : (MvPolynomial.affineHilbertPolynomial (ext5 S)).natDegree = 2 := by omega
  rw [dimLE4_iff_hilbert_le hmin.isPrime.ne_top, dimLE4_iff_hilbert_le hmin.isPrime.ne_top]
  omega

/-- Helper: every minimal prime `C` of `S ⊔ Ideal.span {D}` (with `S` prime of exact dim 2, `D ∉ S`)
has exact dimension 1 (`DimLE4 C 1 ∧ ¬ DimLE4 C 0`). -/
lemma minimalPrime_surfCut_dim1 {S C : Ideal Poly4} (hP : S.IsPrime) (hdim2 : DimLE4 S 2)
    (hnd1 : ¬ DimLE4 S 1) {D : Poly4} (hprop : D ∉ S)
    (hmin : (S ⊔ Ideal.span {D}).IsMinimalPrime C) :
    DimLE4 C 1 ∧ ¬ DimLE4 C 0 := by
  have hdegS : (MvPolynomial.affineHilbertPolynomial (ext5 S)).natDegree = 2 := by
    rw [dimLE4_iff_hilbert_le hP.ne_top] at hdim2 hnd1; omega
  have hdegC := natDegree_ext5_principalCut hP hprop hmin
  rw [dimLE4_iff_hilbert_le hmin.isPrime.ne_top, dimLE4_iff_hilbert_le hmin.isPrime.ne_top]
  omega

lemma lamMode1_mono_k {kM k : ℕ} {L0 : Cap4} (hk : kM ≤ k) :
    lamMode1 T7014 kM L0 ≤ lamMode1 T7014 k L0 := by
  unfold lamMode1
  exact Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.add_le_add_left hk n7014) _))
    (Nat.mul_le_mul_right _ hk)

lemma Kcost1_mono_k {kM k : ℕ} {L0 : Cap4} (hk : kM ≤ k)
    (hguard : 1000 * lamMode1 T7014 k L0 < 129 * p7000) :
    Kcost1 T7014 kM L0 ≤ Kcost1 T7014 k L0 := by
  unfold Kcost1
  dsimp only
  set l1 : ℕ := lamMode1 T7014 kM L0
  set l2 : ℕ := lamMode1 T7014 k L0
  set n1 : ℕ := p7000 - 4 * l1
  set n2 : ℕ := p7000 - 4 * l2
  have hlam : l1 ≤ l2 := lamMode1_mono_k hk
  have h4l2 : 4 * l2 < p7000 := by omega
  have hn_le : n2 ≤ n1 := Nat.sub_le_sub_left (Nat.mul_le_mul_left 4 hlam) p7000
  have hn2_pos : 0 < n2 := Nat.sub_pos_of_lt h4l2
  have hn1_pos : 0 < n1 := lt_of_lt_of_le hn2_pos hn_le
  apply max_le_max_left
  have h1sq : 0 < n1 * n1 := Nat.mul_pos hn1_pos hn1_pos
  have h2sq : 0 < n2 * n2 := Nat.mul_pos hn2_pos hn2_pos
  have hcross : (80000 * p7000 * (p7000 + 4 * l1)) * (n2 * n2) ≤
      (80000 * p7000 * (p7000 + 4 * l2)) * (n1 * n1) := by
    have hnum : p7000 + 4 * l1 ≤ p7000 + 4 * l2 := by omega
    have hsq : n2 * n2 ≤ n1 * n1 := Nat.mul_le_mul hn_le hn_le
    have h3 : (p7000 + 4 * l1) * (n2 * n2) ≤ (p7000 + 4 * l2) * (n1 * n1) :=
      Nat.mul_le_mul hnum hsq
    calc (80000 * p7000 * (p7000 + 4 * l1)) * (n2 * n2)
        = (80000 * p7000) * ((p7000 + 4 * l1) * (n2 * n2)) := by ring
      _ ≤ (80000 * p7000) * ((p7000 + 4 * l2) * (n1 * n1)) := Nat.mul_le_mul_left _ h3
      _ = (80000 * p7000 * (p7000 + 4 * l2)) * (n1 * n1) := by ring
  set M2 := 80000 * p7000 * (p7000 + 4 * l2)
  set m2 := n2 * n2
  have hm2_pos : 0 < m2 := h2sq
  set q2 := (M2 + m2 - 1) / m2
  have hq2_ge : M2 ≤ q2 * m2 := by
    have h1 := Nat.div_add_mod (M2 + m2 - 1) m2
    have h2 := Nat.mod_lt (M2 + m2 - 1) hm2_pos
    rw [mul_comm] at h1
    change q2 * m2 + (M2 + m2 - 1) % m2 = M2 + m2 - 1 at h1
    omega
  have hmul1 : (80000 * p7000 * (p7000 + 4 * l1)) * m2 ≤ q2 * (n1 * n1) * m2 := by
    have h4 : M2 * (n1 * n1) ≤ q2 * m2 * (n1 * n1) := Nat.mul_le_mul_right _ hq2_ge
    calc (80000 * p7000 * (p7000 + 4 * l1)) * m2 ≤ M2 * (n1 * n1) := hcross
      _ ≤ q2 * m2 * (n1 * n1) := h4
      _ = q2 * (n1 * n1) * m2 := by ring
  have hmul2 : 80000 * p7000 * (p7000 + 4 * l1) ≤ q2 * (n1 * n1) :=
    Nat.le_of_mul_le_mul_right hmul1 h2sq
  rw [Nat.div_le_iff_le_mul_add_pred h1sq]
  have hsub : 80000 * p7000 * (p7000 + 4 * l1) + n1 * n1 - 1 =
      80000 * p7000 * (p7000 + 4 * l1) + (n1 * n1 - 1) := by omega
  rw [hsub, mul_comm (n1 * n1) q2]; exact Nat.add_le_add_right hmul2 (n1 * n1 - 1)

lemma Cstat_mono_mid {kM k : ℕ} (hkM_lo : 131071 ≤ kM) (hkM_hi : kM ≤ 135235) (hk : kM ≤ k) :
    Cstat kM ≤ Cstat k := by
  have hC_eq : Cstat kM = 4 * kM := by
    unfold Cstat
    refine max_eq_left ?_
    have hT : T7000 = 178953 := rfl
    have hdiff : n7000 - T7000 = 83191 := by decide
    have hd : 0 < T7000 - kM := by rw [hT]; omega
    have hdiv : (2 * kM * (n7000 - T7000) + (T7000 - kM) - 1) / (T7000 - kM) ≤ 4 * kM - 2 := by
      rw [Nat.div_le_iff_le_mul_add_pred hd]
      have hmul : (4 * kM - 2) * 43718 ≤ (4 * kM - 2) * (T7000 - kM) :=
        Nat.mul_le_mul_left _ (by rw [hT]; omega)
      have hbound : 2 * kM * (n7000 - T7000) ≤ (4 * kM - 2) * 43718 := by
        rw [hdiff]
        have h1 : 2 * kM * 83191 + 87436 ≤ 4 * kM * 43718 := by
          have hA : 2 * kM * 83191 = 166382 * kM := by ring
          have hB : 4 * kM * 43718 = 174872 * kM := by ring
          rw [hA, hB]
          have hC : 87436 ≤ 8490 * kM :=
            le_trans (by decide : 87436 ≤ 8490 * 131071) (Nat.mul_le_mul_left 8490 hkM_lo)
          calc 166382 * kM + 87436 ≤ 166382 * kM + 8490 * kM := Nat.add_le_add_left hC _
            _ = 174872 * kM := by ring
        have h2 : (4 * kM - 2) * 43718 + 87436 = 4 * kM * 43718 := by
          calc (4 * kM - 2) * 43718 + 87436
              = (4 * kM - 2) * 43718 + 2 * 43718 := rfl
            _ = (4 * kM - 2 + 2) * 43718 := (Nat.add_mul _ _ _).symm
            _ = 4 * kM * 43718 := by rw [Nat.sub_add_cancel (by omega)]
        exact Nat.le_of_add_le_add_right (h1.trans_eq h2.symm)
      have hle : 2 * kM * (n7000 - T7000) ≤ (4 * kM - 2) * (T7000 - kM) := hbound.trans hmul
      have hsub : 2 * kM * (n7000 - T7000) + (T7000 - kM) - 1 =
          2 * kM * (n7000 - T7000) + (T7000 - kM - 1) := by omega
      rw [hsub, mul_comm (T7000 - kM) (4 * kM - 2)]; exact Nat.add_le_add_right hle _
    omega
  rw [hC_eq]; exact le_trans (Nat.mul_le_mul_left 4 hk) (le_max_left _ _)

lemma cpConst_mono_mid {kM k : ℕ} (hkM_hi : kM ≤ 135235) :
    cpConst kM ≤ cpConst k := by
  have hcp_eq : cpConst kM = 587255 := by
    unfold cpConst
    refine max_eq_left (max_le (by omega) ?_)
    have hT : T7000 = 178953 := rfl
    have hdiff : n7000 - T7000 = 83191 := by decide
    have hd : 0 < T7000 - kM := by rw [hT]; omega
    have hdiv : ((2 * kM + 8) * (n7000 - T7000) + (T7000 - kM) - 1) / (T7000 - kM) ≤ 587243 := by
      rw [Nat.div_le_iff_le_mul_add_pred hd]
      have hmul : 587243 * 43718 ≤ 587243 * (T7000 - kM) :=
        Nat.mul_le_mul_left _ (by rw [hT]; omega)
      have hbound : (2 * kM + 8) * (n7000 - T7000) ≤ 587243 * 43718 := by
        rw [hdiff]
        exact (Nat.mul_le_mul_right 83191 (show 2 * kM + 8 ≤ 2 * 135235 + 8 by omega)).trans (by decide)
      have hle : (2 * kM + 8) * (n7000 - T7000) ≤ 587243 * (T7000 - kM) := hbound.trans hmul
      have hsub : (2 * kM + 8) * (n7000 - T7000) + (T7000 - kM) - 1 =
          (2 * kM + 8) * (n7000 - T7000) + (T7000 - kM - 1) := by omega
      rw [hsub, mul_comm (T7000 - kM) 587243]; exact Nat.add_le_add_right hle _
    omega
  rw [hcp_eq]; exact le_max_left _ _


end

end Koala7014.CascadePair
