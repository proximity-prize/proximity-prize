import ProximityPrize.SubmissionLower.FloorBeforeFrob7000

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Four-Cap Mode-1 Two-Donor Decoupled Cascade (`CascadePair7014.lean`)

Upgrades the two-donor decoupled cascade pair theorem `(26.C)` to KoalaBear `70.20` bits
(`T = 179225`, `H = 34765`, `1101 ≤ M.overhead ≤ 3578`), using:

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
  hasCap4_specFrob curveFull_iff_forall_hasseDeriv_mem surface_cycle_mult_gen surface_25V_exc_gen surface_26F_good_gen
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

/-- At order zero every curve already belongs to the first cut. Only the second
donor is needed to control curves where a Hasse derivative does not vanish. -/
def pairDcl (C0 : Cap4) (B0 g0 : ℕ) (C1 : Cap4) (B1 : ℕ) : Class4 :=
  let r0 := g0 + 1
  if g0 = 0 then (C1, B1 * (p7000 + 1)) else
    (maxCap4 (scaleCap4 r0 C0) C1, max (r0 * (B0 + (B0 - 1) * p7000)) (B1 * (p7000 + 1)))

private theorem chamber_pairDcl {C0 C1 : Cap4} {B0 g0 B1 : ℕ}
    (hC0 : Chamber4 C0) (hC1 : Chamber4 C1) :
    Chamber4 (pairDcl C0 B0 g0 C1 B1).1 := by
  unfold pairDcl
  dsimp only
  split
  · exact hC1
  · exact chamber4_max (chamber4_scale hC0 (g0 + 1)) hC1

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
  (C1, B1 + (B1 / r1) * r1 * p7000)

/-- Exact computable guard predicate for a 4-cap Mode-1 pair step with comparison caps `(xbar, ybar)`. -/
def pairGuardsBool (k : ℕ) (xbar ybar : Class4) (C0 : Cap4) (B0 g0 : ℕ) (C1 : Cap4) (B1 g1 : ℕ) : Bool :=
  let L0 := pairL0 xbar.1 ybar.1 C0
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, B1)
  decide (1 ≤ max g0 1) &&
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
  let R1 : Class4 := (C1, B1)
  let Dcl := pairDcl C0 B0 g0 C1 B1
  let N := pairN k xbar.1 ybar.1 C0 B0 g0 C1 B1
  let A1hat := pairA1hat C1 B1 g1
  let b0n := if g0 = 0 then 1 else max g0 (2 * B0 - 2)
  let b1n := max g1 (2 * B1 - 2)
  let den := r0 * r1 * (max g0 1) * g1 * 10000
  fun i =>
    let z := eAxis i
    let off := (I4 z ybar J0Class4 J0Class4 + I4 z ybar J0Class4 Y0Class4 +
      (p7000 : ℤ) * I4 z ybar J0Class4 UClass4 + (Cstat k : ℤ) * I4 z ybar UClass4 (xbar.1, 0) +
      I4 z ybar A0 J0Class4 + I4 z ybar A0 UClass4).toNat
    let num := (I4 z ybar A0 Dcl).toNat * (r1 * (max g0 1) * g1 * 10000) +
      (I4 z ybar A1hat (N, 0)).toNat * (r0 * (max g0 1) * g1) +
      ((b0n * g1 * (I4 z ybar R0 (L0, 0)).toNat + b1n * (max g0 1) * (I4 z ybar R1 (L0, 0)).toNat) * K) * (r0 * r1)
    off + (num + den - 1) / den

/-- Bounds for a second donor with independent ordinary and Frobenius degrees. -/
def pairDclI (C0 : Cap4) (B0 g0 : ℕ) (C1 : Cap4) (B1 Az : ℕ) : Class4 :=
  let r0 := g0 + 1
  if g0 = 0 then (C1, Az + B1 * p7000) else
    (maxCap4 (scaleCap4 r0 C0) C1, max (r0 * (B0 + (B0 - 1) * p7000)) (Az + B1 * p7000))

private theorem chamber_pairDclI {C0 C1 : Cap4} {B0 g0 B1 Az : ℕ}
    (hC0 : Chamber4 C0) (hC1 : Chamber4 C1) :
    Chamber4 (pairDclI C0 B0 g0 C1 B1 Az).1 := by
  unfold pairDclI
  dsimp only
  split
  · exact hC1
  · exact chamber4_max (chamber4_scale hC0 (g0 + 1)) hC1


def pairNI (k : ℕ) (p q C0 : Cap4) (B0 g0 : ℕ) (C1 : Cap4) (B1 Az : ℕ) : Cap4 :=
  let L0 := pairL0 p q C0
  let K := Kcost1 T7014 k L0
  let Djet := (pairDclI C0 B0 g0 C1 B1 Az).1
  env4 ((K : ℤ) * L0.1 - 10000 * Djet.1)
       ((K : ℤ) * L0.2.1 - 10000 * Djet.2.1)
       ((K : ℤ) * L0.2.2.1 - 10000 * Djet.2.2.1)
       ((K : ℤ) * L0.2.2.2 - 10000 * Djet.2.2.2)


def pairA1hatI (C1 : Cap4) (B1 g1 Az : ℕ) : Class4 :=
  let r1 := g1 + 1
  (C1, Az + (B1 / r1) * r1 * p7000)


def pairGuardsIBool (k : ℕ) (xbar ybar : Class4) (C0 : Cap4) (B0 g0 : ℕ) (C1 : Cap4) (B1 g1 Az : ℕ) : Bool :=
  let L0 := pairL0 xbar.1 ybar.1 C0
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, Az)
  decide (1 ≤ max g0 1) &&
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


def pairRatesINat (k : ℕ) (xbar ybar : Class4) (C0 : Cap4) (B0 g0 : ℕ) (C1 : Cap4) (B1 g1 Az : ℕ) : Fin 5 → ℕ :=
  let r0 := g0 + 1
  let r1 := g1 + 1
  let L0 := pairL0 xbar.1 ybar.1 C0
  let K := Kcost1 T7014 k L0
  let A0 : Class4 := (C0, B0 * (p7000 + 1))
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, Az)
  let Dcl := pairDclI C0 B0 g0 C1 B1 Az
  let N := pairNI k xbar.1 ybar.1 C0 B0 g0 C1 B1 Az
  let A1hat := pairA1hatI C1 B1 g1 Az
  let b0n := if g0 = 0 then 1 else max g0 (2 * B0 - 2)
  let b1n := max g1 (2 * B1 - 2)
  let den := r0 * r1 * (max g0 1) * g1 * 10000
  fun i =>
    let z := eAxis i
    let off := (I4 z ybar J0Class4 J0Class4 + I4 z ybar J0Class4 Y0Class4 +
      (p7000 : ℤ) * I4 z ybar J0Class4 UClass4 + (Cstat k : ℤ) * I4 z ybar UClass4 (xbar.1, 0) +
      I4 z ybar A0 J0Class4 + I4 z ybar A0 UClass4).toNat
    let num := (I4 z ybar A0 Dcl).toNat * (r1 * (max g0 1) * g1 * 10000) +
      (I4 z ybar A1hat (N, 0)).toNat * (r0 * (max g0 1) * g1) +
      ((b0n * g1 * (I4 z ybar R0 (L0, 0)).toNat + b1n * (max g0 1) * (I4 z ybar R1 (L0, 0)).toNat) * K) * (r0 * r1)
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
  let R1 : Class4 := (C1, B1)
  let Dcl := pairDcl C0 B0 g0 C1 B1
  let N := pairN k xbar.1 ybar.1 C0 B0 g0 C1 B1
  let A1hat := pairA1hat C1 B1 g1
  let b0n := if g0 = 0 then 1 else max g0 (2 * B0 - 2)
  let b1n := max g1 (2 * B1 - 2)
  let den := r0 * r1 * (max g0 1) * g1 * 10000
  fun i j =>
    let xi := eAxis i
    let yj := eAxis j
    let off : ℤ := I4 xi yj J0Class4 J0Class4 + I4 xi yj J0Class4 Y0Class4 +
      (p7000 : ℤ) * I4 xi yj J0Class4 UClass4 + (Cstat k : ℤ) * I4 xi yj UClass4 (xbar.1, 0) +
      I4 xi yj A0 J0Class4 + I4 xi yj A0 UClass4
    let num : ℤ := I4 xi yj A0 Dcl * ((r1 * (max g0 1) * g1 * 10000 : ℕ) : ℤ) +
      I4 xi yj A1hat (N, 0) * ((r0 * (max g0 1) * g1 : ℕ) : ℤ) +
      (((b0n * g1 : ℕ) : ℤ) * I4 xi yj R0 (L0, 0) + ((b1n * (max g0 1) : ℕ) : ℤ) * I4 xi yj R1 (L0, 0)) *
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
  let R1 : Class4 := (C1, B1)
  let Dcl := pairDcl C0 B0 g0 C1 B1
  let N := pairN k xbar.1 ybar.1 C0 B0 g0 C1 B1
  let A1hat := pairA1hat C1 B1 g1
  let beta0 : ℚ := max (1 : ℚ) (((2 * B0 : ℚ) - 2) / (g0 : ℚ))
  let beta1 : ℚ := max (1 : ℚ) (((2 * B1 : ℚ) - 2) / (g1 : ℚ))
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

theorem pairCostQ_mono_y {k : ℕ} {x y ybar xbar : Class4} {C0 C1 : Cap4} {B0 g0 B1 g1 : ℕ}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hybar : Chamber4 ybar.1) (hxbar : Chamber4 xbar.1)
    (hC0 : Chamber4 C0) (hC1 : Chamber4 C1) (hle_y : leClass4 y ybar) :
    pairCostQ k x y xbar ybar C0 B0 g0 C1 B1 g1 ≤
      pairCostQ k x ybar xbar ybar C0 B0 g0 C1 B1 g1 := by
  unfold pairCostQ
  dsimp only
  have hL0 : Chamber4 (pairL0 xbar.1 ybar.1 C0) := chamber4_env4 _ _ _ _
  have hDcl : Chamber4 (pairDcl C0 B0 g0 C1 B1).1 := chamber_pairDcl hC0 hC1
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
  have h10 := hI (C1, B1) (pairL0 xbar.1 ybar.1 C0, 0) hC1 hL0
  have hb0_nn : 0 ≤ max (1 : ℚ) (((2 * B0 : ℚ) - 2) / (g0 : ℚ)) := le_trans (by norm_num) (le_max_left _ _)
  have hb1_nn : 0 ≤ max (1 : ℚ) (((2 * B1 : ℚ) - 2) / (g1 : ℚ)) := le_trans (by norm_num) (le_max_left _ _)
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
    (hg0 : 1 ≤ max g0 1) (hg1 : 1 ≤ g1) (hB0 : 1 ≤ B0) (hB1 : 1 ≤ B1) :
    pairCostQ k x ybar xbar ybar C0 B0 g0 C1 B1 g1 ≤
      ∑ i : Fin 5, (pairRatesNat k xbar ybar C0 B0 g0 C1 B1 g1 i : ℚ) * (coord5 x i : ℚ) := by
  let r0 := g0 + 1
  let r1 := g1 + 1
  let L0 := pairL0 xbar.1 ybar.1 C0
  let K := Kcost1 T7014 k L0
  let A0 : Class4 := (C0, B0 * (p7000 + 1))
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, B1)
  let Dcl := pairDcl C0 B0 g0 C1 B1
  let N := pairN k xbar.1 ybar.1 C0 B0 g0 C1 B1
  let A1hat := pairA1hat C1 B1 g1
  let b0n := if g0 = 0 then 1 else max g0 (2 * B0 - 2)
  let b1n := max g1 (2 * B1 - 2)
  let den := r0 * r1 * (max g0 1) * g1 * 10000
  have hden_pos : 0 < den := by dsimp only [den, r0, r1]; positivity
  have hL0_ch : Chamber4 L0 := chamber4_env4 _ _ _ _
  have hDcl_ch : Chamber4 Dcl.1 := chamber_pairDcl hC0 hC1
  have hN_ch : Chamber4 N := chamber4_env4 _ _ _ _
  have hb0 : max (1 : ℚ) (((2 * B0 : ℚ) - 2) / (g0 : ℚ)) =
      (b0n : ℚ) / ((max g0 1 : ℕ) : ℚ) := by
    by_cases h : g0 = 0
    · simp [b0n, h]
    · have h1 : 1 ≤ g0 := by omega
      simpa [b0n, h, max_eq_left h1] using beta_eq_div h1 hB0
  have hb1 := beta_eq_div hg1 hB1
  have hterm : ∀ i : Fin 5,
      let z := eAxis i
      (I4 z ybar J0Class4 J0Class4 : ℚ) + (I4 z ybar J0Class4 Y0Class4 : ℚ) +
        (p7000 : ℚ) * (I4 z ybar J0Class4 UClass4 : ℚ) +
        (Cstat k : ℚ) * (I4 z ybar UClass4 (xbar.1, 0) : ℚ) +
        (I4 z ybar A0 J0Class4 : ℚ) + (I4 z ybar A0 UClass4 : ℚ) +
        (I4 z ybar A0 Dcl : ℚ) / (r0 : ℚ) +
        (I4 z ybar A1hat (N, 0) : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
        (K : ℚ) / 10000 * ((b0n : ℚ) / ((max g0 1 : ℕ) : ℚ) * (I4 z ybar R0 (L0, 0) : ℚ) +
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
    let num := (I4 z ybar A0 Dcl).toNat * (r1 * (max g0 1) * g1 * 10000) +
      (I4 z ybar A1hat (N, 0)).toNat * (r0 * (max g0 1) * g1) +
      ((b0n * g1 * (I4 z ybar R0 (L0, 0)).toNat + b1n * (max g0 1) * (I4 z ybar R1 (L0, 0)).toNat) * K) * (r0 * r1)
    have hoff_eq : (off : ℚ) = (I4 z ybar J0Class4 J0Class4 : ℚ) + (I4 z ybar J0Class4 Y0Class4 : ℚ) +
        (p7000 : ℚ) * (I4 z ybar J0Class4 UClass4 : ℚ) +
        (Cstat k : ℚ) * (I4 z ybar UClass4 (xbar.1, 0) : ℚ) +
        (I4 z ybar A0 J0Class4 : ℚ) + (I4 z ybar A0 UClass4 : ℚ) := by
      dsimp only [off]; rw [hcastZ _ hoff_nn]; push_cast; ring
    have hfrac_eq : (I4 z ybar A0 Dcl : ℚ) / (r0 : ℚ) +
        (I4 z ybar A1hat (N, 0) : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
        (K : ℚ) / 10000 * ((b0n : ℚ) / ((max g0 1 : ℕ) : ℚ) * (I4 z ybar R0 (L0, 0) : ℚ) +
          (b1n : ℚ) / (g1 : ℚ) * (I4 z ybar R1 (L0, 0) : ℚ)) = (num : ℚ) / (den : ℚ) := by
      dsimp only [num, den]
      rw [← hcastZ _ hnn7, ← hcastZ _ hnn8, ← hcastZ _ hnn9, ← hcastZ _ hnn10]
      have hr0 : (r0 : ℚ) ≠ 0 := by positivity
      have hr1 : (r1 : ℚ) ≠ 0 := by positivity
      have hg0' : (max (g0 : ℚ) 1) ≠ 0 := by positivity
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
           (K : ℚ) / 10000 * ((b0n : ℚ) / ((max g0 1 : ℕ) : ℚ) * (I4 z ybar R0 (L0, 0) : ℚ) +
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
    (hg0 : 1 ≤ max g0 1) (hg1 : 1 ≤ g1) (hB0 : 1 ≤ B0) (hB1 : 1 ≤ B1) :
    pairCostQ k x y xbar ybar C0 B0 g0 C1 B1 g1 ≤
      ∑ i : Fin 5, (∑ j : Fin 5, (pairMatInt k xbar ybar C0 B0 g0 C1 B1 g1 i j : ℚ) * (coord5 y j : ℚ)) *
        (coord5 x i : ℚ) := by
  let r0 := g0 + 1
  let r1 := g1 + 1
  let L0 := pairL0 xbar.1 ybar.1 C0
  let K := Kcost1 T7014 k L0
  let A0 : Class4 := (C0, B0 * (p7000 + 1))
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, B1)
  let Dcl := pairDcl C0 B0 g0 C1 B1
  let N := pairN k xbar.1 ybar.1 C0 B0 g0 C1 B1
  let A1hat := pairA1hat C1 B1 g1
  let b0n := if g0 = 0 then 1 else max g0 (2 * B0 - 2)
  let b1n := max g1 (2 * B1 - 2)
  let den := r0 * r1 * (max g0 1) * g1 * 10000
  have hden_pos : 0 < den := by dsimp only [den, r0, r1]; positivity
  have hb0 : max (1 : ℚ) (((2 * B0 : ℚ) - 2) / (g0 : ℚ)) =
      (b0n : ℚ) / ((max g0 1 : ℕ) : ℚ) := by
    by_cases h : g0 = 0
    · simp [b0n, h]
    · have h1 : 1 ≤ g0 := by omega
      simpa [b0n, h, max_eq_left h1] using beta_eq_div h1 hB0
  have hb1 := beta_eq_div hg1 hB1
  let exactEntry (i j : Fin 5) : ℚ :=
    let xi := eAxis i; let yj := eAxis j
    (I4 xi yj J0Class4 J0Class4 : ℚ) + (I4 xi yj J0Class4 Y0Class4 : ℚ) +
      (p7000 : ℚ) * (I4 xi yj J0Class4 UClass4 : ℚ) +
      (Cstat k : ℚ) * (I4 xi yj UClass4 (xbar.1, 0) : ℚ) +
      (I4 xi yj A0 J0Class4 : ℚ) + (I4 xi yj A0 UClass4 : ℚ) +
      (I4 xi yj A0 Dcl : ℚ) / (r0 : ℚ) +
      (I4 xi yj A1hat (N, 0) : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
      (K : ℚ) / 10000 * ((b0n : ℚ) / ((max g0 1 : ℕ) : ℚ) * (I4 xi yj R0 (L0, 0) : ℚ) +
        (b1n : ℚ) / (g1 : ℚ) * (I4 xi yj R1 (L0, 0) : ℚ))
  have hentry_le : ∀ i j : Fin 5,
      exactEntry i j ≤ (pairMatInt k xbar ybar C0 B0 g0 C1 B1 g1 i j : ℚ) := fun i j => by
    let xi := eAxis i; let yj := eAxis j
    let off : ℤ := I4 xi yj J0Class4 J0Class4 + I4 xi yj J0Class4 Y0Class4 +
      (p7000 : ℤ) * I4 xi yj J0Class4 UClass4 + (Cstat k : ℤ) * I4 xi yj UClass4 (xbar.1, 0) +
      I4 xi yj A0 J0Class4 + I4 xi yj A0 UClass4
    let num : ℤ := I4 xi yj A0 Dcl * ((r1 * (max g0 1) * g1 * 10000 : ℕ) : ℤ) +
      I4 xi yj A1hat (N, 0) * ((r0 * (max g0 1) * g1 : ℕ) : ℤ) +
      (((b0n * g1 : ℕ) : ℤ) * I4 xi yj R0 (L0, 0) + ((b1n * (max g0 1) : ℕ) : ℤ) * I4 xi yj R1 (L0, 0)) *
        ((K * r0 * r1 : ℕ) : ℤ)
    have hfrac : (I4 xi yj A0 Dcl : ℚ) / (r0 : ℚ) +
        (I4 xi yj A1hat (N, 0) : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
        (K : ℚ) / 10000 * ((b0n : ℚ) / ((max g0 1 : ℕ) : ℚ) * (I4 xi yj R0 (L0, 0) : ℚ) +
          (b1n : ℚ) / (g1 : ℚ) * (I4 xi yj R1 (L0, 0) : ℚ)) = (num : ℚ) / (den : ℚ) := by
      have hr0 : (r0 : ℚ) ≠ 0 := by positivity
      have hr1 : (r1 : ℚ) ≠ 0 := by positivity
      have hg0' : (max (g0 : ℚ) 1) ≠ 0 := by positivity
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
  have hD_ch : Chamber4 Dcl.1 := chamber_pairDcl hC0 hC1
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
    (I4 p1 p2 c (C1, B1) : ℚ) / ((g1 + 1 : ℕ) : ℚ) +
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
    {S : Ideal Poly4} (hmin : (Ideal.span {P1, P2}).IsMinimalPrime S) :
    ∀ N : ℕ, (N : ℕ∞) ≤ LengthAt4 (Ideal.span {P1, P2 ^ N}) S hmin.isPrime := by
  have hP1_prime : (Ideal.span {P1}).IsPrime :=
    (Ideal.span_singleton_prime hP1_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP1_irr)
  have hP2_not : P2 ∉ Ideal.span {P1} := fun h => hndvd (Ideal.mem_span_singleton.mp h)
  have h1 : (1 : ℕ∞) ≤ LengthAt4 (Ideal.span {P1, P2}) S hmin.isPrime := one_le_lengthAt4 hmin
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
    rw [hlen_eq, Nat.cast_add, Nat.cast_one, add_comm]
    exact add_le_add h1 ih

/-- **Unconditional 4-Cap Surface Degree Sum Bound (`sum_surfs_mixedDeg4_le_I4`):**
For ANY `Chamber4` classes `x, y, E0, E1` (with ZERO `CoversCoords4` or `u_y ≥ 1` hypothesis!),
irreducible `P1` with `¬ (P1 ∣ P2)`, `HasCap4 P1 x`, `HasCap4 P2 y`, and any `Surfs` of minimal
primes of `Ideal.span {P1, P2}`,
`∑ S ∈ Surfs, mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1} ≤ I4 x y E0 E1`. -/
lemma sum_surfs_mixedDeg4_le_I4 {x y E0 E1 : Class4}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hE0 : Chamber4 E0.1) (hE1 : Chamber4 E1.1)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 x) (hP2_cap : HasCap4 P2 y)
    (Surfs : Finset (Ideal Poly4))
    (hSurfs : ∀ S ∈ Surfs, (Ideal.span {P1, P2}).IsMinimalPrime S) :
    ∑ S ∈ Surfs, mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1} ≤ (I4 x y E0 E1 : ℚ) := by
  have hP1_prime : (Ideal.span {P1}).IsPrime :=
    (Ideal.span_singleton_prime hP1_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP1_irr)
  have hP2_not : P2 ∉ Ideal.span {P1} := fun h => hndvd (Ideal.mem_span_singleton.mp h)
  have hdim_P1 : DimLE4 (Ideal.span {P1}) 3 := by
    have hr : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) P1) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hP1_irr.ne_zero))
    simpa using dimLE4_after_section hr dimLE4_bot
  -- For every `N ≥ 1`, apply `cycleComparison4_poly4` to `(P1, P2^N)` with `y_N = N*y + unitClass4`!
  have hstepN : ∀ N : ℕ, 1 ≤ N →
      (N : ℚ) * (∑ S ∈ Surfs, mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1}) ≤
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
    have hsum_eq : (N : ℚ) * (∑ S ∈ Surfs, mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1}) =
        ∑ S ∈ Surfs, (N : ℚ) * mixedDeg4 cs S {2, 3} := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      congr 1
      exact mixedDeg4_surf_indep (dimLE4_of_le (hSurfsN S hS).le hdim_12N) hE0 hE1 hx hyN_ch hcov_xyN
    rw [hsum_eq]
    have hstep1 := cycleComparison4_poly4 hcov_cs (Ideal.span {P1, P2 ^ N}) {2, 3} (by simpa using hdim_12N)
      Surfs id (fun _ => N) (Set.injOn_id _)
      (fun S hS => ⟨hSurfsN S hS, lengthAt4_pow_ge hP1_irr hndvd (hSurfs S hS) N⟩)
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
  set S_val := ∑ S ∈ Surfs, mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1}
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
  set D : ℕ := 129 * p7000
  set n1 : ℕ := D - 1000 * lamMode1 T7014 kM L0
  set n2 : ℕ := D - 1000 * lamMode1 T7014 k L0
  have hlam : lamMode1 T7014 kM L0 ≤ lamMode1 T7014 k L0 := lamMode1_mono_k hk
  have hn_le : n2 ≤ n1 := Nat.sub_le_sub_left (Nat.mul_le_mul_left 1000 hlam) D
  have hn2_pos : 0 < n2 := Nat.sub_pos_of_lt hguard
  have hn1_pos : 0 < n1 := lt_of_lt_of_le hn2_pos hn_le
  apply max_le_max_left
  have h1sq : 0 < n1 * n1 := Nat.mul_pos hn1_pos hn1_pos
  have h2sq : 0 < n2 * n2 := Nat.mul_pos hn2_pos hn2_pos
  have hcross : (40000 * D * (D + n1)) * (n2 * n2) ≤ (40000 * D * (D + n2)) * (n1 * n1) := by
    have h1 : n2 * n2 ≤ n1 * n1 := Nat.mul_le_mul hn_le hn_le
    have h2 : n2 * (n1 * n2) ≤ n1 * (n1 * n2) := Nat.mul_le_mul_right _ hn_le
    have h3 : (D + n1) * (n2 * n2) ≤ (D + n2) * (n1 * n1) := by nlinarith
    calc (40000 * D * (D + n1)) * (n2 * n2) = (40000 * D) * ((D + n1) * (n2 * n2)) := by ring
      _ ≤ (40000 * D) * ((D + n2) * (n1 * n1)) := Nat.mul_le_mul_left _ h3
      _ = (40000 * D * (D + n2)) * (n1 * n1) := by ring
  set M2 := 40000 * D * (D + n2)
  set m2 := n2 * n2
  have hm2_pos : 0 < m2 := h2sq
  set q2 := (M2 + m2 - 1) / m2
  have hq2_ge : M2 ≤ q2 * m2 := by
    have h1 := Nat.div_add_mod (M2 + m2 - 1) m2
    have h2 := Nat.mod_lt (M2 + m2 - 1) hm2_pos
    rw [mul_comm] at h1
    change q2 * m2 + (M2 + m2 - 1) % m2 = M2 + m2 - 1 at h1
    omega
  have hmul1 : (40000 * D * (D + n1)) * m2 ≤ q2 * (n1 * n1) * m2 := by
    have h4 : M2 * (n1 * n1) ≤ q2 * m2 * (n1 * n1) := Nat.mul_le_mul_right _ hq2_ge
    calc (40000 * D * (D + n1)) * m2 ≤ M2 * (n1 * n1) := hcross
      _ ≤ q2 * m2 * (n1 * n1) := h4
      _ = q2 * (n1 * n1) * m2 := by ring
  have hmul2 : 40000 * D * (D + n1) ≤ q2 * (n1 * n1) := Nat.le_of_mul_le_mul_right hmul1 h2sq
  rw [Nat.div_le_iff_le_mul_add_pred h1sq]
  have hsub : 40000 * D * (D + n1) + n1 * n1 - 1 = 40000 * D * (D + n1) + (n1 * n1 - 1) := by omega
  rw [hsub, mul_comm (n1 * n1) q2]; exact Nat.add_le_add_right hmul2 (n1 * n1 - 1)

lemma Cstat_mono_mid {kM k : ℕ} (hkM_lo : 131071 ≤ kM) (hkM_hi : kM ≤ 134649) (hk : kM ≤ k) :
    Cstat kM ≤ Cstat k := by
  have hC_eq : Cstat kM = 4 * kM := by
    unfold Cstat
    refine max_eq_left ?_
    have hT : T7000 = 179225 := rfl
    have hdiff : n7000 - T7000 = 82919 := by decide
    have hd : 0 < T7000 - kM := by rw [hT]; omega
    have hdiv : (2 * kM * (n7000 - T7000) + (T7000 - kM) - 1) / (T7000 - kM) ≤ 4 * kM - 2 := by
      rw [Nat.div_le_iff_le_mul_add_pred hd]
      have hmul : (4 * kM - 2) * 44576 ≤ (4 * kM - 2) * (T7000 - kM) :=
        Nat.mul_le_mul_left _ (by rw [hT]; omega)
      have hbound : 2 * kM * (n7000 - T7000) ≤ (4 * kM - 2) * 44576 := by
        rw [hdiff]
        have h1 : 2 * kM * 82919 + 89152 ≤ 4 * kM * 44576 := by
          have hA : 2 * kM * 82919 = 165838 * kM := by ring
          have hB : 4 * kM * 44576 = 178304 * kM := by ring
          rw [hA, hB]
          have hC : 89152 ≤ 12466 * kM :=
            le_trans (by decide : 89152 ≤ 12466 * 131071) (Nat.mul_le_mul_left 12466 hkM_lo)
          calc 165838 * kM + 89152 ≤ 165838 * kM + 12466 * kM := Nat.add_le_add_left hC _
            _ = 178304 * kM := by ring
        have h2 : (4 * kM - 2) * 44576 + 89152 = 4 * kM * 44576 := by
          calc (4 * kM - 2) * 44576 + 89152
              = (4 * kM - 2) * 44576 + 2 * 44576 := rfl
            _ = (4 * kM - 2 + 2) * 44576 := (Nat.add_mul _ _ _).symm
            _ = 4 * kM * 44576 := by rw [Nat.sub_add_cancel (by omega)]
        exact Nat.le_of_add_le_add_right (h1.trans_eq h2.symm)
      have hle : 2 * kM * (n7000 - T7000) ≤ (4 * kM - 2) * (T7000 - kM) := hbound.trans hmul
      have hsub : 2 * kM * (n7000 - T7000) + (T7000 - kM) - 1 =
          2 * kM * (n7000 - T7000) + (T7000 - kM - 1) := by omega
      rw [hsub, mul_comm (T7000 - kM) (4 * kM - 2)]; exact Nat.add_le_add_right hle _
    omega
  rw [hC_eq]; exact le_trans (Nat.mul_le_mul_left 4 hk) (le_max_left _ _)

lemma cpConst_mono_mid {kM k : ℕ} (hkM_hi : kM ≤ 134649) :
    cpConst kM ≤ cpConst k := by
  have hcp_eq : cpConst kM = 587255 := by
    unfold cpConst
    refine max_eq_left (max_le (by omega) ?_)
    have hT : T7000 = 179225 := rfl
    have hdiff : n7000 - T7000 = 82919 := by decide
    have hd : 0 < T7000 - kM := by rw [hT]; omega
    have hdiv : ((2 * kM + 8) * (n7000 - T7000) + (T7000 - kM) - 1) / (T7000 - kM) ≤ 587243 := by
      rw [Nat.div_le_iff_le_mul_add_pred hd]
      have hmul : 587243 * 44576 ≤ 587243 * (T7000 - kM) :=
        Nat.mul_le_mul_left _ (by rw [hT]; omega)
      have hbound : (2 * kM + 8) * (n7000 - T7000) ≤ 587243 * 44576 := by
        rw [hdiff]
        exact (Nat.mul_le_mul_right 82919 (show 2 * kM + 8 ≤ 2 * 134649 + 8 by omega)).trans (by decide)
      have hle : (2 * kM + 8) * (n7000 - T7000) ≤ 587243 * (T7000 - kM) := hbound.trans hmul
      have hsub : (2 * kM + 8) * (n7000 - T7000) + (T7000 - kM) - 1 =
          (2 * kM + 8) * (n7000 - T7000) + (T7000 - kM - 1) := by omega
      rw [hsub, mul_comm (T7000 - kM) 587243]; exact Nat.add_le_add_right hle _
    omega
  rw [hcp_eq]; exact le_max_left _ _

private theorem surface_cycle_first20 {S : Ideal Poly4} [S.IsPrime] (hS : IsResidualSurf S)
    {Curves : Finset (Ideal Poly4)} (data : FiveSliceData S Curves) (idx : Fin 5)
    {R_F : Class4} (hR_ch : Chamber4 R_F.1) {B g : ℕ} {F5 : Poly5}
    (hdeg : F5.natDegree ≤ B) (hcap : ∀ j, HasCap4 (F5.coeff j) R_F) (hprop : specFrob F5 ∉ S)
    {C_non C_good : Finset (Ideal Poly4)} (hsub_non : C_non ⊆ Curves) (hsub_good : C_good ⊆ Curves)
    (hdisj : Disjoint C_non C_good)
    (hnon : ∀ C ∈ C_non, specFrob F5 ∈ C)
    (hvan : ∀ C ∈ C_good, specFrob F5 ∈ C)
    (hgood : ∀ C (hC : C ∈ C_good), g = 0 ∨ CurveGood data F5 g C (hsub_good hC)) :
    ∑ C ∈ C_non, curveDeg4 C (data.gen idx) + ((g + 1 : ℕ) : ℚ) * ∑ C ∈ C_good, curveDeg4 C (data.gen idx) ≤
      mixedDeg4 ![data.gen idx, addClass4 R_F (scaleClass4 (B * p7000) UClass4), unitClass4, unitClass4] S {0, 1} := by
  classical
  by_cases hg : g = 0
  · have h := surface_cycle_mult_gen (g := 0) hS data idx hR_ch hdeg hcap hprop
      (Finset.union_subset hsub_non hsub_good) (Finset.empty_subset Curves)
      (by simp) (fun C hC => (Finset.mem_union.mp hC).elim (hnon C) (hvan C))
      (by simp)
    simpa only [hg, Finset.sum_union hdisj, Finset.sum_empty, mul_zero,
      add_zero, Nat.cast_one, one_mul, Nat.zero_add] using h
  · exact surface_cycle_mult_gen hS data idx hR_ch hdeg hcap hprop
      hsub_non hsub_good hdisj hnon (fun C hC => (hgood C hC).resolve_left hg)

private theorem surface_exc_first20 {S : Ideal Poly4} [S.IsPrime] (hS : IsResidualSurf S)
    {Curves : Finset (Ideal Poly4)} (data : FiveSliceData S Curves) (idx : Fin 5)
    {R_F : Class4} (hR_ch : Chamber4 R_F.1) {B g : ℕ} (hBp : B < p7000)
    {F5 : Poly5} (hF_nz : ∃ j, F5.coeff j ∉ S) (hdeg : F5.natDegree ≤ B) (hcap : ∀ j, HasCap4 (F5.coeff j) R_F)
    {C_exc : Finset (Ideal Poly4)} (hsub_exc : C_exc ⊆ Curves)
    (hexc : ∀ C (hC : C ∈ C_exc), CurveFull data F5 g C (hsub_exc hC) ∧ ¬ (g = 0 ∨ CurveGood data F5 g C (hsub_exc hC))) :
    ∑ C ∈ C_exc, curveDeg4 C (data.gen idx) ≤
      max (1 : ℚ) (((2 * B : ℚ) - 2) / (g : ℚ)) *
        mixedDeg4 ![data.gen idx, R_F, unitClass4, unitClass4] S {0, 1} := by
  classical
  by_cases hg : g = 0
  · have hem : C_exc = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun C hC => (hexc C hC).2 (.inl hg)
    rw [hem, Finset.sum_empty]
    exact mul_nonneg (le_trans (by norm_num : (0 : ℚ) ≤ 1) (le_max_left _ _))
      (mixedDeg4_nonneg _ S {0, 1} (by simpa using hS.dim2))
  · exact surface_25V_exc_gen hS data idx hR_ch hBp (by omega) hF_nz hdeg hcap hsub_exc
      (fun C hC => ⟨(hexc C hC).1, fun hc => (hexc C hC).2 (.inr hc)⟩)

/-- **Main 4-Cap Mode-1 Decoupled Pair Theorem (`cascade_pair_bound_Q`):**
Bounds `(Γ_pair.card : ℚ)` directly by `pairCostQ k x y xbar ybar C0 B0 g0 C1 B1 g1` for ANY
actual classes `x ≤ xbar`, `y ≤ ybar` in `Chamber4` (with NO `u_y ≥ 1` restriction on `y`, so
Stage-1 reverse assignment cofactors with arbitrary `qHat X_*` apply directly). -/
theorem cascade_pair_bound_Q {u del} (M : P1.ModelAt 34765 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 1101 ≤ M.overhead) (hhi : M.overhead ≤ 3578)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    (h22J : IsolatedJet22JSpec7014)
    {k : ℕ} (hk : b7000 + M.overhead.toNat ≤ k)
    {x y xbar ybar : Class4}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hxbar : Chamber4 xbar.1) (hybar : Chamber4 ybar.1)
    (hle_x : leClass4 x xbar) (hle_y : leClass4 y ybar)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 x) (hP2_cap : HasCap4 P2 y)
    {C0 C1 : Cap4} {B0 g0 B1 g1 : ℕ} (hC0 : Chamber4 C0) (hC1 : Chamber4 C1)
    {H0' H1' : Poly5} (hH0'_ne : H0' ≠ 0) (hH1'_ne : H1' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH1'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H1'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ B0) (hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) (C0, B0))
    (hH1'_deg : H1'.natDegree ≤ B1) (hH1'_cap : ∀ j, HasCap4 (H1'.coeff j) (C1, B1))
    (hguards : pairGuardsBool k xbar ybar C0 B0 g0 C1 B1 g1 = true)
    {Γ_pair : Finset K} (hsub : Γ_pair ⊆ Γ)
    (hvan1 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P1 = 0)
    (hvan2 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P2 = 0)
    (hvanH0 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ g0, ∀ r1 ≤ g0,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (hvanH1 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ g1, ∀ r1 ≤ g1,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H1'))) = 0) :
    (Γ_pair.card : ℚ) ≤ pairCostQ k x y xbar ybar C0 B0 g0 C1 B1 g1 := by
  classical
  unfold pairGuardsBool at hguards
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hguards
  rcases hguards with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg0, hg1⟩, hB0_pos⟩, hB0_lt⟩, hB1_pos⟩, hB1_lt⟩,
    hxbar_u⟩, hxbar_lt⟩, hL0_pos⟩, heps_k⟩, hg_ray4⟩, hg_Y0J0⟩, hg_C0⟩, hg_R0Y0⟩, hg_R1Y0⟩
  let kM : ℕ := b7000 + M.overhead.toNat
  let L0 : Cap4 := pairL0 xbar.1 ybar.1 C0
  let R0 : Class4 := (C0, B0)
  let R1 : Class4 := (C1, B1)
  let A0 : Class4 := (C0, B0 * (p7000 + 1))
  let a1 : Class4 := (C0, B0 + (B0 - 1) * p7000)
  let A1 : Class4 := (C1, B1 * (p7000 + 1))
  let r0 : ℕ := g0 + 1
  let r1 : ℕ := g1 + 1
  let Dcl : Class4 := pairDcl C0 B0 g0 C1 B1
  let N : Cap4 := pairN k xbar.1 ybar.1 C0 B0 g0 C1 B1
  let A1hat : Class4 := pairA1hat C1 B1 g1
  have hL0_ch : Chamber4 L0 := chamber4_env4 _ _ _ _
  have hDcl_ch : Chamber4 Dcl.1 := chamber_pairDcl hC0 hC1
  have hN_ch : Chamber4 N := chamber4_env4 _ _ _ _
  have hK_le : Kcost1 T7014 kM L0 ≤ Kcost1 T7014 k L0 := Kcost1_mono_k hk heps_k
  have hCstat_le : Cstat kM ≤ Cstat k :=
    Cstat_mono_mid (by dsimp only [kM, b7000]; omega) (by dsimp only [kM, b7000]; omega) hk
  -- Step 1: Decompose `AllMin := (Ideal.span {P1, P2}).minimalPrimesFinset` into special + residual surfaces!
  let J12 : Ideal Poly4 := Ideal.span {P1, P2}
  let AllMin : Finset (Ideal Poly4) := J12.minimalPrimesFinset
  have hAll_min : ∀ S ∈ AllMin, J12.IsMinimalPrime S := fun S hS => Ideal.mem_minimalPrimesFinset.mp hS
  have hAll_dim : ∀ S ∈ AllMin, DimLE4 S 2 ∧ ¬ DimLE4 S 1 := fun S hS =>
    minimalPrime_pair_dim2 hP1_irr hndvd (hAll_min S hS)
  have hAll_cov : ∀ γ ∈ Γ_pair, ∃ S ∈ AllMin, S ≤ pointKer4 (jetPoint M F γ) := fun γ hγ => by
    have hle : J12 ≤ pointKer4 (jetPoint M F γ) := by
      rw [Ideal.span_le]; rintro f (rfl | rfl)
      · exact RingHom.mem_ker.mpr (hvan1 γ hγ)
      · exact RingHom.mem_ker.mpr (hvan2 γ hγ)
    have : (pointKer4 (jetPoint M F γ)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨S, hS, hSle⟩ := Ideal.exists_minimalPrimes_le hle
    exact ⟨S, Ideal.mem_minimalPrimesFinset.mpr hS, hSle⟩
  let isVert (S : Ideal Poly4) : Prop :=
    ∃ f : Polynomial BaseField, f ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X 3) f ∈ S
  let isAlgY (S : Ideal Poly4) : Prop :=
    ∃ R : Poly4, R ≠ 0 ∧ R ∈ S ∧ R.degreeOf 1 = 0 ∧ R.degreeOf 2 = 0
  let VertS := AllMin.filter fun S => isVert S
  let AlgYS := AllMin.filter fun S => ¬ isVert S ∧ isAlgY S
  let ProdS := AllMin.filter fun S => ¬ isVert S ∧ ¬ isAlgY S ∧ IsProductZ S
  let Surfs := AllMin.filter fun S => ¬ isVert S ∧ ¬ isAlgY S ∧ ¬ IsProductZ S
  have hSurfs_res : ∀ S ∈ Surfs, IsResidualSurf S := fun S hS => by
    obtain ⟨hS_all, hnv, hna, hnp⟩ := Finset.mem_filter.mp hS
    have hmin := hAll_min S hS_all
    have hdim := hAll_dim S hS_all
    have hdomZ : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) f ∉ S :=
      fun f hf hmem => hnv ⟨f, hf, hmem⟩
    have hnotAlgY : ∀ f : Poly4, f ≠ 0 → f.degreeOf 1 = 0 → f.degreeOf 2 = 0 → f ∉ S :=
      fun f hf h1 h2 hmem => hna ⟨f, hf, hmem, h1, h2⟩
    have hdomY : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 0) f ∉ S := by
      intro f hf hmem
      have hne : Polynomial.aeval (MvPolynomial.X (0 : Fin 4) : Poly4) f ≠ 0 := by
        intro h0
        have hcomp := congrArg (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial BaseField), 0, 0]) h0
        rw [map_zero] at hcomp
        have heq : ∀ r : Polynomial BaseField,
            MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial BaseField), 0, 0]
              (Polynomial.aeval (MvPolynomial.X (0 : Fin 4) : Poly4) r) = r := fun r => by
          induction r using Polynomial.induction_on' with
          | add a b ha hb => rw [map_add, map_add, ha, hb]
          | monomial n c =>
            rw [Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes, MvPolynomial.aeval_X]
            exact Polynomial.C_mul_X_pow_eq_monomial
        exact hf ((heq f).symm.trans hcomp)
      have hdeg0 : ∀ (g : Polynomial BaseField) (j : Fin 4), j ≠ 0 →
          (Polynomial.aeval (MvPolynomial.X (0 : Fin 4) : Poly4) g).degreeOf j = 0 := by
        intro g j hj
        induction g using Polynomial.induction_on' with
        | add a b ha hb =>
          rw [map_add]
          exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le j _ _).trans (max_le (le_of_eq ha) (le_of_eq hb)))
        | monomial n c =>
          rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
          exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le j _ _).trans (by
            rw [MvPolynomial.degreeOf_C, zero_add]
            exact (MvPolynomial.degreeOf_pow_le j _ _).trans (by rw [MvPolynomial.degreeOf_X, ite_eq_right hj, mul_zero])))
      exact hnotAlgY _ hne (hdeg0 f 1 (by decide)) (hdeg0 f 2 (by decide)) hmem
    exact ⟨hmin.isPrime, hdim.1, hdim.2, hdomZ, hdomY, hnotAlgY, hnp⟩
  have hI4_mono_xy : ∀ c3 c4 : Class4, Chamber4 c3.1 → Chamber4 c4.1 →
      I4 x y c3 c4 ≤ I4 xbar ybar c3 c4 := fun c3 c4 hc3 hc4 =>
    I4_mono hxbar hy hybar hc3 hc3 hc4 hle_x hle_y (leClass4_refl c3) (leClass4_refl c4)
  -- Step 2: Count shifts on `SpecSurfs = VertS ∪ AlgYS ∪ ProdS`!
  let Γ_on (S : Ideal Poly4) : Finset K := Γ_pair.filter fun γ => S ≤ pointKer4 (jetPoint M F γ)
  let Γ_vert := VertS.biUnion Γ_on
  let Γ_algY := AlgYS.biUnion Γ_on
  let Γ_prod := ProdS.biUnion Γ_on
  let Γ_spec := Γ_vert ∪ Γ_algY ∪ Γ_prod
  let Γ_res := Γ_pair \ Γ_spec
  have hvert_card : (Γ_vert.card : ℚ) ≤ (I4 x y J0Class4 J0Class4 : ℚ) := by
    have hbi : (Γ_vert.card : ℚ) ≤ ∑ S ∈ VertS, ((Γ_on S).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine hbi.trans ((Finset.sum_le_sum fun S hS => ?_).trans
      (sum_surfs_mixedDeg4_le_I4 hx hy chamber4_J0 chamber4_J0 hP1_irr hndvd hP1_cap hP2_cap VertS
        (fun S hS => hAll_min S (Finset.mem_filter.mp hS).1)))
    obtain ⟨hS_all, hS_vert⟩ := Finset.mem_filter.mp hS
    have hmin := hAll_min S hS_all
    have hdim := hAll_dim S hS_all
    by_cases hne : (Γ_on S).Nonempty
    · obtain ⟨γ0, hγ0⟩ := hne
      have hon0 : S ≤ pointKer4 (jetPoint M F γ0) := (Finset.mem_filter.mp hγ0).2
      have hcard1 : (Γ_on S).card ≤ 1 :=
        vertical_prime_count M F hmin.isPrime hS_vert (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      have hlin : MvPolynomial.X 3 - MvPolynomial.C (jetPoint M F γ0 3) ∈ S := by
        obtain ⟨f, hfne, hfin⟩ := hS_vert
        have hex : ∃ n, ∃ g : Polynomial BaseField, g ≠ 0 ∧ g.natDegree = n ∧ Polynomial.aeval (MvPolynomial.X 3) g ∈ S :=
          ⟨f.natDegree, f, hfne, rfl, hfin⟩
        obtain ⟨g, hgne, _, hgin⟩ := Nat.find_spec hex
        have hmin_d : ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) q ∈ S →
            Nat.find hex ≤ q.natDegree := fun q hq hqin => Nat.find_min' hex ⟨q, hq, rfl, hqin⟩
        have hev0 : g.eval (jetPoint M F γ0 3) = 0 := by
          have h0 := RingHom.mem_ker.mp (hon0 hgin)
          have hcomp : ∀ q : Polynomial BaseField, MvPolynomial.eval (jetPoint M F γ0) (Polynomial.aeval (MvPolynomial.X 3) q) =
              q.eval (jetPoint M F γ0 3) := fun q => by
            induction q using Polynomial.induction_on' with
            | add a b ha hb => simp [map_add, ha, hb]
            | monomial n c => simp [Polynomial.eval_monomial]
          rwa [hcomp] at h0
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hev0
        have hmul : Polynomial.aeval (MvPolynomial.X (3 : Fin 4) : Poly4) g =
            (MvPolynomial.X 3 - MvPolynomial.C (jetPoint M F γ0 3)) * Polynomial.aeval (MvPolynomial.X 3) q := by
          rw [hq, map_mul]; simp
        rw [hmul] at hgin
        rcases hmin.isPrime.mem_or_mem hgin with h1 | h2
        · exact h1
        · exfalso
          have hqne : q ≠ 0 := fun h0 => hgne (by rw [hq, h0, mul_zero])
          have hdg := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (jetPoint M F γ0 3)) hqne
          rw [← hq, Polynomial.natDegree_X_sub_C] at hdg
          have := hmin_d q hqne h2; omega
      have h1le := one_le_mixedDeg4_J0J0_of_vertical_surf
        (cs := ![unitClass4, unitClass4, J0Class4, J0Class4])
        (coversCoords4_of_unit (i := 0) (by simp [leClass4, leCap4]))
        (fun i => by fin_cases i <;> first | exact chamber4_unit | exact chamber4_J0)
        (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4, J0Class4])
        rfl rfl hmin.isPrime hdim.1 hdim.2 hon0 hlin
      have hswap_J : mixedDeg4 ![J0Class4, J0Class4, unitClass4, unitClass4] S {0, 1} =
          mixedDeg4 ![unitClass4, unitClass4, J0Class4, J0Class4] S {2, 3} :=
        mixedDeg4_surf_indep hdim.1 chamber4_J0 chamber4_J0 chamber4_unit chamber4_unit
          (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4])
      rw [hswap_J]; exact le_trans (by exact_mod_cast hcard1) h1le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      exact mixedDeg4_nonneg _ S {0, 1} (by simpa using hdim.1)
  have halgY_card : (Γ_algY.card : ℚ) ≤ (I4 x y J0Class4 Y0Class4 : ℚ) + (p7000 : ℚ) * (I4 x y J0Class4 UClass4 : ℚ) := by
    have hbi : (Γ_algY.card : ℚ) ≤ ∑ S ∈ AlgYS, ((Γ_on S).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum1 := sum_surfs_mixedDeg4_le_I4 hx hy chamber4_J0 chamber4_Y0 hP1_irr hndvd hP1_cap hP2_cap AlgYS
      (fun S hS => hAll_min S (Finset.mem_filter.mp hS).1)
    have hsum2 := sum_surfs_mixedDeg4_le_I4 hx hy chamber4_J0 chamber4_U hP1_irr hndvd hP1_cap hP2_cap AlgYS
      (fun S hS => hAll_min S (Finset.mem_filter.mp hS).1)
    have hper : ∀ S ∈ AlgYS, ((Γ_on S).card : ℚ) ≤
        mixedDeg4 ![J0Class4, Y0Class4, unitClass4, unitClass4] S {0, 1} +
          (p7000 : ℚ) * mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1} := fun S hS => by
      obtain ⟨hS_all, hnv, ⟨R, hRne, hRin, hR1, hR2⟩⟩ := Finset.mem_filter.mp hS
      have hmin := hAll_min S hS_all
      have hdim := hAll_dim S hS_all
      have hdomZ : ∀ g : Polynomial BaseField, g ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) g ∉ S :=
        fun g hg hmem => hnv ⟨g, hg, by rwa [Polynomial.aeval_def, MvPolynomial.algebraMap_eq]⟩
      have hswY : mixedDeg4 ![J0Class4, Y0Class4, unitClass4, unitClass4] S {0, 1} =
          mixedDeg4 ![unitClass4, unitClass4, J0Class4, Y0Class4] S {2, 3} :=
        mixedDeg4_surf_indep hdim.1 chamber4_J0 chamber4_Y0 chamber4_unit chamber4_unit
          (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4])
      have hswU : mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1} =
          mixedDeg4 ![unitClass4, unitClass4, J0Class4, UClass4] S {2, 3} :=
        mixedDeg4_surf_indep hdim.1 chamber4_J0 chamber4_U chamber4_unit chamber4_unit
          (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4])
      have hguardS : mixedDeg4 ![unitClass4, unitClass4, J0Class4, Y0Class4] S {2, 3} < (p7000 : ℚ) := by
        rw [← hswY]
        have hle1 : mixedDeg4 ![J0Class4, Y0Class4, unitClass4, unitClass4] S {0, 1} ≤
            ∑ S' ∈ AlgYS, mixedDeg4 ![J0Class4, Y0Class4, unitClass4, unitClass4] S' {0, 1} :=
          Finset.single_le_sum (fun S' hS' => mixedDeg4_nonneg _ S' {0, 1}
            (by simpa using (hAll_dim S' (Finset.mem_filter.mp hS').1).1)) hS
        have hsym : I4 xbar ybar J0Class4 Y0Class4 = I4 xbar ybar Y0Class4 J0Class4 := I4_symm23 _ _ _ _
        have hle2 : I4 x y J0Class4 Y0Class4 ≤ I4 xbar ybar J0Class4 Y0Class4 :=
          hI4_mono_xy J0Class4 Y0Class4 chamber4_J0 chamber4_Y0
        have hltQ : (I4 xbar ybar J0Class4 Y0Class4 : ℚ) < (p7000 : ℚ) := by rw [hsym]; exact_mod_cast hg_Y0J0
        linarith [hle1, hsum1, (show (I4 x y J0Class4 Y0Class4 : ℚ) ≤ (I4 xbar ybar J0Class4 Y0Class4 : ℚ) by exact_mod_cast hle2)]
      rw [hswY, hswU]
      exact algY_surface_count M F (by omega) Dpole hres
        (coversCoords4_of_unit (i := 0) (by simp [leClass4, leCap4]))
        (fun i => by fin_cases i <;> first | exact chamber4_unit | exact chamber4_J0 | exact chamber4_Y0)
        (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4, J0Class4]) rfl rfl
        (coversCoords4_of_unit (i := 0) (by simp [leClass4, leCap4]))
        (fun i => by fin_cases i <;> first | exact chamber4_unit | exact chamber4_J0 | exact chamber4_U)
        (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4, J0Class4]) rfl rfl
        hmin.isPrime hdim.1 hdim.2 hdomZ hRne hRin hR1 hR2 hguardS
        ((Finset.filter_subset _ _).trans hsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    calc (Γ_algY.card : ℚ) ≤ ∑ S ∈ AlgYS, ((Γ_on S).card : ℚ) := hbi
      _ ≤ ∑ S ∈ AlgYS, (mixedDeg4 ![J0Class4, Y0Class4, unitClass4, unitClass4] S {0, 1} +
            (p7000 : ℚ) * mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) :=
          Finset.sum_le_sum hper
      _ = (∑ S ∈ AlgYS, mixedDeg4 ![J0Class4, Y0Class4, unitClass4, unitClass4] S {0, 1}) +
            (p7000 : ℚ) * ∑ S ∈ AlgYS, mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1} := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (I4 x y J0Class4 Y0Class4 : ℚ) + (p7000 : ℚ) * (I4 x y J0Class4 UClass4 : ℚ) :=
          add_le_add hsum1 (mul_le_mul_of_nonneg_left hsum2 (Nat.cast_nonneg _))
  have hprod_card : (Γ_prod.card : ℚ) ≤ (Cstat k : ℚ) * (I4 x y UClass4 (xbar.1, 0) : ℚ) := by
    have hbi : (Γ_prod.card : ℚ) ≤ ∑ S ∈ ProdS, ((Γ_on S).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsumP := sum_surfs_mixedDeg4_le_I4 (E1 := (xbar.1, 0)) hx hy chamber4_U hxbar
      hP1_irr hndvd hP1_cap hP2_cap ProdS (fun S hS => hAll_min S (Finset.mem_filter.mp hS).1)
    have hper : ∀ S ∈ ProdS, ((Γ_on S).card : ℚ) ≤
        (Cstat kM : ℚ) * mixedDeg4 ![UClass4, (xbar.1, 0), unitClass4, unitClass4] S {0, 1} := fun S hS => by
      obtain ⟨hS_all, hnv, _, hpr⟩ := Finset.mem_filter.mp hS
      have hmin := hAll_min S hS_all
      have hdim := hAll_dim S hS_all
      have hz_nS : MvPolynomial.X 3 ∉ S := fun hm =>
        hnv ⟨Polynomial.X, Polynomial.X_ne_zero, by simpa using hm⟩
      have hsw : mixedDeg4 ![UClass4, (xbar.1, 0), unitClass4, unitClass4] S {0, 1} =
          mixedDeg4 ![unitClass4, unitClass4, UClass4, (xbar.1, 0)] S {2, 3} :=
        mixedDeg4_surf_indep hdim.1 chamber4_U hxbar chamber4_unit chamber4_unit
          (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4])
      rw [hsw]
      exact product_1D_surface_count M F hlo hhi
        (coversCoords4_of_unit (i := 0) (by simp [leClass4, leCap4]))
        (fun i => by fin_cases i <;> first | exact chamber4_unit | exact chamber4_U | exact hxbar)
        (by simp [leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4, UClass4])
        hxbar hxbar_u hxbar_lt rfl rfl hmin.isPrime hdim.1 hdim.2 hz_nS hpr hP1_irr.ne_zero
        (hasCap4_mono hle_x hP1_cap) (hmin.le (Ideal.subset_span (by simp)))
        ((Finset.filter_subset _ _).trans hsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    have hsum_nn : 0 ≤ ∑ S ∈ ProdS, mixedDeg4 ![UClass4, (xbar.1, 0), unitClass4, unitClass4] S {0, 1} :=
      Finset.sum_nonneg fun S hS => mixedDeg4_nonneg _ S {0, 1} (by simpa using (hAll_dim S (Finset.mem_filter.mp hS).1).1)
    calc (Γ_prod.card : ℚ) ≤ ∑ S ∈ ProdS, ((Γ_on S).card : ℚ) := hbi
      _ ≤ ∑ S ∈ ProdS, (Cstat kM : ℚ) * mixedDeg4 ![UClass4, (xbar.1, 0), unitClass4, unitClass4] S {0, 1} :=
          Finset.sum_le_sum hper
      _ = (Cstat kM : ℚ) * ∑ S ∈ ProdS, mixedDeg4 ![UClass4, (xbar.1, 0), unitClass4, unitClass4] S {0, 1} := by
          rw [← Finset.mul_sum]
      _ ≤ (Cstat k : ℚ) * (I4 x y UClass4 (xbar.1, 0) : ℚ) :=
          mul_le_mul (by exact_mod_cast hCstat_le) hsumP hsum_nn (Nat.cast_nonneg (Cstat k))
  -- Step 3: Select generic Type I / Type II cuts for `H0'` and `H1'` on `Surfs`, plus `F0_comb`!
  obtain ⟨F0_I, F0_II, c0I, c0II, hF0I_eq, hF0II_eq, hF0I_deg, hF0I_cap, hF0II_deg, hF0II_cap,
    hF0I_I, hF0I_II, hF0II_II⟩ :=
    select_typeI_typeII hH0'_ne hH0'_prim hH0'_deg hH0'_cap Surfs hSurfs_res
  obtain ⟨c_comb, F0_comb, hc_comb_ne, hF0comb_eq, hF0comb_deg, hF0comb_cap, hF0comb_nz⟩ :=
    exists_combined_H0_cut hF0I_deg hF0I_cap hF0II_deg hF0II_cap Surfs hF0I_I hF0I_II hF0II_II
  obtain ⟨F1_I, F1_II, c1I, c1II, hF1I_eq, hF1II_eq, hF1I_deg, hF1I_cap, hF1II_deg, hF1II_cap,
    hF1I_I, hF1I_II, hF1II_II⟩ :=
    select_typeI_typeII hH1'_ne hH1'_prim hH1'_deg hH1'_cap Surfs hSurfs_res
  -- Guards on EVERY `S ∈ Surfs` (including the 5th ray `K0Class4`!):
  have hS_guard : ∀ S ∈ Surfs,
      mixedDeg4 ![Y0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![Z0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![K0Class4, UClass4, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![Y0Class4, R0, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg4 ![UClass4, A0, unitClass4, unitClass4] S {0, 1} < (p7000 : ℚ) := fun S hS => by
    have hSurf_min : ∀ S' ∈ Surfs, J12.IsMinimalPrime S' := fun S' hS' => hAll_min S' (Finset.mem_filter.mp hS').1
    have hle_I4 : ∀ E0 E1 : Class4, Chamber4 E0.1 → Chamber4 E1.1 →
        mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1} ≤ (I4 xbar ybar E0 E1 : ℚ) := fun E0 E1 h0 h1 => by
      have hsingle : mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1} ≤
          ∑ S' ∈ Surfs, mixedDeg4 ![E0, E1, unitClass4, unitClass4] S' {0, 1} :=
        Finset.single_le_sum (fun S' hS' => mixedDeg4_nonneg _ S' {0, 1}
          (by simpa using (hAll_dim S' (Finset.mem_filter.mp hS').1).1)) hS
      have hsum := sum_surfs_mixedDeg4_le_I4 hx hy h0 h1 hP1_irr hndvd hP1_cap hP2_cap Surfs hSurf_min
      have hmono : (I4 x y E0 E1 : ℚ) ≤ (I4 xbar ybar E0 E1 : ℚ) := by exact_mod_cast hI4_mono_xy E0 E1 h0 h1
      linarith
    have hI_YU : I4 xbar ybar Y0Class4 UClass4 ≤ M4 xbar.1 ybar.1 ray4 := by
      have h1 : I4 xbar ybar Y0Class4 UClass4 = M4 xbar.1 ybar.1 Y0Class4.1 := by
        unfold I4 M4 M4Z cap4Z UClass4 Y0Class4; ring
      rw [h1]; exact M4_mono_right hxbar hybar ⟨by decide, by decide, by decide, by decide⟩
    have hI_ZU : I4 xbar ybar Z0Class4 UClass4 ≤ M4 xbar.1 ybar.1 ray4 := by
      have h1 : I4 xbar ybar Z0Class4 UClass4 = M4 xbar.1 ybar.1 Z0Class4.1 := by
        unfold I4 M4 M4Z cap4Z UClass4 Z0Class4; ring
      rw [h1]; exact M4_mono_right hxbar hybar ⟨by decide, by decide, by decide, by decide⟩
    have hI_JU : I4 xbar ybar J0Class4 UClass4 ≤ M4 xbar.1 ybar.1 ray4 := by
      have h1 : I4 xbar ybar J0Class4 UClass4 = M4 xbar.1 ybar.1 J0Class4.1 := by
        unfold I4 M4 M4Z cap4Z UClass4 J0Class4; ring
      rw [h1]; exact M4_mono_right hxbar hybar ⟨by decide, by decide, by decide, by decide⟩
    have hI_KU : I4 xbar ybar K0Class4 UClass4 = M4 xbar.1 ybar.1 ray4 := by
      unfold I4 M4 M4Z cap4Z UClass4 K0Class4; ring
    have hI_YR0 : I4 xbar ybar Y0Class4 R0 = I4 xbar ybar R0 Y0Class4 := I4_symm23 _ _ _ _
    have hI_YR1 : I4 xbar ybar Y0Class4 R1 = I4 xbar ybar R1 Y0Class4 := I4_symm23 _ _ _ _
    have hI_UA0 : I4 xbar ybar UClass4 A0 = M4 xbar.1 ybar.1 C0 := by unfold I4 M4 M4Z cap4Z UClass4 A0; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hle_I4 Y0Class4 UClass4 chamber4_Y0 chamber4_U).trans_lt (by exact_mod_cast hI_YU.trans_lt hg_ray4)
    · exact (hle_I4 Z0Class4 UClass4 chamber4_Z0 chamber4_U).trans_lt (by exact_mod_cast hI_ZU.trans_lt hg_ray4)
    · exact (hle_I4 J0Class4 UClass4 chamber4_J0 chamber4_U).trans_lt (by exact_mod_cast hI_JU.trans_lt hg_ray4)
    · exact (hle_I4 K0Class4 UClass4 chamber4_K0 chamber4_U).trans_lt (by rw [hI_KU]; exact_mod_cast hg_ray4)
    · exact (hle_I4 Y0Class4 R0 chamber4_Y0 hC0).trans_lt (by rw [hI_YR0]; exact_mod_cast hg_R0Y0)
    · exact (hle_I4 Y0Class4 R1 chamber4_Y0 hC1).trans_lt (by rw [hI_YR1]; exact_mod_cast hg_R1Y0)
    · exact (hle_I4 UClass4 A0 chamber4_U hC0).trans_lt (by rw [hI_UA0]; exact_mod_cast hg_C0)
  have hvan_FI : ∀ {H' F_I : Poly5} {g : ℕ} {cI : Fin (g + 1) → L},
      F_I = ∑ i : Fin (g + 1), Polynomial.C (MvPolynomial.C (algebraMap L BaseField (cI i))) * hasseZ5 i.1 H' →
      (∀ γ ∈ Γ_pair, ∀ r0 ≤ g, ∀ r1 ≤ g,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H'))) = 0) →
      ∀ γ ∈ Γ_pair, ∀ r ≤ g, MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r F_I)) = 0 := by
    intro H' F_I g cI hEq hV γ hγ r hr
    rw [hEq, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hasseDeriv_C_mul_poly5, map_mul, map_mul]
    rw [hV γ hγ i.1 (Nat.le_of_lt_succ i.2) r hr, mul_zero]
  have hvan_FII : ∀ {H' F_II : Poly5} {B g : ℕ} {cII : Fin (B + 1) → L} {S : Ideal Poly4},
      F_II = ∑ j : Fin (B + 1), Polynomial.C (MvPolynomial.C (algebraMap L BaseField (cII j))) * swapZVConj (H'.coeff j.1) →
      ¬ IsTypeI H' g S →
      ∀ γ ∈ Γ_pair, S ≤ pointKer4 (jetPoint M F γ) →
      ∀ r ≤ g, MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r F_II)) = 0 := by
    intro H' F_II B g cII S hEq hII γ hγ_pair honS r hr
    rw [hEq, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hasseDeriv_C_mul_poly5, hasseDeriv_swapZVConj, map_mul, map_mul]
    have hmem : hasseZ4 r (H'.coeff j.1) ∈ S := by
      by_contra hnot; exact hII ⟨r, hr, j.1, hnot⟩
    have h0 : MvPolynomial.eval (jetPoint M F γ) (hasseZ4 r (H'.coeff j.1)) = 0 :=
      RingHom.mem_ker.mp (honS hmem)
    have hev := aeval_jetPoint_specFrob_swapZVConj M F (hsub hγ_pair) (hasseZ4 r (H'.coeff j.1))
    change MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.C (MvPolynomial.C (algebraMap L BaseField (cII j))))) *
        MvPolynomial.eval (jetPoint M F γ) (specFrob (swapZVConj (hasseZ4 r (H'.coeff j.1)))) = 0
    change MvPolynomial.eval (jetPoint M F γ) (specFrob (swapZVConj (hasseZ4 r (H'.coeff j.1)))) = _ at hev
    rw [hev, show MvPolynomial.aeval (jetPoint M F γ) (hasseZ4 r (H'.coeff j.1)) = 0 from h0, map_zero, mul_zero]
  let Surfs_II := Surfs.filter fun S => ¬ IsTypeI H0' g0 S
  let Γ_II_all := Surfs_II.biUnion fun S => Γ_res.filter fun γ => S ≤ pointKer4 (jetPoint M F γ)
  let Γ_S_of (S : Ideal Poly4) : Finset K :=
    if IsTypeI H0' g0 S then (Γ_res \ Γ_II_all).filter fun γ => S ≤ pointKer4 (jetPoint M F γ)
    else Γ_res.filter fun γ => S ≤ pointKer4 (jetPoint M F γ)
  have hres_cov : Γ_res ⊆ Surfs.biUnion Γ_S_of := fun γ hγ => by
    have hγp : γ ∈ Γ_pair := (Finset.mem_sdiff.mp hγ).1
    have hγns : γ ∉ Γ_spec := (Finset.mem_sdiff.mp hγ).2
    by_cases hII : γ ∈ Γ_II_all
    · obtain ⟨S, hS_II, hγS⟩ := Finset.mem_biUnion.mp hII
      obtain ⟨hS_in, hS_notI⟩ := Finset.mem_filter.mp hS_II
      refine Finset.mem_biUnion.mpr ⟨S, hS_in, ?_⟩
      simpa [Γ_S_of, hS_notI] using hγS
    · obtain ⟨S, hS_all, hSle⟩ := hAll_cov γ hγp
      have hS_in : S ∈ Surfs := by
        refine Finset.mem_filter.mpr ⟨hS_all, ?_, ?_, ?_⟩
        · intro hv; exact hγns (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hS_all, hv⟩, Finset.mem_filter.mpr ⟨hγp, hSle⟩⟩)))
        · intro ha; apply hγns; apply Finset.mem_union_left; apply Finset.mem_union_right
          by_cases hv : isVert S
          · exfalso; exact hγns (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hS_all, hv⟩, Finset.mem_filter.mpr ⟨hγp, hSle⟩⟩)))
          · exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hS_all, hv, ha⟩, Finset.mem_filter.mpr ⟨hγp, hSle⟩⟩
        · intro hp; apply hγns; apply Finset.mem_union_right
          by_cases hv : isVert S
          · exfalso; exact hγns (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hS_all, hv⟩, Finset.mem_filter.mpr ⟨hγp, hSle⟩⟩)))
          · by_cases ha : isAlgY S
            · exfalso; exact hγns (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hS_all, hv, ha⟩, Finset.mem_filter.mpr ⟨hγp, hSle⟩⟩)))
            · exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hS_all, hv, ha, hp⟩, Finset.mem_filter.mpr ⟨hγp, hSle⟩⟩
      have hS_I : IsTypeI H0' g0 S := by
        by_contra hnotI
        exact hII (Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hS_in, hnotI⟩, Finset.mem_filter.mpr ⟨hγ, hSle⟩⟩)
      refine Finset.mem_biUnion.mpr ⟨S, hS_in, ?_⟩
      simp only [Γ_S_of, ite_eq_left hS_I]
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hγ, hII⟩, hSle⟩
  -- Step 4: Per-surface bound on EVERY `S ∈ Surfs` using all 5 generators `{U, Y0, Z0, J0, K0}`!
  let beta0 : ℚ := max (1 : ℚ) (((2 * B0 : ℚ) - 2) / (g0 : ℚ))
  let beta1 : ℚ := max (1 : ℚ) (((2 * B1 : ℚ) - 2) / (g1 : ℚ))
  let K : ℕ := Kcost1 T7014 k L0
  let surfRHS (S : Ideal Poly4) : ℚ :=
    mixedDeg4 ![J0Class4, A0, unitClass4, unitClass4] S {0, 1} +
    mixedDeg4 ![UClass4, A0, unitClass4, unitClass4] S {0, 1} +
    ((Dcl.2 : ℚ) * mixedDeg4 ![UClass4, A0, unitClass4, unitClass4] S {0, 1} +
      ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, A0, unitClass4, unitClass4] S {0, 1} +
      ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, A0, unitClass4, unitClass4] S {0, 1} +
      ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, A0, unitClass4, unitClass4] S {0, 1} +
      ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, A0, unitClass4, unitClass4] S {0, 1}) / (r0 : ℚ) +
    (1 / 10000 : ℚ) * (
      ((N.1 - N.2.1 : ℕ) : ℚ) * (mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
        ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
      ((N.2.2.2 - 2 * N.2.2.1 : ℕ) : ℚ) * (mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
        ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
      ((N.2.2.2 - N.2.1 : ℕ) : ℚ) * (mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
        ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
      ((N.2.1 + N.2.2.1 - N.2.2.2 : ℕ) : ℚ) * (mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
        ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, UClass4, unitClass4, unitClass4] S {0, 1})) +
    ((K : ℚ) / 10000) * (
      beta0 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, R0, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, R0, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, R0, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, R0, unitClass4, unitClass4] S {0, 1}) +
      beta1 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1}))
  have hper_surf : ∀ S ∈ Surfs, ((Γ_S_of S).card : ℚ) ≤ surfRHS S := by
    intro S hS
    have hRes := hSurfs_res S hS
    haveI : S.IsPrime := hRes.isPrime
    obtain ⟨hgYU, hgZU, hgJU, hgKU, hgYR0, hgYR1, hgUA0⟩ := hS_guard S hS
    let F0_S : Poly5 := if IsTypeI H0' g0 S then F0_I else F0_II
    let F1_S : Poly5 := if IsTypeI H1' g1 S then F1_I else F1_II
    have hF0_deg : F0_S.natDegree ≤ B0 := by dsimp only [F0_S]; split_ifs <;> assumption
    have hF0_cap : ∀ j, HasCap4 (F0_S.coeff j) R0 := fun j => by
      dsimp only [F0_S]; split_ifs
      · exact hF0I_cap j
      · exact hasCap4_mono (c1 := (C0, 0)) (c2 := R0) ⟨leCap4_refl C0, Nat.zero_le B0⟩ (hF0II_cap j)
    have hF0_nz : ∃ j, F0_S.coeff j ∉ S := by
      dsimp only [F0_S]; split_ifs with hI
      · exact hF0I_I S hS hI
      · exact hF0II_II S hS hI
    have hF0_prop : specFrob F0_S ∉ S := surface_proper_cut hRes hC0 hF0_nz hF0_cap hgYU hgYR0
    have hF1_deg : F1_S.natDegree ≤ B1 := by dsimp only [F1_S]; split_ifs <;> assumption
    have hF1_cap : ∀ j, HasCap4 (F1_S.coeff j) R1 := fun j => by
      dsimp only [F1_S]; split_ifs
      · exact hF1I_cap j
      · exact hasCap4_mono (c1 := (C1, 0)) (c2 := R1) ⟨leCap4_refl C1, Nat.zero_le B1⟩ (hF1II_cap j)
    have hF1_nz : ∃ j, F1_S.coeff j ∉ S := by
      dsimp only [F1_S]; split_ifs with hI
      · exact hF1I_I S hS hI
      · exact hF1II_II S hS hI
    have hF1_prop : specFrob F1_S ∉ S := surface_proper_cut hRes hC1 hF1_nz hF1_cap hgYU hgYR1
    have hΓS_sub_pair : Γ_S_of S ⊆ Γ_pair := fun γ hγ => by
      dsimp only [Γ_S_of] at hγ; split_ifs at hγ
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1
    have hΓS_onS : ∀ γ ∈ Γ_S_of S, S ≤ pointKer4 (jetPoint M F γ) := fun γ hγ => by
      dsimp only [Γ_S_of] at hγ; split_ifs at hγ <;> exact (Finset.mem_filter.mp hγ).2
    have hΓS_vanF0 : ∀ r ≤ g0, ∀ γ ∈ Γ_S_of S,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r F0_S)) = 0 := fun r hr γ hγ => by
      dsimp only [F0_S]; split_ifs with hI
      · exact hvan_FI hF0I_eq hvanH0 γ (hΓS_sub_pair hγ) r hr
      · exact hvan_FII hF0II_eq hI γ (hΓS_sub_pair hγ) (hΓS_onS γ hγ) r hr
    have hΓS_vanF1 : ∀ r ≤ g1, ∀ γ ∈ Γ_S_of S,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r F1_S)) = 0 := fun r hr γ hγ => by
      dsimp only [F1_S]; split_ifs with hI
      · exact hvan_FI hF1I_eq hvanH1 γ (hΓS_sub_pair hγ) r hr
      · exact hvan_FII hF1II_eq hI γ (hΓS_sub_pair hγ) (hΓS_onS γ hγ) r hr
    let JC := S ⊔ Ideal.span {specFrob F0_S}
    let Γ_onC (C : Ideal Poly4) : Finset K1.K := (Γ_S_of S).filter fun γ => C ≤ pointKer4 (jetPoint M F γ)
    let AllC := JC.minimalPrimesFinset.filter fun C => (Γ_onC C).Nonempty
    have hAllC_min : ∀ C ∈ AllC, JC.IsMinimalPrime C := fun C hC =>
      Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
    have hAllC_dim : ∀ C ∈ AllC, DimLE4 C 1 ∧ ¬ DimLE4 C 0 := fun C hC =>
      minimalPrime_surfCut_dim1 hRes.isPrime hRes.dim2 hRes.ndim1 hF0_prop (hAllC_min C hC)
    have hAllC_cov : Γ_S_of S ⊆ AllC.biUnion Γ_onC := fun γ hγ => by
      have hle : JC ≤ pointKer4 (jetPoint M F γ) := by
        refine sup_le (hΓS_onS γ hγ) ?_
        rw [Ideal.span_singleton_le_iff_mem]
        exact RingHom.mem_ker.mpr (by simpa [Polynomial.hasseDeriv_zero] using hΓS_vanF0 0 (Nat.zero_le g0) γ hγ)
      have : (pointKer4 (jetPoint M F γ)).IsPrime := RingHom.ker_isPrime _
      obtain ⟨C, hCmin, hCle⟩ := Ideal.exists_minimalPrimes_le hle
      have hγC : γ ∈ Γ_onC C := Finset.mem_filter.mpr ⟨hγ, hCle⟩
      exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hCmin, ⟨γ, hγC⟩⟩, hγC⟩
    let isConstY (C : Ideal Poly4) : Prop :=
      ∃ f : Polynomial BaseField, f ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X 0) f ∈ C
    let VertC := AllC.filter fun C => isVert C
    let ConstYC := AllC.filter fun C => ¬ isVert C ∧ isConstY C
    let Curves := AllC.filter fun C => ¬ isVert C ∧ ¬ isConstY C
    have hA0_cap : HasCap4 (specFrob F0_S) A0 := by
      have h := hasCap4_specFrob hF0_deg hF0_cap
      exact hasCap4_mono (by
        simp only [A0, R0, addClass4, addCap4, scaleClass4, scaleCap4, UClass4, leClass4, leCap4, mul_zero, add_zero, mul_one]
        exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, by rw [Nat.mul_add, mul_one, Nat.add_comm]⟩) h
    have hA0_div : ∀ (gen : Class4) (hgen : Chamber4 gen.1) (Sub : Finset (Ideal Poly4)),
        Sub ⊆ AllC → ∑ C ∈ Sub, curveDeg4 C gen ≤ mixedDeg4 ![gen, A0, unitClass4, unitClass4] S {0, 1} := fun gen hgen Sub hSub => by
      let cs : Fin 4 → Class4 := ![gen, A0, unitClass4, unitClass4]
      have hcov_c : CoversCoords4 cs := coversCoords4_of_unit (i := 2) (by simp [cs, leClass4, leCap4])
      have hch_c : ∀ i, Chamber4 (cs i).1 := fun i => by
        fin_cases i <;> first | exact hgen | exact hC0 | exact chamber4_unit
      have hdiv := divisorBound4_poly4 hcov_c S {0} 1 hRes.isPrime (by decide) (by simpa using hRes.dim2)
        (specFrob F0_S) (by simpa [cs] using hA0_cap) hF0_prop Sub id (fun _ => 1) (Set.injOn_id _)
        (fun C hC => ⟨hAllC_min C (hSub hC), one_le_lengthAt4 (hAllC_min C (hSub hC))⟩)
      have hsum_eq : ∑ C ∈ Sub, ((1 : ℕ) : ℚ) * mixedDeg4 cs C {0} = ∑ C ∈ Sub, curveDeg4 C gen := by
        refine Finset.sum_congr rfl fun C hC => ?_
        rw [Nat.cast_one, one_mul]
        exact mixedDeg4_curve_eq_curveDeg4 (hAllC_dim C (hSub hC)).1 hch_c
          (by simp [cs, leClass4, leCap4, addClass4, addCap4, unitClass4, unitCap4])
      dsimp only [id] at hdiv
      rw [hsum_eq] at hdiv
      simpa [cs, show insert (1 : Fin 4) ({0} : Finset (Fin 4)) = {0, 1} by decide] using hdiv
    have hVertC_le : ∑ C ∈ VertC, ((Γ_onC C).card : ℚ) ≤ mixedDeg4 ![J0Class4, A0, unitClass4, unitClass4] S {0, 1} := by
      refine (Finset.sum_le_sum fun C hC => ?_).trans (hA0_div J0Class4 chamber4_J0 VertC (Finset.filter_subset _ _))
      obtain ⟨hC_all, hCv⟩ := Finset.mem_filter.mp hC
      have hmin := hAllC_min C hC_all
      have hdim := hAllC_dim C hC_all
      obtain ⟨γ0, hγ0⟩ := (Finset.mem_filter.mp hC_all).2
      have hon0 := (Finset.mem_filter.mp hγ0).2
      have hcard1 : (Γ_onC C).card ≤ 1 :=
        vertical_prime_count M F hmin.isPrime hCv (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      have hlin : MvPolynomial.X 3 - MvPolynomial.C (jetPoint M F γ0 3) ∈ C := by
        obtain ⟨f, hfne, hfin⟩ := hCv
        have hex : ∃ n, ∃ g : Polynomial BaseField, g ≠ 0 ∧ g.natDegree = n ∧ Polynomial.aeval (MvPolynomial.X 3) g ∈ C :=
          ⟨f.natDegree, f, hfne, rfl, hfin⟩
        obtain ⟨g, hgne, _, hgin⟩ := Nat.find_spec hex
        have hmin_d : ∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) q ∈ C →
            Nat.find hex ≤ q.natDegree := fun q hq hqin => Nat.find_min' hex ⟨q, hq, rfl, hqin⟩
        have hev0 : g.eval (jetPoint M F γ0 3) = 0 := by
          have h0 := RingHom.mem_ker.mp (hon0 hgin)
          have hcomp : ∀ q : Polynomial BaseField, MvPolynomial.eval (jetPoint M F γ0) (Polynomial.aeval (MvPolynomial.X 3) q) =
              q.eval (jetPoint M F γ0 3) := fun q => by
            induction q using Polynomial.induction_on' with
            | add a b ha hb => simp [map_add, ha, hb]
            | monomial n c => simp [Polynomial.eval_monomial]
          rwa [hcomp] at h0
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hev0
        have hmul : Polynomial.aeval (MvPolynomial.X (3 : Fin 4) : Poly4) g =
            (MvPolynomial.X 3 - MvPolynomial.C (jetPoint M F γ0 3)) * Polynomial.aeval (MvPolynomial.X 3) q := by
          rw [hq, map_mul]; simp
        rw [hmul] at hgin
        rcases hmin.isPrime.mem_or_mem hgin with h1 | h2
        · exact h1
        · exfalso
          have hqne : q ≠ 0 := fun h0 => hgne (by rw [hq, h0, mul_zero])
          have hdg := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (jetPoint M F γ0 3)) hqne
          rw [← hq, Polynomial.natDegree_X_sub_C] at hdg
          have := hmin_d q hqne h2; omega
      exact le_trans (by exact_mod_cast hcard1) (one_le_curveDeg4_J0_of_vertical hmin.isPrime hdim.1 hdim.2 hon0 hlin)
    have hConstYC_le : ∑ C ∈ ConstYC, ((Γ_onC C).card : ℚ) ≤ mixedDeg4 ![UClass4, A0, unitClass4, unitClass4] S {0, 1} := by
      refine (Finset.sum_le_sum fun C hC => ?_).trans (hA0_div UClass4 chamber4_U ConstYC (Finset.filter_subset _ _))
      obtain ⟨hC_all, hCnv, hCcY⟩ := Finset.mem_filter.mp hC
      have hmin := hAllC_min C hC_all
      have hdim := hAllC_dim C hC_all
      obtain ⟨γ0, hγ0⟩ := (Finset.mem_filter.mp hC_all).2
      have hon0 := (Finset.mem_filter.mp hγ0).2
      have hcard1 : (Γ_onC C).card ≤ 1 :=
        constY_prime_count M F hmin.isPrime hCcY ((Finset.filter_subset _ _).trans (hΓS_sub_pair.trans hsub))
          (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      have hdom : MvPolynomial.X 3 - MvPolynomial.C (jetPoint M F γ0 3) ∉ C := fun hm =>
        hCnv ⟨Polynomial.X - Polynomial.C (jetPoint M F γ0 3), Polynomial.X_sub_C_ne_zero _,
          by rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]; exact hm⟩
      exact le_trans (by exact_mod_cast hcard1) (one_le_curveDeg4_U_of_domZ hmin.isPrime hdim.1 hon0 hdom)
    have hCurves_props : ∀ C ∈ Curves, C.IsPrime ∧ S ≤ C ∧ DimLE4 C 1 ∧
        (∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q ∉ C) ∧
        (∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) q ∉ C) ∧
        curveDeg4 C UClass4 < (p7000 : ℚ) := fun C hC => by
      obtain ⟨hC_all, hCnv, hCnY⟩ := Finset.mem_filter.mp hC
      have hmin := hAllC_min C hC_all
      have hdim := hAllC_dim C hC_all
      have hdegU : curveDeg4 C UClass4 < (p7000 : ℚ) := by
        have h1 := hA0_div UClass4 chamber4_U {C} (Finset.singleton_subset_iff.mpr hC_all)
        rw [Finset.sum_singleton] at h1
        exact h1.trans_lt hgUA0
      exact ⟨hmin.isPrime, le_trans le_sup_left hmin.le, hdim.1,
        fun q hq hm => hCnv ⟨q, hq, by rwa [Polynomial.aeval_def, MvPolynomial.algebraMap_eq]⟩,
        fun q hq hm => hCnY ⟨q, hq, by rwa [Polynomial.aeval_def, MvPolynomial.algebraMap_eq]⟩,
        hdegU⟩
    have hCurves_22J : ∀ C ∈ Curves, IsolatedCurve22J_7014 T7014 kM L0 C := fun C hC => by
      obtain ⟨hC_all, hCnv, hCnY⟩ := Finset.mem_filter.mp hC
      obtain ⟨hCP, hSC, hdimC, _, _, hdegU⟩ := hCurves_props C hC
      obtain ⟨γ0, hγ0⟩ := (Finset.mem_filter.mp hC_all).2
      have hγ0_S : γ0 ∈ Γ_S_of S := (Finset.mem_filter.mp hγ0).1
      have hγ0_C : C ≤ pointKer4 (jetPoint M F γ0) := (Finset.mem_filter.mp hγ0).2
      have hdomZ : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) f ∉ C :=
        fun f hf hm => hCnv ⟨f, hf, hm⟩
      have hdomY : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 0) f ∉ C :=
        fun f hf hm => hCnY ⟨f, hf, hm⟩
      have heps_kM : 1000 * lamMode1 T7014 kM L0 < 129 * p7000 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 1000 (lamMode1_mono_k hk)) heps_k
      let P3 : Poly4 := if IsTypeI H0' g0 S then specFrob F0_I else specFrob F0_comb
      have hP3_cap : HasCap4 P3 A0 := by
        dsimp only [P3]; split_ifs
        · exact hasCap4_mono (by
            simp only [A0, addClass4, addCap4, scaleClass4, scaleCap4, UClass4, leClass4, leCap4, mul_zero, add_zero, mul_one]
            exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, by rw [Nat.mul_add, mul_one, Nat.add_comm]⟩)
            (hasCap4_specFrob hF0I_deg hF0I_cap)
        · exact hasCap4_mono (by
            simp only [A0, addClass4, addCap4, scaleClass4, scaleCap4, UClass4, leClass4, leCap4, mul_zero, add_zero, mul_one]
            exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, by rw [Nat.mul_add, mul_one, Nat.add_comm]⟩)
            (hasCap4_specFrob hF0comb_deg hF0comb_cap)
      have hP3_inC : P3 ∈ C := by
        have hF0S_inC : specFrob F0_S ∈ C :=
          (hAllC_min C hC_all).le (Ideal.mem_sup_right (Ideal.subset_span rfl))
        dsimp only [P3, F0_S] at hF0S_inC ⊢
        split_ifs with hI
        · rw [ite_eq_left hI] at hF0S_inC; exact hF0S_inC
        · rw [ite_eq_right hI] at hF0S_inC
          rw [hF0comb_eq, map_add, map_mul]
          have hFI_inS : specFrob F0_I ∈ S := by
            dsimp only [specFrob]; rw [Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range]
            exact S.sum_mem fun j _ => S.mul_mem_right _ (hF0I_II S hS hI j)
          exact C.add_mem (hSC hFI_inS) (C.mul_mem_left _ hF0S_inC)
      have hmin3 : (Ideal.span {P1, P2, P3}).IsMinimalPrime C := by
        refine ⟨⟨hCP, ?_⟩, fun Q ⟨hQP, hQ_ge⟩ hQ_le => ?_⟩
        · rw [Ideal.span_le]; rintro f (rfl | rfl | rfl)
          · exact hSC ((hAll_min S (Finset.mem_filter.mp hS).1).le (Ideal.subset_span (by simp)))
          · exact hSC ((hAll_min S (Finset.mem_filter.mp hS).1).le (Ideal.subset_span (by simp)))
          · exact hP3_inC
        · have hJ12_Q : J12 ≤ Q := by
            rw [Ideal.span_le]; rintro f (rfl | rfl)
            · exact hQ_ge (Ideal.subset_span (by simp))
            · exact hQ_ge (Ideal.subset_span (by simp))
          obtain ⟨S0, hS0_min, hS0_Q⟩ := Ideal.exists_minimalPrimes_le hJ12_Q
          have hS0_all : S0 ∈ AllMin := Ideal.mem_minimalPrimesFinset.mpr hS0_min
          have hS0_pt : S0 ≤ pointKer4 (jetPoint M F γ0) := hS0_Q.trans (hQ_le.trans hγ0_C)
          have hγ0_res : γ0 ∈ Γ_res := by
            dsimp only [Γ_S_of] at hγ0_S; split_ifs at hγ0_S
            · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ0_S).1).1
            · exact (Finset.mem_filter.mp hγ0_S).1
          have hγ0_pair : γ0 ∈ Γ_pair := (Finset.mem_sdiff.mp hγ0_res).1
          have hγ0_nspec : γ0 ∉ Γ_spec := (Finset.mem_sdiff.mp hγ0_res).2
          have hS0_Surfs : S0 ∈ Surfs := by
            refine Finset.mem_filter.mpr ⟨hS0_all, ?_, ?_, ?_⟩
            · intro hv; exact hγ0_nspec (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨S0, Finset.mem_filter.mpr ⟨hS0_all, hv⟩, Finset.mem_filter.mpr ⟨hγ0_pair, hS0_pt⟩⟩)))
            · intro ha
              by_cases hv : isVert S0
              · exact hγ0_nspec (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_biUnion.mpr ⟨S0, Finset.mem_filter.mpr ⟨hS0_all, hv⟩, Finset.mem_filter.mpr ⟨hγ0_pair, hS0_pt⟩⟩)))
              · exact hγ0_nspec (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨S0, Finset.mem_filter.mpr ⟨hS0_all, hv, ha⟩, Finset.mem_filter.mpr ⟨hγ0_pair, hS0_pt⟩⟩)))
            · intro hp
              by_cases hv : isVert S0
              · exact hγ0_nspec (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_biUnion.mpr ⟨S0, Finset.mem_filter.mpr ⟨hS0_all, hv⟩, Finset.mem_filter.mpr ⟨hγ0_pair, hS0_pt⟩⟩)))
              · by_cases ha : isAlgY S0
                · exact hγ0_nspec (Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨S0, Finset.mem_filter.mpr ⟨hS0_all, hv, ha⟩, Finset.mem_filter.mpr ⟨hγ0_pair, hS0_pt⟩⟩)))
                · exact hγ0_nspec (Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨S0, Finset.mem_filter.mpr ⟨hS0_all, hv, ha, hp⟩, Finset.mem_filter.mpr ⟨hγ0_pair, hS0_pt⟩⟩))
          have hP3_nS0 : P3 ∉ S0 := by
            have hRes0 := hSurfs_res S0 hS0_Surfs
            haveI : S0.IsPrime := hRes0.isPrime
            obtain ⟨hgYU0, _, _, _, hgYR00, _, _⟩ := hS_guard S0 hS0_Surfs
            dsimp only [P3]; split_ifs with hI
            · have hS0_I : IsTypeI H0' g0 S0 := by
                by_contra hS0_II
                dsimp only [Γ_S_of] at hγ0_S
                rw [ite_eq_left hI] at hγ0_S
                have hnotII := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ0_S).1).2
                exact hnotII (Finset.mem_biUnion.mpr ⟨S0, Finset.mem_filter.mpr ⟨hS0_Surfs, hS0_II⟩,
                  Finset.mem_filter.mpr ⟨hγ0_res, hS0_pt⟩⟩)
              exact surface_proper_cut hRes0 hC0 (hF0I_I S0 hS0_Surfs hS0_I) hF0I_cap hgYU0 hgYR00
            · exact surface_proper_cut hRes0 hC0 (hF0comb_nz S0 hS0_Surfs) hF0comb_cap hgYU0 hgYR00
          have hP3_Q : P3 ∈ Q := hQ_ge (Ideal.subset_span (by simp))
          have hdimQ : DimLE4 Q 1 := by
            have hS0_dim2 := (hAll_dim S0 hS0_all).1
            have hr : IsLeftRegular (Ideal.Quotient.mk S0 P3) :=
              haveI := hS0_min.isPrime
              IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hP3_nS0)
            have hle_cut : S0 ⊔ Ideal.span {P3} ≤ Q := sup_le hS0_Q ((Ideal.span_singleton_le_iff_mem Q).mpr hP3_Q)
            exact dimLE4_of_le hle_cut (dimLE4_after_section hr hS0_dim2)
          by_contra hnot_le
          obtain ⟨f, hfC, hfQ⟩ := SetLike.not_le_iff_exists.mp hnot_le
          have hr : IsLeftRegular (Ideal.Quotient.mk Q f) :=
            haveI := hQP
            IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hfQ)
          have hdim0 : DimLE4 C 0 :=
            dimLE4_of_le (sup_le hQ_le ((Ideal.span_singleton_le_iff_mem C).mpr hfC)) (dimLE4_after_section hr hdimQ)
          haveI := hCP
          exact not_dimLE4_zero_of_domZ hdomZ hdim0
      have hL0_ge := env4_ge ((xbar.1.1 + ybar.1.1 + C0.1 : ℤ) - 3)
        ((xbar.1.2.1 + ybar.1.2.1 + C0.2.1 : ℤ) - 2)
        ((xbar.1.2.2.1 + ybar.1.2.2.1 + C0.2.2.1 : ℤ) - 1)
        ((xbar.1.2.2.2 + ybar.1.2.2.2 + C0.2.2.2 : ℤ) - 3)
      have hsum1 : xbar.1.1 + ybar.1.1 + C0.1 ≤ L0.1 + 3 := by
        have := hL0_ge.1; dsimp only [L0, pairL0]; omega
      have hsum2 : xbar.1.2.1 + ybar.1.2.1 + C0.2.1 ≤ L0.2.1 + 2 := by
        have := hL0_ge.2.1; dsimp only [L0, pairL0]; omega
      have hsum3 : xbar.1.2.2.1 + ybar.1.2.2.1 + C0.2.2.1 ≤ L0.2.2.1 + 1 := by
        have := hL0_ge.2.2.1; dsimp only [L0, pairL0]; omega
      have hsum4 : xbar.1.2.2.2 + ybar.1.2.2.2 + C0.2.2.2 ≤ L0.2.2.2 + 3 := by
        have := hL0_ge.2.2.2; dsimp only [L0, pairL0]; omega
      exact isolatedCurve22J_of_minimalPrime hL0_ch hL0_pos heps_kM hCP hdimC hdomZ hdomY hdegU
        hxbar hybar hC0 hsum1 hsum2 hsum3 hsum4 (hasCap4_mono hle_x hP1_cap) (hasCap4_mono hle_y hP2_cap) hP3_cap hmin3
    -- Construct `FiveSliceData S Curves` and partition `Curves` into the 5 disjoint groups!
    obtain ⟨data⟩ := exists_five_slice_data hRes hgYU hgZU hgJU hgKU Curves hCurves_props
    let G1 := Curves.filter fun C => if h : C ∈ Curves then ¬ CurveFull data F0_S g0 C h else False
    let G2 := Curves.filter fun C => if h : C ∈ Curves then CurveFull data F0_S g0 C h ∧ ¬ (g0 = 0 ∨ CurveGood data F0_S g0 C h) else False
    let G3 := Curves.filter fun C => if h : C ∈ Curves then CurveFull data F0_S g0 C h ∧ (g0 = 0 ∨ CurveGood data F0_S g0 C h) ∧ ¬ CurveFull data F1_S g1 C h else False
    let G4 := Curves.filter fun C => if h : C ∈ Curves then CurveFull data F0_S g0 C h ∧ (g0 = 0 ∨ CurveGood data F0_S g0 C h) ∧ CurveFull data F1_S g1 C h ∧ ¬ CurveGood data F1_S g1 C h else False
    let G5 := Curves.filter fun C => if h : C ∈ Curves then CurveFull data F0_S g0 C h ∧ (g0 = 0 ∨ CurveGood data F0_S g0 C h) ∧ CurveFull data F1_S g1 C h ∧ CurveGood data F1_S g1 C h else False
    have hCurves_part : ∑ C ∈ Curves, ((Γ_onC C).card : ℚ) ≤
        ∑ C ∈ G1, ((Γ_onC C).card : ℚ) + ∑ C ∈ G2, ((Γ_onC C).card : ℚ) +
        ∑ C ∈ G3, ((Γ_onC C).card : ℚ) + ∑ C ∈ G4, ((Γ_onC C).card : ℚ) +
        ∑ C ∈ G5, ((Γ_onC C).card : ℚ) := by
      have hsub_u : Curves ⊆ G1 ∪ G2 ∪ G3 ∪ G4 ∪ G5 := fun C hC => by
        by_cases hf0 : CurveFull data F0_S g0 C hC
        · by_cases hg0' : g0 = 0 ∨ CurveGood data F0_S g0 C hC
          · by_cases hf1 : CurveFull data F1_S g1 C hC
            · by_cases hg1' : CurveGood data F1_S g1 C hC
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, by simp [hC, hf0, hg0', hf1, hg1']⟩)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, by simp [hC, hf0, hg0', hf1, hg1']⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, by simp [hC, hf0, hg0', hf1]⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, by simp [hC, hf0, hg0']⟩))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hC, by simp [hC, hf0]⟩))))
      have hle_u := Finset.sum_le_sum_of_subset_of_nonneg (f := fun C => ((Γ_onC C).card : ℚ))
        hsub_u (fun _ _ _ => Nat.cast_nonneg _)
      have hunion_le : ∀ A B : Finset (Ideal Poly4),
          ∑ C ∈ A ∪ B, ((Γ_onC C).card : ℚ) ≤ ∑ C ∈ A, ((Γ_onC C).card : ℚ) + ∑ C ∈ B, ((Γ_onC C).card : ℚ) :=
        fun A B => by
          have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun C => ((Γ_onC C).card : ℚ))
          have hnn : 0 ≤ ∑ C ∈ A ∩ B, ((Γ_onC C).card : ℚ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          linarith
      linarith [hle_u, hunion_le (G1 ∪ G2 ∪ G3 ∪ G4) G5, hunion_le (G1 ∪ G2 ∪ G3) G4,
        hunion_le (G1 ∪ G2) G3, hunion_le G1 G2]
    have h22J_C : ∀ C ∈ Curves, ((Γ_onC C).card : ℚ) ≤ ((K : ℚ) / 10000) * curveDeg4 C (L0, 0) := fun C hC => by
      have h1 := h22J M F hlo hhi L0 C (hCurves_22J C hC) (Γ_onC C)
        ((Finset.filter_subset _ _).trans (hΓS_sub_pair.trans hsub))
        (fun γ hγ f hf => RingHom.mem_ker.mp ((Finset.mem_filter.mp hγ).2 hf))
      rw [deg4Cap_eq_curveDeg4 (hCurves_props C hC).2.2.1 hL0_ch] at h1
      have hdeg_nn : 0 ≤ curveDeg4 C (L0, 0) := mixedDeg4_nonneg _ C {0} (by simpa using (hCurves_props C hC).2.2.1)
      have hK_Q : (Kcost1 T7014 kM L0 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK_le
      have h1' : (10000 : ℚ) * ((Γ_onC C).card : ℚ) ≤ (K : ℚ) * curveDeg4 C (L0, 0) := by
        have hcast : ((10000 * (Γ_onC C).card : ℕ) : ℚ) = (10000 : ℚ) * ((Γ_onC C).card : ℚ) := by push_cast; ring
        rw [← hcast]; exact h1.trans (mul_le_mul_of_nonneg_right hK_Q hdeg_nn)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℚ) < 10000), mul_comm]
      exact h1'
    have hG1_le : ∑ C ∈ G1, ((Γ_onC C).card : ℚ) ≤ (1 / (r0 : ℚ)) * ∑ C ∈ G1, curveDeg4 C Dcl := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun C hC => ?_
      obtain ⟨hC_in, hcond⟩ := Finset.mem_filter.mp hC
      rw [dif_pos hC_in] at hcond
      have hC_all := (Finset.mem_filter.mp hC_in).1
      have hprops := hCurves_props C hC_in
      have hF0_inC : specFrob F0_S ∈ C := (hAllC_min C hC_all).le (Ideal.mem_sup_right (Ideal.subset_span rfl))
      have hnf := (curve_nonfull_count M F data hC_in hprops.1 hprops.2.2.1 hC0 hF0_deg hF0_cap hcond
        (jetPoint_injOn M F) ((Finset.filter_subset _ _).trans (hΓS_sub_pair.trans hsub))
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        (fun r hr γ hγ => hΓS_vanF0 r hr γ (Finset.mem_filter.mp hγ).1)).2 hF0_inC
      have ha1_eq : addClass4 R0 (scaleClass4 ((B0 - 1) * p7000) UClass4) = a1 := by
        simp [R0, a1, addClass4, addCap4, scaleClass4, scaleCap4, UClass4]
      rw [ha1_eq] at hnf
      have hg0n : g0 ≠ 0 := by
        intro hzero
        apply hcond
        rw [curveFull_iff_forall_hasseDeriv_mem]
        intro j hj
        have hj0 : j = 0 := by omega
        simpa [hj0] using hF0_inC
      have hr0_a1 : leClass4 (scaleClass4 r0 a1) Dcl := by
        dsimp only [Dcl, pairDcl]
        rw [if_neg hg0n]
        change leClass4 (scaleClass4 r0 a1) (maxClass4 (scaleClass4 r0 a1) A1)
        exact leClass4_max_left (scaleClass4 r0 a1) A1
      have hsc := curveDeg4_mono hprops.2.2.1 (chamber4_scale hC0 r0) hDcl_ch hr0_a1
      rw [curveDeg4_scale hprops.2.2.1 hC0 r0] at hsc
      have hr0_pos : (0 : ℚ) < (r0 : ℚ) := by positivity
      have hdiv : curveDeg4 C a1 ≤ (1 / (r0 : ℚ)) * curveDeg4 C Dcl := by
        rw [one_div_mul_eq_div, le_div_iff₀ hr0_pos, mul_comm]; exact hsc
      exact hnf.trans hdiv
    have hG3_le : ∑ C ∈ G3, ((Γ_onC C).card : ℚ) ≤ ∑ C ∈ G3, curveDeg4 C Dcl := by
      refine Finset.sum_le_sum fun C hC => ?_
      obtain ⟨hC_in, hcond⟩ := Finset.mem_filter.mp hC
      rw [dif_pos hC_in] at hcond
      have hprops := hCurves_props C hC_in
      have hnf := curve_nonfull_count M F data hC_in hprops.1 hprops.2.2.1 hC1 hF1_deg hF1_cap hcond.2.2
        (jetPoint_injOn M F) ((Finset.filter_subset _ _).trans (hΓS_sub_pair.trans hsub))
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        (fun r hr γ hγ => hΓS_vanF1 r hr γ (Finset.mem_filter.mp hγ).1)
      have hA1_eq : addClass4 R1 (scaleClass4 (B1 * p7000) UClass4) = A1 := by
        simp only [R1, A1, addClass4, addCap4, scaleClass4, scaleCap4, UClass4, mul_zero, add_zero, mul_one]
        exact Prod.ext rfl (by rw [Nat.mul_add, mul_one, Nat.add_comm])
      have ha1'_le : leClass4 (addClass4 R1 (scaleClass4 ((B1 - 1) * p7000) UClass4)) A1 := by
        simp only [R1, A1, addClass4, addCap4, scaleClass4, scaleCap4, UClass4, leClass4, leCap4, mul_zero, add_zero, mul_one]
        refine ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, ?_⟩
        have hsub1 : (B1 - 1) * p7000 ≤ B1 * p7000 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        rw [Nat.mul_add, mul_one, Nat.add_comm]
        exact Nat.add_le_add_right hsub1 B1
      have hleA1 : ((Γ_onC C).card : ℚ) ≤ curveDeg4 C A1 := by
        by_cases hm : specFrob F1_S ∈ C
        · exact (hnf.2 hm).trans (curveDeg4_mono hprops.2.2.1 (chamber4_add hC1 (chamber4_scale chamber4_U _)) hC1 ha1'_le)
        · rw [hA1_eq] at hnf; exact hnf.1 hm
      exact hleA1.trans (curveDeg4_mono hprops.2.2.1 hC1 hDcl_ch (by
        dsimp only [Dcl, pairDcl]
        split
        · exact leClass4_refl A1
        change leClass4 A1 (maxClass4 (scaleClass4 r0 a1) A1)
        exact leClass4_max_right (scaleClass4 r0 a1) A1))
    have hG5_le : ∑ C ∈ G5, ((Γ_onC C).card : ℚ) ≤
        ∑ C ∈ G5, curveDeg4 C Dcl + (1 / 10000 : ℚ) * ∑ C ∈ G5, curveDeg4 C (N, 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun C hC => ?_
      have hC_in := (Finset.mem_filter.mp hC).1
      exact (h22J_C C hC_in).trans (curveDeg4_envelope_26C (hCurves_props C hC_in).2.2.1 hC0 hC1)
    have hG1_G35_disj : Disjoint G1 (G3 ∪ G5) := by
      rw [Finset.disjoint_left]; intro C hC1 hC35
      have hC_in := (Finset.mem_filter.mp hC1).1
      have h1 := (Finset.mem_filter.mp hC1).2; rw [dif_pos hC_in] at h1
      rcases Finset.mem_union.mp hC35 with h3 | h5
      · have h := (Finset.mem_filter.mp h3).2; rw [dif_pos hC_in] at h; exact h1 h.1
      · have h := (Finset.mem_filter.mp h5).2; rw [dif_pos hC_in] at h; exact h1 h.1
    have hG3_G5_disj : Disjoint G3 G5 := by
      rw [Finset.disjoint_left]; intro C h3 h5
      have hC_in := (Finset.mem_filter.mp h3).1
      have hc3 := (Finset.mem_filter.mp h3).2; rw [dif_pos hC_in] at hc3
      have hc5 := (Finset.mem_filter.mp h5).2; rw [dif_pos hC_in] at hc5
      exact hc3.2.2 hc5.2.2.1
    -- Combine `G1` + `r0 * (G3 ∪ G5)` via `surface_cycle_mult_gen` on ALL 5 generators!
    have hmult_Dcl : (1 / (r0 : ℚ)) * ∑ C ∈ G1, curveDeg4 C Dcl +
        ∑ C ∈ G3, curveDeg4 C Dcl + ∑ C ∈ G5, curveDeg4 C Dcl ≤
        ((Dcl.2 : ℚ) * mixedDeg4 ![UClass4, A0, unitClass4, unitClass4] S {0, 1} +
          ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, A0, unitClass4, unitClass4] S {0, 1} +
          ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, A0, unitClass4, unitClass4] S {0, 1} +
          ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, A0, unitClass4, unitClass4] S {0, 1} +
          ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, A0, unitClass4, unitClass4] S {0, 1}) / (r0 : ℚ) := by
      have hgen_m : ∀ idx : Fin 5,
          ∑ C ∈ G1, curveDeg4 C (data.gen idx) + (r0 : ℚ) * (∑ C ∈ G3 ∪ G5, curveDeg4 C (data.gen idx)) ≤
            mixedDeg4 ![data.gen idx, A0, unitClass4, unitClass4] S {0, 1} := fun idx => by
        have h := surface_cycle_first20 hRes data idx hC0 hF0_deg hF0_cap hF0_prop
          (Finset.filter_subset _ _) (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          hG1_G35_disj
          (fun C hC => (hAllC_min C (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1).le (Ideal.mem_sup_right (Ideal.subset_span rfl)))
          (fun C hC => by
            have hC_in : C ∈ Curves := (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) hC
            exact (hAllC_min C (Finset.mem_filter.mp hC_in).1).le (Ideal.mem_sup_right (Ideal.subset_span rfl)))
          (fun C hC => by
            have hC_in : C ∈ Curves := (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) hC
            rcases Finset.mem_union.mp hC with h3 | h5
            · have h' := (Finset.mem_filter.mp h3).2; rw [dif_pos hC_in] at h'; exact h'.2.1
            · have h' := (Finset.mem_filter.mp h5).2; rw [dif_pos hC_in] at h'; exact h'.2.1)
        have hA0_eq : addClass4 R0 (scaleClass4 (B0 * p7000) UClass4) = A0 := by
          simp only [R0, A0, addClass4, addCap4, scaleClass4, scaleCap4, UClass4, mul_zero, add_zero, mul_one]
          exact Prod.ext rfl (by rw [Nat.mul_add, mul_one, Nat.add_comm])
        rw [hA0_eq] at h; exact h
      have h0 := hgen_m 0; have h1 := hgen_m 1; have h2 := hgen_m 2; have h3 := hgen_m 3; have h4 := hgen_m 4
      simp only [data.gen_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
      have hdecomp_sum : ∀ Sub : Finset (Ideal Poly4), Sub ⊆ Curves →
          ∑ C ∈ Sub, curveDeg4 C Dcl =
            (Dcl.2 : ℚ) * ∑ C ∈ Sub, curveDeg4 C UClass4 +
            ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ Sub, curveDeg4 C Y0Class4 +
            ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * ∑ C ∈ Sub, curveDeg4 C Z0Class4 +
            ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ Sub, curveDeg4 C J0Class4 +
            ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * ∑ C ∈ Sub, curveDeg4 C K0Class4 := fun Sub hSub => by
        rw [Finset.sum_congr rfl fun C hC => curveDeg4_decomp (hCurves_props C (hSub hC)).2.2.1 hDcl_ch]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hdecomp_sum G1 (Finset.filter_subset _ _), hdecomp_sum G3 (Finset.filter_subset _ _),
        hdecomp_sum G5 (Finset.filter_subset _ _)]
      have hunion_gen : ∀ g : Class4, ∑ C ∈ G3 ∪ G5, curveDeg4 C g =
          ∑ C ∈ G3, curveDeg4 C g + ∑ C ∈ G5, curveDeg4 C g := fun g => Finset.sum_union hG3_G5_disj
      rw [hunion_gen UClass4] at h0; rw [hunion_gen Y0Class4] at h1
      rw [hunion_gen Z0Class4] at h2; rw [hunion_gen J0Class4] at h3; rw [hunion_gen K0Class4] at h4
      have hr0_pos : (0 : ℚ) < (r0 : ℚ) := by positivity
      rw [le_div_iff₀ hr0_pos]
      have hcomb := add_le_add (add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg Dcl.2))
        (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (Dcl.1.1 - Dcl.1.2.1))))
        (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1))))
        (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (Dcl.1.2.2.2 - Dcl.1.2.1))))
        (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2)))
      have hlin_lhs : ((1 / (r0 : ℚ)) * ((Dcl.2 : ℚ) * ∑ C ∈ G1, curveDeg4 C UClass4 +
            ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G1, curveDeg4 C Y0Class4 +
            ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * ∑ C ∈ G1, curveDeg4 C Z0Class4 +
            ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G1, curveDeg4 C J0Class4 +
            ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * ∑ C ∈ G1, curveDeg4 C K0Class4) +
          ((Dcl.2 : ℚ) * ∑ C ∈ G3, curveDeg4 C UClass4 +
            ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G3, curveDeg4 C Y0Class4 +
            ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * ∑ C ∈ G3, curveDeg4 C Z0Class4 +
            ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G3, curveDeg4 C J0Class4 +
            ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * ∑ C ∈ G3, curveDeg4 C K0Class4) +
          ((Dcl.2 : ℚ) * ∑ C ∈ G5, curveDeg4 C UClass4 +
            ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G5, curveDeg4 C Y0Class4 +
            ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * ∑ C ∈ G5, curveDeg4 C Z0Class4 +
            ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G5, curveDeg4 C J0Class4 +
            ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * ∑ C ∈ G5, curveDeg4 C K0Class4)) * (r0 : ℚ) =
          (Dcl.2 : ℚ) * (∑ C ∈ G1, curveDeg4 C UClass4 + (r0 : ℚ) * (∑ C ∈ G3, curveDeg4 C UClass4 + ∑ C ∈ G5, curveDeg4 C UClass4)) +
          ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * (∑ C ∈ G1, curveDeg4 C Y0Class4 + (r0 : ℚ) * (∑ C ∈ G3, curveDeg4 C Y0Class4 + ∑ C ∈ G5, curveDeg4 C Y0Class4)) +
          ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * (∑ C ∈ G1, curveDeg4 C Z0Class4 + (r0 : ℚ) * (∑ C ∈ G3, curveDeg4 C Z0Class4 + ∑ C ∈ G5, curveDeg4 C Z0Class4)) +
          ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * (∑ C ∈ G1, curveDeg4 C J0Class4 + (r0 : ℚ) * (∑ C ∈ G3, curveDeg4 C J0Class4 + ∑ C ∈ G5, curveDeg4 C J0Class4)) +
          ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * (∑ C ∈ G1, curveDeg4 C K0Class4 + (r0 : ℚ) * (∑ C ∈ G3, curveDeg4 C K0Class4 + ∑ C ∈ G5, curveDeg4 C K0Class4)) := by
        field_simp [hr0_pos.ne']; ring
      rw [hlin_lhs]; exact hcomb
    -- Bound `G5` against `(N, 0)` via `surface_26F_good_gen` on generators `Y0, Z0, J0, K0`:
    have hG5_N_le : ∑ C ∈ G5, curveDeg4 C (N, 0) ≤
        ((N.1 - N.2.1 : ℕ) : ℚ) * (mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
        ((N.2.2.2 - 2 * N.2.2.1 : ℕ) : ℚ) * (mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
        ((N.2.2.2 - N.2.1 : ℕ) : ℚ) * (mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
        ((N.2.1 + N.2.2.1 - N.2.2.2 : ℕ) : ℚ) * (mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) := by
      have hgen_f : ∀ idx : Fin 5,
          ∑ C ∈ G5, curveDeg4 C (data.gen idx) ≤
            mixedDeg4 ![data.gen idx, R1, unitClass4, unitClass4] S {0, 1} / (r1 : ℚ) +
              ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg4 ![data.gen idx, UClass4, unitClass4, unitClass4] S {0, 1} := fun idx =>
        surface_26F_good_gen hRes data idx hC1 hF1_nz hF1_deg hF1_cap hF1_prop (Finset.filter_subset _ _)
          (fun C hC => by
            have hC_in := (Finset.mem_filter.mp hC).1
            have h' := (Finset.mem_filter.mp hC).2; rw [dif_pos hC_in] at h'; exact h'.2.2.2)
      have h1 := hgen_f 1; have h2 := hgen_f 2; have h3 := hgen_f 3; have h4 := hgen_f 4
      simp only [data.gen_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
      rw [Finset.sum_congr rfl fun C hC => curveDeg4_decomp (hCurves_props C (Finset.mem_filter.mp hC).1).2.2.1 hN_ch]
      simp only [Nat.cast_zero, zero_mul, zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))
    -- Bound `G2` and `G4` via `h22J_C` + `surface_25V_exc_gen` on generators `Y0, Z0, J0, K0`:
    have hG2_le : ∑ C ∈ G2, ((Γ_onC C).card : ℚ) ≤
        ((K : ℚ) / 10000) * (beta0 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, R0, unitClass4, unitClass4] S {0, 1})) := by
      have hstep1 : ∑ C ∈ G2, ((Γ_onC C).card : ℚ) ≤ ((K : ℚ) / 10000) * ∑ C ∈ G2, curveDeg4 C (L0, 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun C hC => h22J_C C (Finset.mem_filter.mp hC).1
      refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hgen_e : ∀ idx : Fin 5,
          ∑ C ∈ G2, curveDeg4 C (data.gen idx) ≤
            beta0 * mixedDeg4 ![data.gen idx, R0, unitClass4, unitClass4] S {0, 1} := fun idx =>
        surface_exc_first20 hRes data idx hC0 hB0_lt hF0_nz hF0_deg hF0_cap (Finset.filter_subset _ _)
          (fun C hC => by
            have hC_in := (Finset.mem_filter.mp hC).1
            have h' := (Finset.mem_filter.mp hC).2; rw [dif_pos hC_in] at h'; exact h')
      have h1 := hgen_e 1; have h2 := hgen_e 2; have h3 := hgen_e 3; have h4 := hgen_e 4
      simp only [data.gen_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
      rw [Finset.sum_congr rfl fun C hC => curveDeg4_decomp (hCurves_props C (Finset.mem_filter.mp hC).1).2.2.1 hL0_ch]
      simp only [Nat.cast_zero, zero_mul, zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsum := add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (L0.1 - L0.2.1)))
        (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (L0.2.2.2 - 2 * L0.2.2.1))))
        (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (L0.2.2.2 - L0.2.1))))
        (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (L0.2.1 + L0.2.2.1 - L0.2.2.2)))
      exact hsum.trans_eq (by ring)
    have hG4_le : ∑ C ∈ G4, ((Γ_onC C).card : ℚ) ≤
        ((K : ℚ) / 10000) * (beta1 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1})) := by
      have hstep1 : ∑ C ∈ G4, ((Γ_onC C).card : ℚ) ≤ ((K : ℚ) / 10000) * ∑ C ∈ G4, curveDeg4 C (L0, 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun C hC => h22J_C C (Finset.mem_filter.mp hC).1
      refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hgen_e : ∀ idx : Fin 5,
          ∑ C ∈ G4, curveDeg4 C (data.gen idx) ≤
            beta1 * mixedDeg4 ![data.gen idx, R1, unitClass4, unitClass4] S {0, 1} := fun idx =>
        surface_25V_exc_gen hRes data idx hC1 hB1_lt hg1 hF1_nz hF1_deg hF1_cap (Finset.filter_subset _ _)
          (fun C hC => by
            have hC_in := (Finset.mem_filter.mp hC).1
            have h' := (Finset.mem_filter.mp hC).2; rw [dif_pos hC_in] at h'; exact h'.2.2)
      have h1 := hgen_e 1; have h2 := hgen_e 2; have h3 := hgen_e 3; have h4 := hgen_e 4
      simp only [data.gen_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
      rw [Finset.sum_congr rfl fun C hC => curveDeg4_decomp (hCurves_props C (Finset.mem_filter.mp hC).1).2.2.1 hL0_ch]
      simp only [Nat.cast_zero, zero_mul, zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsum := add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (L0.1 - L0.2.1)))
        (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (L0.2.2.2 - 2 * L0.2.2.1))))
        (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (L0.2.2.2 - L0.2.1))))
        (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (L0.2.1 + L0.2.2.1 - L0.2.2.2)))
      exact hsum.trans_eq (by ring)
    have hAllC_part : ((Γ_S_of S).card : ℚ) ≤
        ∑ C ∈ VertC, ((Γ_onC C).card : ℚ) + ∑ C ∈ ConstYC, ((Γ_onC C).card : ℚ) +
        ∑ C ∈ Curves, ((Γ_onC C).card : ℚ) := by
      have hbi : ((Γ_S_of S).card : ℚ) ≤ ∑ C ∈ AllC, ((Γ_onC C).card : ℚ) := by
        exact_mod_cast (Finset.card_le_card hAllC_cov).trans Finset.card_biUnion_le
      have hsub_all : AllC ⊆ VertC ∪ ConstYC ∪ Curves := fun C hC => by
        by_cases hv : isVert C
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hC, hv⟩))
        · by_cases hy' : isConstY C
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, hv, hy'⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, hv, hy'⟩)
      have hle_u := Finset.sum_le_sum_of_subset_of_nonneg (f := fun C => ((Γ_onC C).card : ℚ))
        hsub_all (fun _ _ _ => Nat.cast_nonneg _)
      have u1 : ∑ C ∈ (VertC ∪ ConstYC) ∪ Curves, ((Γ_onC C).card : ℚ) ≤
          ∑ C ∈ VertC ∪ ConstYC, ((Γ_onC C).card : ℚ) + ∑ C ∈ Curves, ((Γ_onC C).card : ℚ) := by
        have := Finset.sum_union_inter (s₁ := VertC ∪ ConstYC) (s₂ := Curves) (f := fun C => ((Γ_onC C).card : ℚ))
        have hnn : 0 ≤ ∑ C ∈ (VertC ∪ ConstYC) ∩ Curves, ((Γ_onC C).card : ℚ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        linarith
      have u2 : ∑ C ∈ VertC ∪ ConstYC, ((Γ_onC C).card : ℚ) ≤
          ∑ C ∈ VertC, ((Γ_onC C).card : ℚ) + ∑ C ∈ ConstYC, ((Γ_onC C).card : ℚ) := by
        have := Finset.sum_union_inter (s₁ := VertC) (s₂ := ConstYC) (f := fun C => ((Γ_onC C).card : ℚ))
        have hnn : 0 ≤ ∑ C ∈ VertC ∩ ConstYC, ((Γ_onC C).card : ℚ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        linarith
      linarith
    have hG5_N_scaled := mul_le_mul_of_nonneg_left hG5_N_le (by norm_num : (0 : ℚ) ≤ 1 / 10000)
    have hG24 : ∑ C ∈ G2, ((Γ_onC C).card : ℚ) + ∑ C ∈ G4, ((Γ_onC C).card : ℚ) ≤
        ((K : ℚ) / 10000) * (beta0 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, R0, unitClass4, unitClass4] S {0, 1}) +
          beta1 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1})) := by
      rw [mul_add]; exact add_le_add hG2_le hG4_le
    dsimp only [surfRHS]
    linarith [hAllC_part, hVertC_le, hConstYC_le, hCurves_part, hG1_le, hG3_le, hG5_le, hmult_Dcl,
      hG5_N_scaled, hG24]
  -- Step 5: Sum `surfRHS S` over `S ∈ Surfs` and recombine into `pairCostQ`!
  have hSurf_min : ∀ S ∈ Surfs, J12.IsMinimalPrime S := fun S hS => hAll_min S (Finset.mem_filter.mp hS).1
  have hsum_I4 : ∀ E0 E1 : Class4, Chamber4 E0.1 → Chamber4 E1.1 →
      ∑ S ∈ Surfs, mixedDeg4 ![E0, E1, unitClass4, unitClass4] S {0, 1} ≤ (I4 x y E0 E1 : ℚ) := fun E0 E1 h0 h1 =>
    sum_surfs_mixedDeg4_le_I4 hx hy h0 h1 hP1_irr hndvd hP1_cap hP2_cap Surfs hSurf_min
  have hres_card : (Γ_res.card : ℚ) ≤
      (I4 x y J0Class4 A0 : ℚ) + (I4 x y UClass4 A0 : ℚ) +
      (I4 x y Dcl A0 : ℚ) / (r0 : ℚ) +
      (I4 x y (N, 0) A1hat : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
      ((K : ℚ) / 10000) * (beta0 * (I4 x y (L0, 0) R0 : ℚ) + beta1 * (I4 x y (L0, 0) R1 : ℚ)) := by
    have hbi : (Γ_res.card : ℚ) ≤ ∑ S ∈ Surfs, ((Γ_S_of S).card : ℚ) := by
      exact_mod_cast (Finset.card_le_card hres_cov).trans Finset.card_biUnion_le
    have hsum_s : ∑ S ∈ Surfs, ((Γ_S_of S).card : ℚ) ≤ ∑ S ∈ Surfs, surfRHS S :=
      Finset.sum_le_sum hper_surf
    refine (hbi.trans hsum_s).trans ?_
    dsimp only [surfRHS]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    have s_JA0 := hsum_I4 J0Class4 A0 chamber4_J0 hC0
    have s_UA0 := hsum_I4 UClass4 A0 chamber4_U hC0
    have s_YA0 := hsum_I4 Y0Class4 A0 chamber4_Y0 hC0
    have s_ZA0 := hsum_I4 Z0Class4 A0 chamber4_Z0 hC0
    have s_KA0 := hsum_I4 K0Class4 A0 chamber4_K0 hC0
    have s_YR1 := hsum_I4 Y0Class4 R1 chamber4_Y0 hC1
    have s_ZR1 := hsum_I4 Z0Class4 R1 chamber4_Z0 hC1
    have s_JR1 := hsum_I4 J0Class4 R1 chamber4_J0 hC1
    have s_KR1 := hsum_I4 K0Class4 R1 chamber4_K0 hC1
    have s_YU := hsum_I4 Y0Class4 UClass4 chamber4_Y0 chamber4_U
    have s_ZU := hsum_I4 Z0Class4 UClass4 chamber4_Z0 chamber4_U
    have s_JU := hsum_I4 J0Class4 UClass4 chamber4_J0 chamber4_U
    have s_KU := hsum_I4 K0Class4 UClass4 chamber4_K0 chamber4_U
    have s_YR0 := hsum_I4 Y0Class4 R0 chamber4_Y0 hC0
    have s_ZR0 := hsum_I4 Z0Class4 R0 chamber4_Z0 hC0
    have s_JR0 := hsum_I4 J0Class4 R0 chamber4_J0 hC0
    have s_KR0 := hsum_I4 K0Class4 R0 chamber4_K0 hC0
    have hD_dec := I4_decomp_slot2 x y Dcl A0 hDcl_ch
    have hN_dec := I4_decomp_slot2 x y (N, 0) A1hat hN_ch
    have hL0_R0 := I4_decomp_slot2 x y (L0, 0) R0 hL0_ch
    have hL0_R1 := I4_decomp_slot2 x y (L0, 0) R1 hL0_ch
    have hA1Y := I4_A1hat_decomp x y Y0Class4 C1 B1 g1
    have hA1Z := I4_A1hat_decomp x y Z0Class4 C1 B1 g1
    have hA1J := I4_A1hat_decomp x y J0Class4 C1 B1 g1
    have hA1K := I4_A1hat_decomp x y K0Class4 C1 B1 g1
    have hbeta0_nn : 0 ≤ beta0 := le_trans (by norm_num) (le_max_left _ _)
    have hbeta1_nn : 0 ≤ beta1 := le_trans (by norm_num) (le_max_left _ _)
    have hr0_pos : (0 : ℚ) < (r0 : ℚ) := by positivity
    have hr1_pos : (0 : ℚ) < (r1 : ℚ) := by positivity
    have htermD : ((Dcl.2 : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![UClass4, A0, unitClass4, unitClass4] S {0, 1} +
        ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Y0Class4, A0, unitClass4, unitClass4] S {0, 1} +
        ((Dcl.1.2.2.2 - 2 * Dcl.1.2.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Z0Class4, A0, unitClass4, unitClass4] S {0, 1} +
        ((Dcl.1.2.2.2 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![J0Class4, A0, unitClass4, unitClass4] S {0, 1} +
        ((Dcl.1.2.1 + Dcl.1.2.2.1 - Dcl.1.2.2.2 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![K0Class4, A0, unitClass4, unitClass4] S {0, 1}) / (r0 : ℚ) ≤
        (I4 x y Dcl A0 : ℚ) / (r0 : ℚ) := by
      apply div_le_div_of_nonneg_right _ hr0_pos.le
      rw [hD_dec]
      exact add_le_add (add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left s_UA0 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left s_YA0 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left s_ZA0 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left s_JA0 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left s_KA0 (Nat.cast_nonneg _))
    have htermN : (1 / 10000 : ℚ) * (
        ((N.1 - N.2.1 : ℕ) : ℚ) * ((∑ S ∈ Surfs, mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Y0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
        ((N.2.2.2 - 2 * N.2.2.1 : ℕ) : ℚ) * ((∑ S ∈ Surfs, mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Z0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
        ((N.2.2.2 - N.2.1 : ℕ) : ℚ) * ((∑ S ∈ Surfs, mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1}) +
        ((N.2.1 + N.2.2.1 - N.2.2.2 : ℕ) : ℚ) * ((∑ S ∈ Surfs, mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![K0Class4, UClass4, unitClass4, unitClass4] S {0, 1})) ≤
        (I4 x y (N, 0) A1hat : ℚ) / ((r1 * 10000 : ℕ) : ℚ) := by
      have hY1 : (∑ S ∈ Surfs, mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Y0Class4, UClass4, unitClass4, unitClass4] S {0, 1} ≤
          (I4 x y Y0Class4 A1hat : ℚ) / (r1 : ℚ) := by
        rw [← hA1Y]; exact add_le_add (div_le_div_of_nonneg_right s_YR1 hr1_pos.le) (mul_le_mul_of_nonneg_left s_YU (Nat.cast_nonneg _))
      have hZ1 : (∑ S ∈ Surfs, mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Z0Class4, UClass4, unitClass4, unitClass4] S {0, 1} ≤
          (I4 x y Z0Class4 A1hat : ℚ) / (r1 : ℚ) := by
        rw [← hA1Z]; exact add_le_add (div_le_div_of_nonneg_right s_ZR1 hr1_pos.le) (mul_le_mul_of_nonneg_left s_ZU (Nat.cast_nonneg _))
      have hJ1 : (∑ S ∈ Surfs, mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![J0Class4, UClass4, unitClass4, unitClass4] S {0, 1} ≤
          (I4 x y J0Class4 A1hat : ℚ) / (r1 : ℚ) := by
        rw [← hA1J]; exact add_le_add (div_le_div_of_nonneg_right s_JR1 hr1_pos.le) (mul_le_mul_of_nonneg_left s_JU (Nat.cast_nonneg _))
      have hK1 : (∑ S ∈ Surfs, mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![K0Class4, UClass4, unitClass4, unitClass4] S {0, 1} ≤
          (I4 x y K0Class4 A1hat : ℚ) / (r1 : ℚ) := by
        rw [← hA1K]; exact add_le_add (div_le_div_of_nonneg_right s_KR1 hr1_pos.le) (mul_le_mul_of_nonneg_left s_KU (Nat.cast_nonneg _))
      have hsum4 := add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hY1 (Nat.cast_nonneg (N.1 - N.2.1)))
        (mul_le_mul_of_nonneg_left hZ1 (Nat.cast_nonneg (N.2.2.2 - 2 * N.2.2.1))))
        (mul_le_mul_of_nonneg_left hJ1 (Nat.cast_nonneg (N.2.2.2 - N.2.1))))
        (mul_le_mul_of_nonneg_left hK1 (Nat.cast_nonneg (N.2.1 + N.2.2.1 - N.2.2.2)))
      have hscaled := mul_le_mul_of_nonneg_left hsum4 (by norm_num : (0 : ℚ) ≤ 1 / 10000)
      refine hscaled.trans_eq ?_
      rw [hN_dec]; simp only [Nat.cast_zero, zero_mul, zero_add]
      push_cast; field_simp [hr1_pos.ne']
    have htermR0 : ((L0.1 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Y0Class4, R0, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Z0Class4, R0, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![J0Class4, R0, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![K0Class4, R0, unitClass4, unitClass4] S {0, 1} ≤
        (I4 x y (L0, 0) R0 : ℚ) := by
      rw [hL0_R0]; simp only [Nat.cast_zero, zero_mul, zero_add]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left s_YR0 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left s_ZR0 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left s_JR0 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left s_KR0 (Nat.cast_nonneg _))
    have htermR1 : ((L0.1 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} +
        ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1} ≤
        (I4 x y (L0, 0) R1 : ℚ) := by
      rw [hL0_R1]; simp only [Nat.cast_zero, zero_mul, zero_add]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left s_YR1 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left s_ZR1 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left s_JR1 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left s_KR1 (Nat.cast_nonneg _))
    have htermK : ((K : ℚ) / 10000) * (beta0 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Y0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Z0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![J0Class4, R0, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![K0Class4, R0, unitClass4, unitClass4] S {0, 1}) +
        beta1 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Y0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - 2 * L0.2.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![Z0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.2.2 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![J0Class4, R1, unitClass4, unitClass4] S {0, 1} +
          ((L0.2.1 + L0.2.2.1 - L0.2.2.2 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg4 ![K0Class4, R1, unitClass4, unitClass4] S {0, 1})) ≤
        ((K : ℚ) / 10000) * (beta0 * (I4 x y (L0, 0) R0 : ℚ) + beta1 * (I4 x y (L0, 0) R1 : ℚ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left htermR0 hbeta0_nn)
        (mul_le_mul_of_nonneg_left htermR1 hbeta1_nn)) (by positivity)
    linarith [s_JA0, s_UA0, htermD, htermN, htermK]
  -- Combine `Γ_vert ∪ Γ_algY ∪ Γ_prod ∪ Γ_res`!
  have hpair_tot : (Γ_pair.card : ℚ) ≤ (Γ_vert.card : ℚ) + (Γ_algY.card : ℚ) + (Γ_prod.card : ℚ) + (Γ_res.card : ℚ) := by
    have hcov : Γ_pair ⊆ Γ_spec ∪ Γ_res := fun γ hγ => by
      by_cases hs : γ ∈ Γ_spec
      · exact Finset.mem_union_left _ hs
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hγ, hs⟩)
    have hc1 := (Finset.card_le_card hcov).trans (Finset.card_union_le Γ_spec Γ_res)
    have hc2 := Finset.card_union_le (Γ_vert ∪ Γ_algY) Γ_prod
    have hc3 := Finset.card_union_le Γ_vert Γ_algY
    dsimp only [Γ_spec] at hc1
    have hN : Γ_pair.card ≤ Γ_vert.card + Γ_algY.card + Γ_prod.card + Γ_res.card := by omega
    exact_mod_cast hN
  have hsym34 : ∀ c3 c4 : Class4, (I4 x y c4 c3 : ℚ) = (I4 x y c3 c4 : ℚ) := fun c3 c4 => by
    exact_mod_cast I4_symm23 x y c4 c3
  refine hpair_tot.trans ((add_le_add (add_le_add (add_le_add hvert_card halgY_card) hprod_card) hres_card).trans_eq ?_)
  unfold pairCostQ
  dsimp only [r0, r1, K, beta0, beta1, L0, A0, R0, R1, Dcl, N, A1hat]
  rw [hsym34 (C0, B0 * (p7000 + 1)) J0Class4, hsym34 (C0, B0 * (p7000 + 1)) UClass4,
    hsym34 (C0, B0 * (p7000 + 1)) (pairDcl C0 B0 g0 C1 B1),
    hsym34 (pairA1hat C1 B1 g1) (pairN k xbar.1 ybar.1 C0 B0 g0 C1 B1, 0),
    hsym34 (C0, B0) (pairL0 xbar.1 ybar.1 C0, 0),
    hsym34 (C1, B1) (pairL0 xbar.1 ybar.1 C0, 0)]
  ring

/-- **Standard Stage-`s` 4-Cap Mode-1 Pair Bound (`cascade_pair_bound`):**
Bounds `(Γ_pair.card : ℚ)` by `∑ i : Fin 5, pairRatesNat k xbar ybar ... i * coord5 x i`. -/
theorem cascade_pair_bound {u del} (M : P1.ModelAt 34765 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 1101 ≤ M.overhead) (hhi : M.overhead ≤ 3578)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    (h22J : IsolatedJet22JSpec7014)
    {k : ℕ} (hk : b7000 + M.overhead.toNat ≤ k)
    {x y xbar ybar : Class4}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hxbar : Chamber4 xbar.1) (hybar : Chamber4 ybar.1)
    (hle_x : leClass4 x xbar) (hle_y : leClass4 y ybar)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 x) (hP2_cap : HasCap4 P2 y)
    {C0 C1 : Cap4} {B0 g0 B1 g1 : ℕ} (hC0 : Chamber4 C0) (hC1 : Chamber4 C1)
    {H0' H1' : Poly5} (hH0'_ne : H0' ≠ 0) (hH1'_ne : H1' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH1'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H1'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ B0) (hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) (C0, B0))
    (hH1'_deg : H1'.natDegree ≤ B1) (hH1'_cap : ∀ j, HasCap4 (H1'.coeff j) (C1, B1))
    (hguards : pairGuardsBool k xbar ybar C0 B0 g0 C1 B1 g1 = true)
    {Γ_pair : Finset K} (hsub : Γ_pair ⊆ Γ)
    (hvan1 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P1 = 0)
    (hvan2 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P2 = 0)
    (hvanH0 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ g0, ∀ r1 ≤ g0,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (hvanH1 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ g1, ∀ r1 ≤ g1,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H1'))) = 0) :
    (Γ_pair.card : ℚ) ≤
      ∑ i : Fin 5, (pairRatesNat k xbar ybar C0 B0 g0 C1 B1 g1 i : ℚ) * (coord5 x i : ℚ) := by
  have hQ := cascade_pair_bound_Q M F hlo hhi Dpole hres h22J hk hx hy hxbar hybar hle_x hle_y
    hP1_irr hndvd hP1_cap hP2_cap hC0 hC1 hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg hH0'_cap
    hH1'_deg hH1'_cap hguards hsub hvan1 hvan2 hvanH0 hvanH1
  unfold pairGuardsBool at hguards
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hguards
  rcases hguards with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg0, hg1⟩, hB0_pos⟩, _⟩, hB1_pos⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact hQ.trans ((pairCostQ_mono_y hx hy hybar hxbar hC0 hC1 hle_y).trans
    (pairCostQ_le_ratesNat hxbar hybar hC0 hC1 hg0 hg1 hB0_pos hB1_pos))

/-- **Stage-1 Bilinear Matrix 4-Cap Mode-1 Pair Bound (`cascade_pair_bound_mat`):**
Bounds `(Γ_pair.card : ℚ)` by `∑ i, (∑ j, pairMatInt k xbar ybar ... i j * coord5 y j) * coord5 x i`
for any actual partner class `y ≤ ybar` (used by Stage-1 reverse cofactor assignment). -/
theorem cascade_pair_bound_mat {u del} (M : P1.ModelAt 34765 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 1101 ≤ M.overhead) (hhi : M.overhead ≤ 3578)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    (h22J : IsolatedJet22JSpec7014)
    {k : ℕ} (hk : b7000 + M.overhead.toNat ≤ k)
    {x y xbar ybar : Class4}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1) (hxbar : Chamber4 xbar.1) (hybar : Chamber4 ybar.1)
    (hle_x : leClass4 x xbar) (hle_y : leClass4 y ybar)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap4 P1 x) (hP2_cap : HasCap4 P2 y)
    {C0 C1 : Cap4} {B0 g0 B1 g1 : ℕ} (hC0 : Chamber4 C0) (hC1 : Chamber4 C1)
    {H0' H1' : Poly5} (hH0'_ne : H0' ≠ 0) (hH1'_ne : H1' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH1'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H1'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ B0) (hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) (C0, B0))
    (hH1'_deg : H1'.natDegree ≤ B1) (hH1'_cap : ∀ j, HasCap4 (H1'.coeff j) (C1, B1))
    (hguards : pairGuardsBool k xbar ybar C0 B0 g0 C1 B1 g1 = true)
    {Γ_pair : Finset K} (hsub : Γ_pair ⊆ Γ)
    (hvan1 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P1 = 0)
    (hvan2 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P2 = 0)
    (hvanH0 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ g0, ∀ r1 ≤ g0,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (hvanH1 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ g1, ∀ r1 ≤ g1,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H1'))) = 0) :
    (Γ_pair.card : ℚ) ≤
      ∑ i : Fin 5, (∑ j : Fin 5, (pairMatInt k xbar ybar C0 B0 g0 C1 B1 g1 i j : ℚ) * (coord5 y j : ℚ)) *
        (coord5 x i : ℚ) := by
  have hQ := cascade_pair_bound_Q M F hlo hhi Dpole hres h22J hk hx hy hxbar hybar hle_x hle_y
    hP1_irr hndvd hP1_cap hP2_cap hC0 hC1 hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg hH0'_cap
    hH1'_deg hH1'_cap hguards hsub hvan1 hvan2 hvanH0 hvanH1
  unfold pairGuardsBool at hguards
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hguards
  rcases hguards with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg0, hg1⟩, hB0_pos⟩, _⟩, hB1_pos⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact hQ.trans (pairCostQ_le_matInt hg0 hg1 hB0_pos hB1_pos)

end

end Koala7014.CascadePair
