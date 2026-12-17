import ProximityPrize.SubmissionLower.FloorBeforeFrob7000
import ProximityPrize.SubmissionLower.Anchor25Q

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Two-Donor Decoupled Cascade (`26.C`) and 10-Stage Abel Ladder (`Cascade26A.lean`)

Formalizes the two-donor decoupled cascade bound `(26.C)` and the 10-stage Abel prefix-max
ladder for KoalaBear 70.12 bits (`T = 179322`, `1609 ≤ M.overhead ≤ 3375`), parameterized by
`Koala7000.IsolatedJet22J.IsolatedJet22JSpec`:

1. Computable pure-`Nat` ceiling-safe ordinary-basis rates (`pairRatesNat`) and 10-stage Abel
   summation (`abel_prefix_sum_le`).
2. 2D unused-slot independence (`mixedDeg3_surf_indep`) via 3-ray Vandermonde evaluation and
   the improved curve envelope (`curveDeg_envelope_26C`).
3. Pair bound theorem (`cascade_pair_bound`, Theorem `(26.C)`): decomposes `V(P1, P2)` into
   special surfaces (`O_0`) and residual surfaces, applies `select_typeI_typeII`,
   `exists_combined_H0_cut`, `exists_four_slice_data`, `IsolatedJet22JSpec`, `curve_nonfull_count`,
   `surface_cycle_mult_gen`, `surface_25V_exc_gen`, and `surface_26F_good_gen`.
4. Full 10-stage ladder (`cascade_ladder_bound`, supporting both distinct `(H0', H1')` and
   self-cascade `(H1', H1')` for the selected static-content boxes): UFD prime factorization
   of `P1 0`, Hasse divisibility transport through `P1 1..8`, and terminal closure at stage 9
   via `D2 θ` (moving slope primes) and `Anchor25Q.anchor_25q_7000` (moving positive-`E` primes).
-/

namespace Koala7000.Cascade26A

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
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2)
open Koala7000.IsolatedJet22J (p7000 Kcost0 BaseField Poly4 Support3Cap jetPoint
  deg3Cap IsolatedCurve22J IsolatedJet22JSpec)
open Koala7000.Bezout3Cap (Cap3 Class3 Chamber3 addCap3 scaleCap3 addClass3 scaleClass3
  zeroCap3 unitCap3 zeroClass3 unitClass3 UClass J0Class Y0Class leCap3 leClass3
  maxCap3 maxClass3 env3 J3 M3 M3Z cap3Z I3 chamber3_zero chamber3_unit chamber3_U
  chamber3_J0 chamber3_Y0 chamber3_add chamber3_scale chamber3_max chamber3_env3 env3_ge
  leClass3_max_left leClass3_max_right M3_diag M3_symm12 M3_symm23 M3_add_left M3_scale_left
  M3Z_axis_nonneg M3_nonneg M3_mono_right J3_mono Support3Cap5 toGeo5 ext5 family3 zero_mem_family3
  CoversCoords coversCoords_of_unit mixedDeg3 HasCap3 sumClass3 chamber3_sumClass3
  mixedDeg3_bot_eq_I3 LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le dimLE4_after_section
  mixedDeg3_nonneg properCut_poly4 one_le_lengthAt4 cycleComparison_poly4 divisorBound_poly4
  pointKer4 pointKer4_injective mixedDeg3_pointKer4 curveDeg mixedDeg3_curve_eq_curveDeg
  curveDeg_add curveDeg_zero curveDeg_scale curveDeg_mono deg3Cap_eq_curveDeg
  sourceToPoly4 sourceToPoly4_hasCap3 aeval_jetPoint_sourceToPoly4)
open Koala7000.StaticDiff (T7000 n7000 b7000 Cstat csConst cpConst Cstat_le_cpConst
  IsZFree isZFree_of_hasCap3 isZFree_C isZFree_add isZFree_mul staticJetPoint
  eval_staticJetPoint_eq_jetPoint jetPoint_injOn dX dX_C dX_eval D2
  hasCap3_C hasCap3_add hasCap3_sub hasCap3_mul hasCap3_C_mul hasCap3_mono
  hasCap3_X_0 hasCap3_X_1 hasCap3_X_2 hasCap3_X_3 hasCap3_pderivX hasCap3_pderiv_0
  hasCap3_pderiv_1 leClass3_mk mixedDeg3_comp_equiv mixedDeg3_curve_eq_curveDeg_at
  static_lower_count moving_value_count vertical_prime_count constY_prime_count
  dimLE4_iff_hilbert_le natDegree_ext5_principalCut one_le_curveDeg_J0_of_vertical
  one_le_curveDeg_U_of_domZ one_le_mixedDeg3_J0J0_of_vertical_surf
  zCoeff isZFree_zCoeff hasCap3_zCoeff IsProductZ product_1D_surface_count algY_surface_count)
open Koala7000.StaticSurface (embedL4 TrueWeightLT exactCap3 chamber3_exactCap3 hasCap3_exactCap3
  leCap3_exactCap3_of_hasCap3 exactCap3_mul zvCoeff4 trueWeightLT_of_dvd_zvCoeff4
  static_surface_irred_count static_surface_product_count)
open Koala7000.FloorBeforeFrob (Poly3 Poly5 Z0Class chamber3_Z0 emb34 hasseZ4 hasseZ4_zero
  hasseZ4_mul hasseZ4_mul_of_isZFree hasseZ5 hasseZ5_C_mul_of_isZFree hasseDeriv_C_mul_poly5
  hasseDeriv_hasseZ5_comm sourceToPoly5 sourceToPoly5_ne_zero sourceToPoly5_caps
  sourceToPoly5_hasseZ sourceToPoly5_hasseV specFrob aeval_jetPoint_specFrob
  swapZVConj hasseDeriv_swapZVConj aeval_jetPoint_specFrob_swapZVConj
  cap3OfPoly5 stripStaticContent5 IsResidualSurf IsTypeI select_typeI_typeII
  not_dimLE4_zero_of_domZ isolatedCurve22J_of_minimalPrime exists_combined_H0_cut
  surface_proper_cut FourSliceData exists_four_slice_data CurveFull CurveGood
  curveFull_iff_forall_hasseDeriv_mem hasCap3_specFrob hasseDeriv_natDegree_and_cap
  surface_cycle_mult_gen surface_25V_exc_gen surface_26F_good_gen curve_nonfull_count
  zCoeff_coeff_sourceToPoly5)
open Koala7000.MiddleBanks (BankRow WindowCert MiddleBanksData win)
open scoped Polynomial BigOperators Pointwise

/-! ### Section 1: Computable `(26.C)` Rates and 10-Stage Abel Summation -/

/-- The four ordinary coordinate-axis classes `e_d, e_t, e_u, e_a`. -/
def eAxis : Fin 4 → Class3 :=
  ![((1, 0, 0), 0), ((0, 1, 0), 0), ((0, 0, 1), 0), ((0, 0, 0), 1)]

/-- Extract the 4 ordinary coordinates `(d, t, u, a)` of a `Class3`. -/
def coord4 (c : Class3) : Fin 4 → ℕ :=
  ![c.1.1, c.1.2.1, c.1.2.2, c.2]

theorem I3_decomp_left (x y c3 c4 : Class3) :
    I3 x y c3 c4 =
      (x.1.1 : ℤ) * I3 (eAxis 0) y c3 c4 +
      (x.1.2.1 : ℤ) * I3 (eAxis 1) y c3 c4 +
      (x.1.2.2 : ℤ) * I3 (eAxis 2) y c3 c4 +
      (x.2 : ℤ) * I3 (eAxis 3) y c3 c4 := by
  unfold I3 M3 M3Z cap3Z eAxis
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem I3_axis_nonneg (i : Fin 4) {y c3 c4 : Class3}
    (hy : Chamber3 y.1) (h3 : Chamber3 c3.1) (h4 : Chamber3 c4.1) :
    0 ≤ I3 (eAxis i) y c3 c4 := by
  have ⟨h01d, h01t, h01u⟩ := M3Z_axis_nonneg hy h3
  have ⟨h02d, h02t, h02u⟩ := M3Z_axis_nonneg hy h4
  have ⟨h12d, h12t, h12u⟩ := M3Z_axis_nonneg h3 h4
  have hm := M3_nonneg hy h3 h4
  have hsym : ∀ a b e : ℤ × ℤ × ℤ, M3Z e a b = M3Z a b e := fun a b e => by unfold M3Z; ring
  fin_cases i
  · change 0 ≤ I3 ((1, 0, 0), 0) y c3 c4
    unfold I3 M3
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hA : M3Z (cap3Z (1, 0, 0)) (cap3Z c3.1) (cap3Z c4.1) = M3Z (cap3Z c3.1) (cap3Z c4.1) (1, 0, 0) :=
      hsym _ _ _
    have hB : M3Z (cap3Z (1, 0, 0)) (cap3Z y.1) (cap3Z c4.1) = M3Z (cap3Z y.1) (cap3Z c4.1) (1, 0, 0) :=
      hsym _ _ _
    have hC : M3Z (cap3Z (1, 0, 0)) (cap3Z y.1) (cap3Z c3.1) = M3Z (cap3Z y.1) (cap3Z c3.1) (1, 0, 0) :=
      hsym _ _ _
    rw [hA, hB, hC]; positivity
  · change 0 ≤ I3 ((0, 1, 0), 0) y c3 c4
    unfold I3 M3
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hA : M3Z (cap3Z (0, 1, 0)) (cap3Z c3.1) (cap3Z c4.1) = M3Z (cap3Z c3.1) (cap3Z c4.1) (0, 1, 0) :=
      hsym _ _ _
    have hB : M3Z (cap3Z (0, 1, 0)) (cap3Z y.1) (cap3Z c4.1) = M3Z (cap3Z y.1) (cap3Z c4.1) (0, 1, 0) :=
      hsym _ _ _
    have hC : M3Z (cap3Z (0, 1, 0)) (cap3Z y.1) (cap3Z c3.1) = M3Z (cap3Z y.1) (cap3Z c3.1) (0, 1, 0) :=
      hsym _ _ _
    rw [hA, hB, hC]; positivity
  · change 0 ≤ I3 ((0, 0, 1), 0) y c3 c4
    unfold I3 M3
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hA : M3Z (cap3Z (0, 0, 1)) (cap3Z c3.1) (cap3Z c4.1) = M3Z (cap3Z c3.1) (cap3Z c4.1) (0, 0, 1) :=
      hsym _ _ _
    have hB : M3Z (cap3Z (0, 0, 1)) (cap3Z y.1) (cap3Z c4.1) = M3Z (cap3Z y.1) (cap3Z c4.1) (0, 0, 1) :=
      hsym _ _ _
    have hC : M3Z (cap3Z (0, 0, 1)) (cap3Z y.1) (cap3Z c3.1) = M3Z (cap3Z y.1) (cap3Z c3.1) (0, 0, 1) :=
      hsym _ _ _
    rw [hA, hB, hC]; positivity
  · change 0 ≤ I3 ((0, 0, 0), 1) y c3 c4
    unfold I3 M3
    simp only [Nat.cast_one, one_mul]
    have h0a : M3Z (cap3Z (0, 0, 0)) (cap3Z c3.1) (cap3Z c4.1) = 0 := by unfold M3Z cap3Z; ring
    have h0b : M3Z (cap3Z (0, 0, 0)) (cap3Z y.1) (cap3Z c4.1) = 0 := by unfold M3Z cap3Z; ring
    have h0c : M3Z (cap3Z (0, 0, 0)) (cap3Z y.1) (cap3Z c3.1) = 0 := by unfold M3Z cap3Z; ring
    rw [h0a, h0b, h0c]; simp [M3] at hm ⊢; exact hm

/-- Isolated-jet degree cap `L_0 = p + q + C_0 - (3, 2, 1)`. -/
def pairL0 (p q C0 : Cap3) : Cap3 :=
  (p.1 + q.1 + C0.1 - 3, p.2.1 + q.2.1 + C0.2.1 - 2, p.2.2 + q.2.2 + C0.2.2 - 1)

/-- Envelope class `D = max(r_0 * a_1, A_1)` in ordinary coordinates. -/
def pairDcl (C0 : Cap3) (B0 g0 : ℕ) (C1 : Cap3) (B1 : ℕ) : Class3 :=
  let r0 := g0 + 1
  (maxCap3 (scaleCap3 r0 C0) C1, max (r0 * (B0 + (B0 - 1) * p7000)) (B1 * (p7000 + 1)))

/-- Clipped residual envelope `N = env3(K * L_0 - 10000 * D_jet)`. -/
def pairN (k : ℕ) (p q C0 : Cap3) (B0 g0 : ℕ) (C1 : Cap3) (B1 : ℕ) : Cap3 :=
  let L0 := pairL0 p q C0
  let K := Kcost0 k L0.1
  let Djet := (pairDcl C0 B0 g0 C1 B1).1
  env3 ((K : ℤ) * L0.1 - 10000 * Djet.1)
    ((K : ℤ) * L0.2.1 - 10000 * Djet.2.1)
    ((K : ℤ) * L0.2.2 - 10000 * Djet.2.2)

/-- Numerator of `r_1 * A_1^hat`: `(C_1, B_1 + floor(B_1 / r_1) * r_1 * p7000)`. -/
def pairA1hat (C1 : Cap3) (B1 g1 : ℕ) : Class3 :=
  let r1 := g1 + 1
  (C1, B1 + (B1 / r1) * r1 * p7000)

def naturalVolume (x y z : Cap3) : ℕ :=
  x.1 * ((y.2.1 - y.2.2) * z.2.2 + z.2.1 * y.2.2) +
  x.2.1 * ((y.1 - y.2.1) * z.2.2 + (z.1 - z.2.1) * y.2.2) +
  x.2.2 * ((y.1 - y.2.1) * (z.2.1 - z.2.2) + (z.1 - z.2.1) * (y.2.1 - y.2.2) +
    (y.2.1 - y.2.2) * (z.2.1 - z.2.2))

def rateM3 (x y z : Cap3) : ℤ :=
  if y.2.2 ≤ y.2.1 ∧ y.2.1 ≤ y.1 ∧ z.2.2 ≤ z.2.1 ∧ z.2.1 ≤ z.1
    then (naturalVolume x y z : ℤ) else M3 x y z

def rateI3 (w x y z : Class3) : ℤ :=
  if x.1.2.2 ≤ x.1.2.1 ∧ x.1.2.1 ≤ x.1.1 ∧
     y.1.2.2 ≤ y.1.2.1 ∧ y.1.2.1 ≤ y.1.1 ∧ z.1.2.2 ≤ z.1.2.1 ∧ z.1.2.1 ≤ z.1.1
    then ((w.2 * naturalVolume x.1 y.1 z.1 +
      x.2 * naturalVolume w.1 y.1 z.1 +
      y.2 * naturalVolume w.1 x.1 z.1 +
      z.2 * naturalVolume w.1 x.1 y.1 : ℕ) : ℤ)
    else I3 w x y z

private theorem naturalVolume_cast (x y z : Cap3) (hy : y.2.2 ≤ y.2.1) (hY : y.2.1 ≤ y.1)
    (hz : z.2.2 ≤ z.2.1) (hZ : z.2.1 ≤ z.1) :
    (naturalVolume x y z : ℤ) = M3 x y z := by
  unfold naturalVolume M3 M3Z cap3Z
  dsimp only
  push_cast [Nat.cast_sub hy, Nat.cast_sub hY, Nat.cast_sub hz, Nat.cast_sub hZ]
  ring

private theorem rateM3_eq (x y z : Cap3) : rateM3 x y z = M3 x y z := by
  unfold rateM3
  split
  · rename_i h
    exact naturalVolume_cast _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2
  · rfl

private theorem rateI3_eq (w x y z : Class3) : rateI3 w x y z = I3 w x y z := by
  unfold rateI3
  split
  · rename_i h
    obtain ⟨hx,hX,hy,hY,hz,hZ⟩ := h
    simp only [Nat.cast_add, Nat.cast_mul, naturalVolume_cast _ y.1 z.1 hy hY hz hZ,
      naturalVolume_cast _ x.1 z.1 hx hX hz hZ, naturalVolume_cast _ x.1 y.1 hx hX hy hY,
      I3]
  · rfl

/-- Exact computable guard predicate for a `(26.C)` pair step. -/
def pairGuardsBool (k : ℕ) (xbar y : Class3) (C0 : Cap3) (B0 g0 : ℕ) (C1 : Cap3) (B1 g1 : ℕ) : Bool :=
  let L0 := pairL0 xbar.1 y.1 C0
  let R0 : Class3 := (C0, B0)
  let R1 : Class3 := (C1, B1)
  decide (1 ≤ g0) &&
  decide (1 ≤ g1) &&
  decide (1 ≤ B0) &&
  decide (B0 < p7000) &&
  decide (1 ≤ B1) &&
  decide (B1 < p7000) &&
  decide (1 ≤ xbar.1.2.2) &&
  decide (xbar.1.1 < p7000) &&
  decide (1 ≤ y.1.2.2) &&
  decide (1 ≤ y.2) &&
  decide (1 ≤ L0.2.2) &&
  decide (L0.2.2 ≤ L0.2.1) &&
  decide (L0.2.1 ≤ L0.1) &&
  decide (xbar.1.1 + y.1.1 + C0.1 ≤ L0.1 + 3) &&
  decide (xbar.1.2.1 + y.1.2.1 + C0.2.1 ≤ L0.2.1 + 2) &&
  decide (xbar.1.2.2 + y.1.2.2 + C0.2.2 ≤ L0.2.2 + 1) &&
  decide (8 * k * L0.1 < p7000) &&
  decide (rateM3 xbar.1 y.1 J0Class.1 < (p7000 : ℤ)) &&
  decide (rateI3 xbar y Y0Class J0Class < (p7000 : ℤ)) &&
  decide (rateM3 xbar.1 y.1 C0 < (p7000 : ℤ)) &&
  decide (rateI3 xbar y R0 Y0Class < (p7000 : ℤ)) &&
  decide (rateI3 xbar y R1 Y0Class < (p7000 : ℤ))

/-- Pure-`Nat` ceiling-safe ordinary-basis rates `(r_d, r_t, r_u, r_a)` for `(26.C)`. -/
def pairRatesNat (k : ℕ) (xbar y : Class3) (C0 : Cap3) (B0 g0 : ℕ) (C1 : Cap3) (B1 g1 : ℕ) : Fin 4 → ℕ :=
  let r0 := g0 + 1
  let r1 := g1 + 1
  let L0 := pairL0 xbar.1 y.1 C0
  let K := Kcost0 k L0.1
  let A0 : Class3 := (C0, B0 * (p7000 + 1))
  let R0 : Class3 := (C0, B0)
  let R1 : Class3 := (C1, B1)
  let Dcl := pairDcl C0 B0 g0 C1 B1
  let N := pairN k xbar.1 y.1 C0 B0 g0 C1 B1
  let A1hat := pairA1hat C1 B1 g1
  let b0n := max g0 (2 * B0 - 2)
  let b1n := max g1 (2 * B1 - 2)
  let den := r0 * r1 * g0 * g1 * 10000
  fun i =>
    let z := eAxis i
    let off := (rateI3 z y J0Class J0Class + rateI3 z y J0Class Y0Class +
      (p7000 : ℤ) * rateI3 z y J0Class UClass + (Cstat k : ℤ) * rateI3 z y UClass (xbar.1, 0) +
      rateI3 z y A0 J0Class + rateI3 z y A0 UClass).toNat
    let num := (rateI3 z y A0 Dcl).toNat * (r1 * g0 * g1 * 10000) +
      (rateI3 z y A1hat (N, 0)).toNat * (r0 * g0 * g1) +
      ((b0n * g1 * (rateI3 z y R0 (L0, 0)).toNat + b1n * g0 * (rateI3 z y R1 (L0, 0)).toNat) * K) * (r0 * r1)
    off + (num + den - 1) / den

/-- Exact rational `(26.C)` pair cost expression on class `x`. -/
noncomputable def pairCostQ (k : ℕ) (x xbar y : Class3) (C0 : Cap3) (B0 g0 : ℕ)
    (C1 : Cap3) (B1 g1 : ℕ) : ℚ :=
  let r0 := g0 + 1
  let r1 := g1 + 1
  let L0 := pairL0 xbar.1 y.1 C0
  let K := Kcost0 k L0.1
  let A0 : Class3 := (C0, B0 * (p7000 + 1))
  let R0 : Class3 := (C0, B0)
  let R1 : Class3 := (C1, B1)
  let Dcl := pairDcl C0 B0 g0 C1 B1
  let N := pairN k xbar.1 y.1 C0 B0 g0 C1 B1
  let A1hat := pairA1hat C1 B1 g1
  let beta0 : ℚ := max (1 : ℚ) (((2 * B0 : ℚ) - 2) / (g0 : ℚ))
  let beta1 : ℚ := max (1 : ℚ) (((2 * B1 : ℚ) - 2) / (g1 : ℚ))
  (I3 x y J0Class J0Class : ℚ) + (I3 x y J0Class Y0Class : ℚ) +
    (p7000 : ℚ) * (I3 x y J0Class UClass : ℚ) +
    (Cstat k : ℚ) * (I3 x y UClass (xbar.1, 0) : ℚ) +
    (I3 x y A0 J0Class : ℚ) + (I3 x y A0 UClass : ℚ) +
    (I3 x y A0 Dcl : ℚ) / (r0 : ℚ) +
    (I3 x y A1hat (N, 0) : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
    (K : ℚ) / 10000 * (beta0 * (I3 x y R0 (L0, 0) : ℚ) + beta1 * (I3 x y R1 (L0, 0) : ℚ))

theorem pairCostQ_le_ratesNat {k : ℕ} {x xbar y : Class3} {C0 C1 : Cap3} {B0 g0 B1 g1 : ℕ}
    (hxbar : Chamber3 xbar.1) (hy : Chamber3 y.1) (hC0 : Chamber3 C0) (hC1 : Chamber3 C1)
    (hg0 : 1 ≤ g0) (hg1 : 1 ≤ g1) (hB0 : 1 ≤ B0) (hB1 : 1 ≤ B1)
    (hL0 : Chamber3 (pairL0 xbar.1 y.1 C0)) :
    pairCostQ k x xbar y C0 B0 g0 C1 B1 g1 ≤
      ∑ i : Fin 4, (pairRatesNat k xbar y C0 B0 g0 C1 B1 g1 i : ℚ) * (coord4 x i : ℚ) := by
  let r0 := g0 + 1
  let r1 := g1 + 1
  let L0 := pairL0 xbar.1 y.1 C0
  let K := Kcost0 k L0.1
  let A0 : Class3 := (C0, B0 * (p7000 + 1))
  let R0 : Class3 := (C0, B0)
  let R1 : Class3 := (C1, B1)
  let Dcl := pairDcl C0 B0 g0 C1 B1
  let N := pairN k xbar.1 y.1 C0 B0 g0 C1 B1
  let A1hat := pairA1hat C1 B1 g1
  let b0n := max g0 (2 * B0 - 2)
  let b1n := max g1 (2 * B1 - 2)
  let den := r0 * r1 * g0 * g1 * 10000
  have hden_pos : 0 < den := by dsimp only [den, r0, r1]; positivity
  have hDcl_ch : Chamber3 Dcl.1 := chamber3_max (chamber3_scale hC0 r0) hC1
  have hN_ch : Chamber3 N := chamber3_env3 _ _ _
  have hb0 : max (1 : ℚ) (((2 * B0 : ℚ) - 2) / (g0 : ℚ)) = (b0n : ℚ) / (g0 : ℚ) := by
    have hg0Q : (0 : ℚ) < (g0 : ℚ) := by exact_mod_cast hg0
    dsimp only [b0n]
    rcases le_total g0 (2 * B0 - 2) with hle | hle
    · rw [max_eq_right hle, max_eq_right]
      · push_cast [show 2 ≤ 2 * B0 by omega]; ring
      · rw [le_div_iff₀ hg0Q, one_mul]
        have : (g0 : ℚ) ≤ ((2 * B0 - 2 : ℕ) : ℚ) := by exact_mod_cast hle
        rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
    · rw [max_eq_left hle, div_self hg0Q.ne', max_eq_left]
      rw [div_le_iff₀ hg0Q, one_mul]
      have : ((2 * B0 - 2 : ℕ) : ℚ) ≤ (g0 : ℚ) := by exact_mod_cast hle
      rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
  have hb1 : max (1 : ℚ) (((2 * B1 : ℚ) - 2) / (g1 : ℚ)) = (b1n : ℚ) / (g1 : ℚ) := by
    have hg1Q : (0 : ℚ) < (g1 : ℚ) := by exact_mod_cast hg1
    dsimp only [b1n]
    rcases le_total g1 (2 * B1 - 2) with hle | hle
    · rw [max_eq_right hle, max_eq_right]
      · push_cast [show 2 ≤ 2 * B1 by omega]; ring
      · rw [le_div_iff₀ hg1Q, one_mul]
        have : (g1 : ℚ) ≤ ((2 * B1 - 2 : ℕ) : ℚ) := by exact_mod_cast hle
        rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
    · rw [max_eq_left hle, div_self hg1Q.ne', max_eq_left]
      rw [div_le_iff₀ hg1Q, one_mul]
      have : ((2 * B1 - 2 : ℕ) : ℚ) ≤ (g1 : ℚ) := by exact_mod_cast hle
      rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
  have hterm : ∀ i : Fin 4,
      let z := eAxis i
      (I3 z y J0Class J0Class : ℚ) + (I3 z y J0Class Y0Class : ℚ) +
        (p7000 : ℚ) * (I3 z y J0Class UClass : ℚ) +
        (Cstat k : ℚ) * (I3 z y UClass (xbar.1, 0) : ℚ) +
        (I3 z y A0 J0Class : ℚ) + (I3 z y A0 UClass : ℚ) +
        (I3 z y A0 Dcl : ℚ) / (r0 : ℚ) +
        (I3 z y A1hat (N, 0) : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
        (K : ℚ) / 10000 * ((b0n : ℚ) / (g0 : ℚ) * (I3 z y R0 (L0, 0) : ℚ) +
          (b1n : ℚ) / (g1 : ℚ) * (I3 z y R1 (L0, 0) : ℚ)) ≤
      (pairRatesNat k xbar y C0 B0 g0 C1 B1 g1 i : ℚ) := fun i => by
    let z := eAxis i
    have hnn1 : 0 ≤ I3 z y J0Class J0Class := I3_axis_nonneg i hy chamber3_J0 chamber3_J0
    have hnn2 : 0 ≤ I3 z y J0Class Y0Class := I3_axis_nonneg i hy chamber3_J0 chamber3_Y0
    have hnn3 : 0 ≤ I3 z y J0Class UClass := I3_axis_nonneg i hy chamber3_J0 chamber3_U
    have hnn4 : 0 ≤ I3 z y UClass (xbar.1, 0) := I3_axis_nonneg i hy chamber3_U hxbar
    have hnn5 : 0 ≤ I3 z y A0 J0Class := I3_axis_nonneg i hy hC0 chamber3_J0
    have hnn6 : 0 ≤ I3 z y A0 UClass := I3_axis_nonneg i hy hC0 chamber3_U
    have hnn7 : 0 ≤ I3 z y A0 Dcl := I3_axis_nonneg i hy hC0 hDcl_ch
    have hnn8 : 0 ≤ I3 z y A1hat (N, 0) := I3_axis_nonneg i hy hC1 hN_ch
    have hnn9 : 0 ≤ I3 z y R0 (L0, 0) := I3_axis_nonneg i hy hC0 hL0
    have hnn10 : 0 ≤ I3 z y R1 (L0, 0) := I3_axis_nonneg i hy hC1 hL0
    have hcastZ : ∀ t : ℤ, 0 ≤ t → ((t.toNat : ℕ) : ℚ) = (t : ℚ) := fun t ht => by
      have : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht
      exact_mod_cast this
    have hoff_nn : 0 ≤ I3 z y J0Class J0Class + I3 z y J0Class Y0Class +
        (p7000 : ℤ) * I3 z y J0Class UClass + (Cstat k : ℤ) * I3 z y UClass (xbar.1, 0) +
        I3 z y A0 J0Class + I3 z y A0 UClass := by positivity
    let off := (I3 z y J0Class J0Class + I3 z y J0Class Y0Class +
      (p7000 : ℤ) * I3 z y J0Class UClass + (Cstat k : ℤ) * I3 z y UClass (xbar.1, 0) +
      I3 z y A0 J0Class + I3 z y A0 UClass).toNat
    let num := (I3 z y A0 Dcl).toNat * (r1 * g0 * g1 * 10000) +
      (I3 z y A1hat (N, 0)).toNat * (r0 * g0 * g1) +
      ((b0n * g1 * (I3 z y R0 (L0, 0)).toNat + b1n * g0 * (I3 z y R1 (L0, 0)).toNat) * K) * (r0 * r1)
    have hoff_eq : (off : ℚ) = (I3 z y J0Class J0Class : ℚ) + (I3 z y J0Class Y0Class : ℚ) +
        (p7000 : ℚ) * (I3 z y J0Class UClass : ℚ) +
        (Cstat k : ℚ) * (I3 z y UClass (xbar.1, 0) : ℚ) +
        (I3 z y A0 J0Class : ℚ) + (I3 z y A0 UClass : ℚ) := by
      dsimp only [off]; rw [hcastZ _ hoff_nn]; push_cast; ring
    have hfrac_eq : (I3 z y A0 Dcl : ℚ) / (r0 : ℚ) +
        (I3 z y A1hat (N, 0) : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
        (K : ℚ) / 10000 * ((b0n : ℚ) / (g0 : ℚ) * (I3 z y R0 (L0, 0) : ℚ) +
          (b1n : ℚ) / (g1 : ℚ) * (I3 z y R1 (L0, 0) : ℚ)) = (num : ℚ) / (den : ℚ) := by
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
        rw [mul_comm] at h1
        omega
      exact_mod_cast hnat
    have hr_eq : (pairRatesNat k xbar y C0 B0 g0 C1 B1 g1 i : ℚ) =
        (off : ℚ) + (((num + den - 1) / den : ℕ) : ℚ) := by
      simp only [pairRatesNat, rateI3_eq]
      change ((off + (num + den - 1) / den : ℕ) : ℚ) = _
      push_cast; rfl
    rw [hr_eq, hoff_eq]
    linarith [hfrac_eq, hceil]
  have hdecomp : pairCostQ k x xbar y C0 B0 g0 C1 B1 g1 =
      ∑ i : Fin 4,
        (let z := eAxis i
         (I3 z y J0Class J0Class : ℚ) + (I3 z y J0Class Y0Class : ℚ) +
           (p7000 : ℚ) * (I3 z y J0Class UClass : ℚ) +
           (Cstat k : ℚ) * (I3 z y UClass (xbar.1, 0) : ℚ) +
           (I3 z y A0 J0Class : ℚ) + (I3 z y A0 UClass : ℚ) +
           (I3 z y A0 Dcl : ℚ) / (r0 : ℚ) +
           (I3 z y A1hat (N, 0) : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
           (K : ℚ) / 10000 * ((b0n : ℚ) / (g0 : ℚ) * (I3 z y R0 (L0, 0) : ℚ) +
             (b1n : ℚ) / (g1 : ℚ) * (I3 z y R1 (L0, 0) : ℚ))) * (coord4 x i : ℚ) := by
    unfold pairCostQ
    dsimp only
    rw [hb0, hb1, Fin.sum_univ_four]
    simp only [coord4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hI : ∀ c3 c4 : Class3, (I3 x y c3 c4 : ℚ) =
        (x.1.1 : ℚ) * (I3 (eAxis 0) y c3 c4 : ℚ) +
        (x.1.2.1 : ℚ) * (I3 (eAxis 1) y c3 c4 : ℚ) +
        (x.1.2.2 : ℚ) * (I3 (eAxis 2) y c3 c4 : ℚ) +
        (x.2 : ℚ) * (I3 (eAxis 3) y c3 c4 : ℚ) := fun c3 c4 => by
      rw [I3_decomp_left]; push_cast; ring
    rw [hI J0Class J0Class, hI J0Class Y0Class, hI J0Class UClass, hI UClass (xbar.1, 0),
      hI A0 J0Class, hI A0 UClass, hI A0 Dcl, hI A1hat (N, 0), hI R0 (L0, 0), hI R1 (L0, 0)]
    ring
  rw [hdecomp]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hterm i) (Nat.cast_nonneg _)

/-- General Abel prefix-max summation bound for `n + 1` tail-bounded stages (on a single coordinate). -/
theorem abel_tail_sum_le : ∀ (n : ℕ) (r x M cur : ℕ → ℕ),
    (∀ k ≤ n, M k ≤ M (k + 1)) →
    (∀ k ≤ n + 1, r k ≤ M k) →
    (∀ k ≤ n, cur (k + 1) ≤ cur k) →
    (∀ k ≤ n + 1, ∑ j ∈ Finset.Icc k (n + 1), x j ≤ cur k) →
    ∑ k ∈ Finset.range (n + 2), r k * x k ≤
      (∑ k ∈ Finset.range (n + 1), M k * (cur k - cur (k + 1))) + M (n + 1) * cur (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro r x M cur hM_mono hr hcur_mono htail
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 := htail 0 (by omega)
    have h1 := htail 1 (by omega)
    have hI0 : Finset.Icc 0 1 = {0, 1} := by decide
    have hI1 : Finset.Icc 1 1 = {1} := by decide
    rw [hI0, Finset.sum_pair (by decide)] at h0
    rw [hI1, Finset.sum_singleton] at h1
    have hM01 := hM_mono 0 (by omega)
    have hr0 := hr 0 (by omega)
    have hr1 := hr 1 (by omega)
    have hc01 := hcur_mono 0 (by omega)
    have hZ : (r 0 : ℤ) * x 0 + r 1 * x 1 ≤
        (M 0 : ℤ) * ((cur 0 : ℤ) - cur 1) + M 1 * cur 1 := by nlinarith
    have hcast : ((M 0 * (cur 0 - cur 1) + M 1 * cur 1 : ℕ) : ℤ) =
        (M 0 : ℤ) * ((cur 0 : ℤ) - cur 1) + M 1 * cur 1 := by
      push_cast [hc01]; ring
    exact_mod_cast hZ.trans_eq hcast.symm
  | succ n ih =>
    intro r x M cur hM_mono hr hcur_mono htail
    -- Shift indices by 1: apply IH to `(r', x', M', cur') = (r ∘ succ, x ∘ succ, M ∘ succ, cur ∘ succ)`?
    -- Better: peel off `k = 0` directly via `M 0 * (cur 0 - cur 1) + (tail from 1..n+2)`!
    -- Rewrite in `ℤ` directly by induction on `n`:
    have hIH := ih (fun k => r (k + 1)) (fun k => x (k + 1)) (fun k => M (k + 1)) (fun k => cur (k + 1))
      (fun k hk => hM_mono (k + 1) (by omega))
      (fun k hk => hr (k + 1) (by omega))
      (fun k hk => hcur_mono (k + 1) (by omega))
      (fun k hk => by
        have hsub := htail (k + 1) (by omega)
        have hbij : ∑ j ∈ Finset.Icc k (n + 1), x (j + 1) = ∑ j ∈ Finset.Icc (k + 1) (n + 2), x j := by
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro a _ b _ h; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj
            exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        rw [hbij]; exact hsub)
    -- Wait: peeling `k = 0` gives `r 0 * x 0 ≤ M 0 * x 0` and `x 0 + S1 ≤ cur 0`, where `S1 = ∑_{j≥1} x j ≤ cur 1`!
    -- Check: `M 0 * x 0 + (∑_{k=1}^{n+1} M k * (cur k - cur (k+1)) + M (n+2) * cur (n+2))`
    -- needs `x 0 ≤ cur 0 - cur 1`? NO! `x 0` can exceed `cur 0 - cur 1` when `S1 < cur 1`!
    -- Instead prove the EXACT stronger telescoping identity in `ℤ` directly!
    -- Let `T_k = ∑_{j=k}^{n+2} x j ≤ cur k`. Then:
    -- `∑_{k=0}^{n+2} M k * x k = M 0 * T 0 + ∑_{k=0}^{n+1} (M (k+1) - M k) * T (k+1)`
    -- `≤ M 0 * cur 0 + ∑_{k=0}^{n+1} (M (k+1) - M k) * cur (k+1)`
    -- `= ∑_{k=0}^{n+1} M k * (cur k - cur (k+1)) + M (n+2) * cur (n+2)`!
    clear hIH
    have htele : ∀ (m : ℕ) (a b : ℕ → ℤ),
        (∑ k ∈ Finset.range (m + 1), a k * (b k - b (k + 1))) + a (m + 1) * b (m + 1) =
        a 0 * b 0 + ∑ k ∈ Finset.range (m + 1), (a (k + 1) - a k) * b (k + 1) := by
      intro m a b
      induction m with
      | zero => simp; ring
      | succ m ihm =>
        conv_lhs => rw [Finset.sum_range_succ]
        conv_rhs => rw [Finset.sum_range_succ]
        linear_combination ihm
    let Tsum : ℕ → ℕ := fun k => ∑ j ∈ Finset.Icc k (n + 2), x j
    have hx_diff : ∀ k ≤ n + 1, (x k : ℤ) = (Tsum k : ℤ) - (Tsum (k + 1) : ℤ) := fun k hk => by
      dsimp only [Tsum]
      have hsplit : Finset.Icc k (n + 2) = insert k (Finset.Icc (k + 1) (n + 2)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k ∉ Finset.Icc (k + 1) (n + 2) := by simp
      rw [hsplit, Finset.sum_insert hnot]; push_cast; ring
    have hx_last : Tsum (n + 2) = x (n + 2) := by
      dsimp only [Tsum]; simp
    have hstep1 : (∑ k ∈ Finset.range (n + 3), (r k : ℤ) * x k) ≤
        ∑ k ∈ Finset.range (n + 3), (M k : ℤ) * x k :=
      Finset.sum_le_sum fun k hk => by
        have hk' : k ≤ n + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr k hk') (Nat.cast_nonneg _)
    have hstep2 : (∑ k ∈ Finset.range (n + 3), (M k : ℤ) * x k) =
        (M 0 : ℤ) * Tsum 0 + ∑ k ∈ Finset.range (n + 2), ((M (k + 1) : ℤ) - M k) * Tsum (k + 1) := by
      rw [Finset.sum_range_succ, ← hx_last]
      rw [Finset.sum_congr rfl (fun k hk => by rw [hx_diff k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))])]
      exact htele (n + 1) (fun k => (M k : ℤ)) (fun k => (Tsum k : ℤ))
    have hstep3 : (M 0 : ℤ) * Tsum 0 + ∑ k ∈ Finset.range (n + 2), ((M (k + 1) : ℤ) - M k) * Tsum (k + 1) ≤
        (M 0 : ℤ) * cur 0 + ∑ k ∈ Finset.range (n + 2), ((M (k + 1) : ℤ) - M k) * cur (k + 1) := by
      refine add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast htail 0 (by omega)) (Nat.cast_nonneg _)) ?_
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hdiff_nn : (0 : ℤ) ≤ (M (k + 1) : ℤ) - M k := by have := hM_mono k hk'; omega
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast htail (k + 1) (by omega)) hdiff_nn
    have hstep4 : (M 0 : ℤ) * cur 0 + ∑ k ∈ Finset.range (n + 2), ((M (k + 1) : ℤ) - M k) * cur (k + 1) =
        ((∑ k ∈ Finset.range (n + 2), M k * (cur k - cur (k + 1))) + M (n + 2) * cur (n + 2) : ℕ) := by
      rw [← htele (n + 1) (fun k => (M k : ℤ)) (fun k => (cur k : ℤ))]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.cast_sub (hcur_mono k hk')]
    have hZ : ((∑ k ∈ Finset.range (n + 3), r k * x k : ℕ) : ℤ) ≤
        ((∑ k ∈ Finset.range (n + 2), M k * (cur k - cur (k + 1))) + M (n + 2) * cur (n + 2) : ℕ) := by
      have hlhs : ((∑ k ∈ Finset.range (n + 3), r k * x k : ℕ) : ℤ) =
          ∑ k ∈ Finset.range (n + 3), (r k : ℤ) * x k := by push_cast; rfl
      rw [hlhs, ← hstep4]; exact hstep1.trans (hstep2.le.trans hstep3)
    exact_mod_cast hZ

/-! ### Section 2: 2D Unused-Slot Independence and Curve Envelope `(26.C)` -/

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

private lemma m4_zero_of_mem_support3Cap5_add_last' {c : Class3} {k : ℕ} {m : Exponent}
    (hm : m ∈ Support3Cap5 c + k • Koala7000.Bezout3Cap.lastSlotSet) (hm4 : m 4 = 0) :
    m ∈ Support3Cap5 c := by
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
  have hb4 : b 4 = 0 := by rw [Finsupp.add_apply, ha.2.2.2.2, zero_add] at hm4; exact hm4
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

private lemma diagonalExponents_family3' (cs : Fin 4 → Class3) (hc : ∀ i, Chamber3 (cs i).1)
    (t : Grade) :
    diagonalExponents (family3 cs) t =
      Support3Cap5 (scaleClass3 2 (sumClass3 cs (fun i => t i.castSucc))) +
        (t (Fin.last 4)) • Koala7000.Bezout3Cap.lastSlotSet := by
  classical
  have hsum4 : ∀ (s : Finset (Fin 4)),
      (∑ i ∈ s, (t i.castSucc) • Support3Cap5 (scaleClass3 2 (cs i))) =
        Support3Cap5 (scaleClass3 2
          ((∑ i ∈ s, t i.castSucc * (cs i).1.1,
            ∑ i ∈ s, t i.castSucc * (cs i).1.2.1,
            ∑ i ∈ s, t i.castSucc * (cs i).1.2.2),
           ∑ i ∈ s, t i.castSucc * (cs i).2)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      simpa [scaleClass3, scaleCap3, zeroClass3, zeroCap3] using Koala7000.Bezout3Cap.support3Cap5_zero.symm
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, ih, Koala7000.Bezout3Cap.support3Cap5_nsmul (chamber3_scale (hc i) 2)]
      have hch1 : Chamber3 (scaleClass3 (t i.castSucc) (scaleClass3 2 (cs i))).1 :=
        chamber3_scale (chamber3_scale (hc i) 2) _
      have hch2 : Chamber3 (scaleClass3 2
          ((∑ j ∈ s, t j.castSucc * (cs j).1.1,
            ∑ j ∈ s, t j.castSucc * (cs j).1.2.1,
            ∑ j ∈ s, t j.castSucc * (cs j).1.2.2),
           ∑ j ∈ s, t j.castSucc * (cs j).2)).1 :=
        chamber3_scale ⟨Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hc j).1,
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hc j).2⟩ 2
      rw [Koala7000.Bezout3Cap.support3Cap5_add hch1 hch2]
      congr 1
      simp only [addClass3, addCap3, scaleClass3, scaleCap3, Finset.sum_insert hi]
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> ring
  have hdiag : diagonalExponents (family3 cs) t =
      ∑ i : Fin 5, (t i) • family3 cs i := by
    ext m
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hmem : ∀ i : Fin 5, (∑ j : Fin (t i), u i j) ∈ (t i) • family3 cs i := by
        intro i
        have hstep : ∀ (k : ℕ) (f : Fin k → Exponent), (∀ j, f j ∈ family3 cs i) →
            (∑ j : Fin k, f j) ∈ k • family3 cs i := by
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
      have hex : ∀ (s : Finset (Fin 5)) {m : Exponent}, m ∈ ∑ i ∈ s, (t i) • family3 cs i →
          ∃ u : (i : Fin 5) → Fin (t i) → Exponent,
            (∀ i ∈ s, ∀ j, u i j ∈ family3 cs i) ∧ m = ∑ i ∈ s, ∑ j, u i j := by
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
          have h1 : ∀ (k : ℕ) {a : Exponent}, a ∈ k • family3 cs i →
              ∃ v : Fin k → Exponent, (∀ j, v j ∈ family3 cs i) ∧ a = ∑ j, v j := by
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
  have hcast : (∑ i : Fin 4, (t i.castSucc) • family3 cs i.castSucc) =
      ∑ i : Fin 4, (t i.castSucc) • Support3Cap5 (scaleClass3 2 (cs i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Koala7000.Bezout3Cap.family3_castSucc]
  rw [hcast, hsum4 Finset.univ, Koala7000.Bezout3Cap.family3_last]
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

/-- **2D Unused-Slot Independence (`mixedDeg3_surf_indep`):**
For any 2-dimensional ideal `S` (`DimLE4 S 2`), `mixedDeg3 ![c0, c1, unitClass3, unitClass3] S {0, 1}`
equals `mixedDeg3 ![p1, p2, c0, c1] S {2, 3}` whenever `c0, c1, p1, p2` are chamber classes and
`p1 + p2` covers `unitClass3`. -/
theorem mixedDeg3_surf_indep {S : Ideal Poly4} (hdim : DimLE4 S 2)
    {c0 c1 p1 p2 : Class3} (hc0 : Chamber3 c0.1) (hc1 : Chamber3 c1.1)
    (hp1 : Chamber3 p1.1) (hp2 : Chamber3 p2.1)
    (hcov : leClass3 unitClass3 (addClass3 p1 p2)) :
    mixedDeg3 ![c0, c1, unitClass3, unitClass3] S {0, 1} =
      mixedDeg3 ![p1, p2, c0, c1] S {2, 3} := by
  let e : Fin 4 ≃ Fin 4 :=
    { toFun := ![2, 3, 0, 1]
      invFun := ![2, 3, 0, 1]
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  have hswap : mixedDeg3 ![p1, p2, c0, c1] S {2, 3} = mixedDeg3 ![c0, c1, p1, p2] S {0, 1} := by
    have hcomp : (![p1, p2, c0, c1] : Fin 4 → Class3) ∘ e = ![c0, c1, p1, p2] := by
      funext i; fin_cases i <;> rfl
    have himg : ({2, 3} : Finset (Fin 4)).map e.symm.toEmbedding = {0, 1} := by decide
    have h := mixedDeg3_comp_equiv e ![p1, p2, c0, c1] S {2, 3}
    rw [hcomp, himg] at h; exact h.symm
  rw [hswap]
  let cs0 : Fin 4 → Class3 := ![c0, c1, unitClass3, unitClass3]
  let cs1 : Fin 4 → Class3 := ![c0, c1, p1, p2]
  have hch0 : ∀ i, Chamber3 (cs0 i).1 := fun i => by
    fin_cases i <;> first | exact hc0 | exact hc1 | exact chamber3_unit
  have hch1 : ∀ i, Chamber3 (cs1 i).1 := fun i => by
    fin_cases i <;> first | exact hc0 | exact hc1 | exact hp1 | exact hp2
  have hex_poly : ∀ (cs : Fin 4 → Class3),
      ∃ (P : MvPolynomial (Fin 5) ℚ) (N0 : ℕ),
        P.totalDegree ≤ 2 ∧
        mixedDeg3 cs S {0, 1} = P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) / 4 ∧
        ∀ t : Grade, (∀ i, N0 ≤ t i) →
          P.eval (fun i => (t i : ℚ)) =
            (Module.finrank GeoField ((MvPolynomial.restrictSupport GeoField (diagonalExponents (family3 cs) t)).map
              (Ideal.Quotient.mkₐ GeoField (ext5 S)).toLinearMap) : ℚ) := fun cs => by
    obtain ⟨P, _, hp, _, _⟩ := K1_13_6_2_4_1.forms_of_counts K1_13_6_2_4_1_1.proof
      (Low48BentCycle.Generator (family3 cs)) (Low48BentCycle.slot (family3 cs))
      (gradedIdeal (family3 cs) (ext5 S)) (gradedIdeal (family3 cs) (ext5 S))
      (gradedIdeal_homogeneous (family3 cs) (ext5 S))
      (gradedIdeal_homogeneous (family3 cs) (ext5 S)) le_rfl
    have hdiag (t : Grade) (_ : ∀ j, 0 < t j) (n : ℕ) :=
      diagonal_hilbert (family3 cs) (zero_mem_family3 cs) (ext5 S) t n
    have hP_deg : P.totalDegree ≤ 2 :=
      Low48BentCycle.gradedIdeal_degree_le (family3 cs) (ext5 S) hdim hp hdiag
    obtain ⟨N0, hN0⟩ := hp
    have hmd_eq : mixedDeg3 cs S {0, 1} = P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) / 4 := by
      unfold mixedDeg3
      rw [Low48BentCycle.mixedDegree_eq (family3 cs) (ext5 S) _ ⟨N0, hN0⟩ hdiag]
      have hcard : (({0, 1} : Finset (Fin 4)).image Fin.castSucc).card = 2 := by decide
      have hsq : K1_13_6_2_4_1.squarefree (({0, 1} : Finset (Fin 4)).image Fin.castSucc) =
          Finsupp.single 0 1 + Finsupp.single 1 1 := by
        have himg : (({0, 1} : Finset (Fin 4)).image Fin.castSucc) = ({0, 1} : Finset (Fin 5)) := by decide
        rw [himg, K1_13_6_2_4_1.squarefree, Finset.sum_pair (by decide)]; rfl
      rw [hcard, hsq]; norm_num
    refine ⟨P, N0, hP_deg, hmd_eq, fun t ht => ?_⟩
    rw [hN0 t ht]
    have h1 := diagonal_hilbert (family3 cs) (zero_mem_family3 cs) (ext5 S) t 1
    rw [one_smul] at h1
    have haff := K1_13_6_2_4_1_2.quotient_image_finrank
      (MvPolynomial.restrictTotalDegree (diagonalExponents (family3 cs) t) GeoField 1)
      (diagonalIdeal (family3 cs) (ext5 S) t) (ext5 S)
      (MvPolynomial.monomialMap GeoField (diagonalExponents (family3 cs) t)) le_rfl (fun _ _ h => h)
    have hzero_d : (0 : Exponent) ∈ diagonalExponents (family3 cs) t :=
      ⟨fun _ _ => 0, fun i _ => zero_mem_family3 cs i, by simp⟩
    have himg := K1_13_6_2_4_1_2.affine_image (diagonalExponents (family3 cs) t) hzero_d 1
    rw [one_smul] at himg
    change (K1_13_6_2_4_1.gradedHilbert (Low48BentCycle.slot (family3 cs)) (gradedIdeal (family3 cs) (ext5 S)) t : ℚ) = _
    rw [h1]
    change (Module.finrank GeoField
      ((MvPolynomial.restrictTotalDegree (diagonalExponents (family3 cs) t) GeoField 1).map
        (Ideal.Quotient.mkₐ GeoField (diagonalIdeal (family3 cs) (ext5 S) t)).toLinearMap) : ℚ) = _
    rw [haff, himg]
  obtain ⟨P0, N0, hdeg0, hmd0, hev0⟩ := hex_poly cs0
  obtain ⟨P1, N1, hdeg1, hmd1, hev1⟩ := hex_poly cs1
  let R := addClass3 p1 p2
  let M : ℕ := max (max R.1.1 R.2) 1
  have hR_le : leClass3 R (scaleClass3 M unitClass3) := by
    have hchR : Chamber3 R.1 := chamber3_add hp1 hp2
    have h1 := hchR.1; have h2 := hchR.2
    simp only [leClass3, leCap3, scaleClass3, scaleCap3, unitClass3, unitCap3, M]
    omega
  let B0 : ℕ := max (max N0 N1) 1
  have hray_eq : ∀ k : ℕ, 1 ≤ k →
      P0.coeff (Finsupp.single 0 2) + P0.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * (k : ℚ) +
        P0.coeff (Finsupp.single 1 2) * (k : ℚ) ^ 2 =
      P1.coeff (Finsupp.single 0 2) + P1.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * (k : ℚ) +
        P1.coeff (Finsupp.single 1 2) * (k : ℚ) ^ 2 := fun k hk => by
    apply le_antisymm
    · -- `P0(N, k*N, B0, B0, B0) ≤ P1(N, k*N, 2*B0, 2*B0, 2*B0)`
      obtain ⟨b0, d0, hq0⟩ := eval_quad_ray P0 hdeg0 k B0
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
        rw [diagonalExponents_family3' cs0 hch0 t0] at hm
        rw [diagonalExponents_family3' cs1 hch1 t1]
        have hm0 := m4_zero_of_mem_support3Cap5_add_last' hm hm4
        have hle_sum : leClass3 (scaleClass3 2 (sumClass3 cs0 fun i => t0 i.castSucc))
            (scaleClass3 2 (sumClass3 cs1 fun i => t1 i.castSucc)) := by
          have h1 := hcov.1.1; have h2 := hcov.1.2.1; have h3 := hcov.1.2.2; have h4 := hcov.2
          simp only [addClass3, addCap3, unitClass3, unitCap3] at h1 h2 h3 h4
          simp only [leClass3, leCap3, scaleClass3, scaleCap3, sumClass3, Fin.sum_univ_four,
            cs0, cs1, t0, t1, unitClass3, unitCap3, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, grade5'_cs0, grade5'_cs1, grade5'_cs2, grade5'_cs3]
          refine ⟨⟨by nlinarith, by nlinarith, by nlinarith⟩, by nlinarith⟩
        simpa using Set.add_mem_add (Koala7000.Bezout3Cap.support3Cap5_mono hle_sum hm0)
          (Koala7000.Bezout3Cap.zero_mem_nsmul_lastSlotSet _)
    · -- `P1(N, k*N, B0, B0, B0) ≤ P0(N, k*N, M*B0, M*B0, M*B0)`
      obtain ⟨b1, d1, hq1⟩ := eval_quad_ray P1 hdeg1 k B0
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
        rw [diagonalExponents_family3' cs1 hch1 t1] at hm
        rw [diagonalExponents_family3' cs0 hch0 t0]
        have hm0 := m4_zero_of_mem_support3Cap5_add_last' hm hm4
        have hle_sum : leClass3 (scaleClass3 2 (sumClass3 cs1 fun i => t1 i.castSucc))
            (scaleClass3 2 (sumClass3 cs0 fun i => t0 i.castSucc)) := by
          have h1 := hR_le.1.1; have h2 := hR_le.1.2.1; have h3 := hR_le.1.2.2; have h4 := hR_le.2
          simp only [R, addClass3, addCap3, scaleClass3, scaleCap3, unitClass3, unitCap3] at h1 h2 h3 h4
          simp only [leClass3, leCap3, scaleClass3, scaleCap3, sumClass3, Fin.sum_univ_four,
            cs0, cs1, t0, t1, unitClass3, unitCap3, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, grade5'_cs0, grade5'_cs1, grade5'_cs2, grade5'_cs3]
          refine ⟨⟨by nlinarith, by nlinarith, by nlinarith⟩, by nlinarith⟩
        simpa using Set.add_mem_add (Koala7000.Bezout3Cap.support3Cap5_mono hle_sum hm0)
          (Koala7000.Bezout3Cap.zero_mem_nsmul_lastSlotSet _)
  have h1 := hray_eq 1 (by decide)
  have h2 := hray_eq 2 (by decide)
  have h3 := hray_eq 3 (by decide)
  rw [hmd0, hmd1]
  push_cast at h1 h2 h3
  linarith

/-- Decomposition of `curveDeg C c` into the 4 nonnegative generator degrees `{U, Y0, Z0, J0}`. -/
theorem curveDeg_decomp {C : Ideal Poly4} (hdim : DimLE4 C 1) {c : Class3} (hc : Chamber3 c.1) :
    curveDeg C c =
      (c.2 : ℚ) * curveDeg C UClass +
      ((c.1.1 - c.1.2.1 : ℕ) : ℚ) * curveDeg C Y0Class +
      ((c.1.2.1 - c.1.2.2 : ℕ) : ℚ) * curveDeg C Z0Class +
      (c.1.2.2 : ℚ) * curveDeg C J0Class := by
  have heq : c = addClass3 (addClass3 (addClass3 (scaleClass3 c.2 UClass)
      (scaleClass3 (c.1.1 - c.1.2.1) Y0Class))
      (scaleClass3 (c.1.2.1 - c.1.2.2) Z0Class))
      (scaleClass3 c.1.2.2 J0Class) := by
    rcases c with ⟨⟨d, t, u⟩, a⟩
    have h1 : u ≤ t := hc.1; have h2 : t ≤ d := hc.2
    simp only [addClass3, addCap3, scaleClass3, scaleCap3, UClass, Y0Class, Z0Class, J0Class,
      mul_zero, mul_one, zero_add, add_zero]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> dsimp only <;> omega
  conv_lhs => rw [heq]
  have hch1 := chamber3_scale chamber3_U c.2
  have hch2 := chamber3_scale chamber3_Y0 (c.1.1 - c.1.2.1)
  have hch3 := chamber3_scale chamber3_Z0 (c.1.2.1 - c.1.2.2)
  have hch4 := chamber3_scale chamber3_J0 c.1.2.2
  rw [curveDeg_add hdim (chamber3_add (chamber3_add hch1 hch2) hch3) hch4,
    curveDeg_add hdim (chamber3_add hch1 hch2) hch3,
    curveDeg_add hdim hch1 hch2,
    curveDeg_scale hdim chamber3_U c.2,
    curveDeg_scale hdim chamber3_Y0 (c.1.1 - c.1.2.1),
    curveDeg_scale hdim chamber3_Z0 (c.1.2.1 - c.1.2.2),
    curveDeg_scale hdim chamber3_J0 c.1.2.2]

/-- Improved `(26.C)` curve envelope inequality:
`(K / 10000) * curveDeg C (L0, 0) ≤ curveDeg C Dcl + (1 / 10000) * curveDeg C (N, 0)`. -/
theorem curveDeg_envelope_26C {C : Ideal Poly4} (hdim : DimLE4 C 1)
    {k : ℕ} {p q C0 C1 : Cap3} {B0 g0 B1 : ℕ}
    (hL0 : Chamber3 (pairL0 p q C0)) (hC0 : Chamber3 C0) (hC1 : Chamber3 C1) :
    ((Kcost0 k (pairL0 p q C0).1 : ℚ) / 10000) * curveDeg C (pairL0 p q C0, 0) ≤
      curveDeg C (pairDcl C0 B0 g0 C1 B1) +
        (1 / 10000 : ℚ) * curveDeg C (pairN k p q C0 B0 g0 C1 B1, 0) := by
  let L0 := pairL0 p q C0
  let K := Kcost0 k L0.1
  let Dcl := pairDcl C0 B0 g0 C1 B1
  let N := pairN k p q C0 B0 g0 C1 B1
  have hD_ch : Chamber3 Dcl.1 := chamber3_max (chamber3_scale hC0 (g0 + 1)) hC1
  have hN_ch : Chamber3 N := chamber3_env3 _ _ _
  have hU_nn : 0 ≤ curveDeg C UClass := mixedDeg3_nonneg _ C {0} (by simpa using hdim)
  have hY_nn : 0 ≤ curveDeg C Y0Class := mixedDeg3_nonneg _ C {0} (by simpa using hdim)
  have hYZ : curveDeg C Y0Class ≤ curveDeg C Z0Class :=
    curveDeg_mono hdim chamber3_Y0 chamber3_Z0 (leClass3_mk le_rfl (Nat.zero_le _) le_rfl le_rfl)
  have hZJ : curveDeg C Z0Class ≤ curveDeg C J0Class :=
    curveDeg_mono hdim chamber3_Z0 chamber3_J0 (leClass3_mk le_rfl le_rfl (Nat.zero_le _) le_rfl)
  have hN_ge := env3_ge ((K : ℤ) * L0.1 - 10000 * Dcl.1.1)
    ((K : ℤ) * L0.2.1 - 10000 * Dcl.1.2.1) ((K : ℤ) * L0.2.2 - 10000 * Dcl.1.2.2)
  have h1 : (K : ℚ) * L0.1 ≤ 10000 * Dcl.1.1 + N.1 := by
    have hZ : (K : ℤ) * L0.1 - 10000 * Dcl.1.1 ≤ N.1 := hN_ge.1
    have : (K : ℤ) * L0.1 ≤ 10000 * Dcl.1.1 + N.1 := by omega
    exact_mod_cast this
  have h2 : (K : ℚ) * L0.2.1 ≤ 10000 * Dcl.1.2.1 + N.2.1 := by
    have hZ : (K : ℤ) * L0.2.1 - 10000 * Dcl.1.2.1 ≤ N.2.1 := hN_ge.2.1
    have : (K : ℤ) * L0.2.1 ≤ 10000 * Dcl.1.2.1 + N.2.1 := by omega
    exact_mod_cast this
  have h3 : (K : ℚ) * L0.2.2 ≤ 10000 * Dcl.1.2.2 + N.2.2 := by
    have hZ : (K : ℤ) * L0.2.2 - 10000 * Dcl.1.2.2 ≤ N.2.2 := hN_ge.2.2
    have : (K : ℤ) * L0.2.2 ≤ 10000 * Dcl.1.2.2 + N.2.2 := by omega
    exact_mod_cast this
  change ((K : ℚ) / 10000) * curveDeg C (L0, 0) ≤ curveDeg C Dcl + (1 / 10000 : ℚ) * curveDeg C (N, 0)
  rw [curveDeg_decomp (c := (L0, 0)) hdim hL0, curveDeg_decomp (c := Dcl) hdim hD_ch,
    curveDeg_decomp (c := (N, 0)) hdim hN_ch]
  have hLsub1 : ((L0.1 - L0.2.1 : ℕ) : ℚ) = (L0.1 : ℚ) - L0.2.1 := Nat.cast_sub hL0.2
  have hLsub2 : ((L0.2.1 - L0.2.2 : ℕ) : ℚ) = (L0.2.1 : ℚ) - L0.2.2 := Nat.cast_sub hL0.1
  have hDsub1 : ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) = (Dcl.1.1 : ℚ) - Dcl.1.2.1 := Nat.cast_sub hD_ch.2
  have hDsub2 : ((Dcl.1.2.1 - Dcl.1.2.2 : ℕ) : ℚ) = (Dcl.1.2.1 : ℚ) - Dcl.1.2.2 := Nat.cast_sub hD_ch.1
  have hNsub1 : ((N.1 - N.2.1 : ℕ) : ℚ) = (N.1 : ℚ) - N.2.1 := Nat.cast_sub hN_ch.2
  have hNsub2 : ((N.2.1 - N.2.2 : ℕ) : ℚ) = (N.2.1 : ℚ) - N.2.2 := Nat.cast_sub hN_ch.1
  rw [hLsub1, hLsub2, hDsub1, hDsub2, hNsub1, hNsub2]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have hD2_nn : (0 : ℚ) ≤ (Dcl.2 : ℚ) * curveDeg C UClass := mul_nonneg (Nat.cast_nonneg _) hU_nn
  nlinarith

/-- Helper: `I3` linearity in slot 3 across the 4 generator classes `{U, Y0, Z0, J0}`. -/
lemma I3_decomp_slot2 (p1 p2 c E : Class3) (hc : Chamber3 c.1) :
    (I3 p1 p2 c E : ℚ) =
      (c.2 : ℚ) * (I3 p1 p2 UClass E : ℚ) +
      ((c.1.1 - c.1.2.1 : ℕ) : ℚ) * (I3 p1 p2 Y0Class E : ℚ) +
      ((c.1.2.1 - c.1.2.2 : ℕ) : ℚ) * (I3 p1 p2 Z0Class E : ℚ) +
      (c.1.2.2 : ℚ) * (I3 p1 p2 J0Class E : ℚ) := by
  have h1 : ((c.1.1 - c.1.2.1 : ℕ) : ℚ) = (c.1.1 : ℚ) - c.1.2.1 := Nat.cast_sub hc.2
  have h2 : ((c.1.2.1 - c.1.2.2 : ℕ) : ℚ) = (c.1.2.1 : ℚ) - c.1.2.2 := Nat.cast_sub hc.1
  rw [h1, h2]
  unfold I3 M3 M3Z cap3Z UClass Y0Class Z0Class J0Class
  push_cast; ring

/-- Helper: `I3` linearity in slot 4 for `A1hat = R1 / r1 + (B1 / r1) * p7000 * UClass`. -/
lemma I3_A1hat_decomp (p1 p2 c : Class3) (C1 : Cap3) (B1 g1 : ℕ) :
    (I3 p1 p2 c (C1, B1) : ℚ) / ((g1 + 1 : ℕ) : ℚ) +
      ((B1 / (g1 + 1) * p7000 : ℕ) : ℚ) * (I3 p1 p2 c UClass : ℚ) =
    (I3 p1 p2 c (pairA1hat C1 B1 g1) : ℚ) / ((g1 + 1 : ℕ) : ℚ) := by
  have hr : ((g1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  unfold pairA1hat
  dsimp only
  set q := B1 / (g1 + 1)
  unfold I3 M3 M3Z cap3Z UClass
  push_cast; field_simp [hr]; ring

/-! ### Section 3: Theorem `(26.C)` Pair Bound (`cascade_pair_bound`) -/

/-- Helper: sum of `mixedDeg3 ![gen, E, unit, unit] S {0, 1}` over a set `Surfs` of minimal primes
of `Ideal.span {P1, P2}` (where `P1` is irreducible and `¬ (P1 ∣ P2)`) is bounded by
`I3 x y gen E`. -/
lemma sum_surfs_mixedDeg3_le_I3 {x y E0 E1 : Class3}
    (hx : Chamber3 x.1) (hy : Chamber3 y.1) (hE0 : Chamber3 E0.1) (hE1 : Chamber3 E1.1)
    (hcov : leClass3 unitClass3 (addClass3 x y))
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap3 x P1) (hP2_cap : HasCap3 y P2)
    (Surfs : Finset (Ideal Poly4))
    (hSurfs : ∀ S ∈ Surfs, (Ideal.span {P1, P2}).IsMinimalPrime S) :
    ∑ S ∈ Surfs, mixedDeg3 ![E0, E1, unitClass3, unitClass3] S {0, 1} ≤ (I3 x y E0 E1 : ℚ) := by
  let cs : Fin 4 → Class3 := ![x, y, E0, E1]
  have hcov_cs : CoversCoords cs := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := hcov.1.1; simp only [addClass3, addCap3, unitClass3, unitCap3] at h1
      by_cases hx1 : 1 ≤ x.1.1
      · exact ⟨0, hx1⟩
      · exact ⟨1, show 1 ≤ y.1.1 by omega⟩
    · have h2 := hcov.1.2.1; simp only [addClass3, addCap3, unitClass3, unitCap3] at h2
      by_cases hx2 : 1 ≤ x.1.2.1
      · exact ⟨0, hx2, hx2.trans hx.2⟩
      · exact ⟨1, show 1 ≤ y.1.2.1 by omega, (show 1 ≤ y.1.2.1 by omega).trans hy.2⟩
    · have h3 := hcov.1.2.2; simp only [addClass3, addCap3, unitClass3, unitCap3] at h3
      by_cases hx3 : 1 ≤ x.1.2.2
      · exact ⟨0, hx3, hx3.trans hx.1, (hx3.trans hx.1).trans hx.2⟩
      · exact ⟨1, show 1 ≤ y.1.2.2 by omega, (show 1 ≤ y.1.2.2 by omega).trans hy.1, ((show 1 ≤ y.1.2.2 by omega).trans hy.1).trans hy.2⟩
    · have h4 := hcov.2; simp only [addClass3, addCap3, unitClass3, unitCap3] at h4
      by_cases hx4 : 1 ≤ x.2
      · exact ⟨0, hx4⟩
      · exact ⟨1, show 1 ≤ y.2 by omega⟩
  have hch_cs : ∀ i, Chamber3 (cs i).1 := fun i => by
    fin_cases i <;> first | exact hx | exact hy | exact hE0 | exact hE1
  have hP1_prime : (Ideal.span {P1}).IsPrime :=
    (Ideal.span_singleton_prime hP1_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP1_irr)
  have hP2_not : P2 ∉ Ideal.span {P1} := fun h => hndvd (Ideal.mem_span_singleton.mp h)
  have hspan_eq : Ideal.span {P1, P2} = Ideal.span {P1} ⊔ Ideal.span {P2} := by
    rw [Ideal.span_insert, sup_comm]
  have hdim_P1 : DimLE4 (Ideal.span {P1}) 3 := by
    have hr : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) P1) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hP1_irr.ne_zero))
    simpa using dimLE4_after_section hr dimLE4_bot
  have hdim_12 : DimLE4 (Ideal.span {P1, P2}) 2 := by
    rw [hspan_eq]
    have hr : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {P1}) P2) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hP2_not)
    exact dimLE4_after_section hr hdim_P1
  have hsum_eq : ∑ S ∈ Surfs, mixedDeg3 ![E0, E1, unitClass3, unitClass3] S {0, 1} =
      ∑ S ∈ Surfs, ((1 : ℕ) : ℚ) * mixedDeg3 cs S {2, 3} := by
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Nat.cast_one, one_mul]
    exact mixedDeg3_surf_indep (dimLE4_of_le (hSurfs S hS).le hdim_12) hE0 hE1 hx hy hcov
  rw [hsum_eq]
  have hstep1 := cycleComparison_poly4 hcov_cs (Ideal.span {P1, P2}) {2, 3} (by simpa using hdim_12)
    Surfs id (fun _ => 1) (Set.injOn_id _)
    (fun S hS => ⟨hSurfs S hS, one_le_lengthAt4 (hSurfs S hS)⟩)
  have hstep2 : mixedDeg3 cs (Ideal.span {P1, P2}) {2, 3} ≤ mixedDeg3 cs (Ideal.span {P1}) {1, 2, 3} := by
    rw [hspan_eq]
    have hr : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {P1}) P2) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hP2_not)
    have h := properCut_poly4 cs (Ideal.span {P1}) {2, 3} 1 (by decide) (by simpa using hdim_P1) P2
      (by simpa [cs] using hP2_cap) hr
    simpa [show insert (1 : Fin 4) ({2, 3} : Finset (Fin 4)) = {1, 2, 3} by decide] using h
  have hstep3 : mixedDeg3 cs (Ideal.span {P1}) {1, 2, 3} ≤ mixedDeg3 cs ⊥ Finset.univ := by
    have hr : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) P1) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hP1_irr.ne_zero))
    have h := properCut_poly4 cs ⊥ {1, 2, 3} 0 (by decide) (by simpa using dimLE4_bot) P1
      (by simpa [cs] using hP1_cap) hr
    simpa [show insert (0 : Fin 4) ({1, 2, 3} : Finset (Fin 4)) = Finset.univ by decide] using h
  have hbot : mixedDeg3 cs ⊥ Finset.univ = (I3 x y E0 E1 : ℚ) := by
    simpa [cs] using mixedDeg3_bot_eq_I3 cs hch_cs
  dsimp only [id] at hstep1
  linarith [hstep1, hstep2, hstep3, hbot]

/-- Helper: every minimal prime `S` of `Ideal.span {P1, P2}` (with `P1` irreducible, `¬ P1 ∣ P2`)
has exact dimension 2 (`DimLE4 S 2 ∧ ¬ DimLE4 S 1`). -/
lemma minimalPrime_pair_dim2 {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    {S : Ideal Poly4} (hmin : (Ideal.span {P1, P2}).IsMinimalPrime S) :
    DimLE4 S 2 ∧ ¬ DimLE4 S 1 := by
  have hP1_prime : (Ideal.span {P1}).IsPrime :=
    (Ideal.span_singleton_prime hP1_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP1_irr)
  have hP2_not : P2 ∉ Ideal.span {P1} := fun h => hndvd (Ideal.mem_span_singleton.mp h)
  have hbot_deg : (MvPolynomial.affineHilbertPolynomial (ext5 (⊥ : Ideal Poly4))).natDegree = 4 := by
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

private lemma Kcost0_mono_k {kM k L : ℕ} (hk : kM ≤ k) (hguard : 8 * k * L < p7000) :
    Kcost0 kM L ≤ Kcost0 k L := by
  unfold Kcost0
  have hnum_le : 2 * p7000 - 15 * k * L ≤ 2 * p7000 - 15 * kM * L := by
    have : 15 * kM * L ≤ 15 * k * L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)
    omega
  have hnum_pos : 0 < 2 * p7000 - 15 * k * L := by
    have he : 8 * (k * L) < p7000 := by simpa only [Nat.mul_assoc] using hguard
    rw [Nat.mul_assoc]; omega
  apply max_le_max_left
  set n1 := 2 * p7000 - 15 * kM * L
  set n2 := 2 * p7000 - 15 * k * L
  have hn1_pos : 0 < n1 := by omega
  have h1sq : 0 < n1 * n1 := Nat.mul_pos hn1_pos hn1_pos
  have h2sq : 0 < n2 * n2 := Nat.mul_pos hnum_pos hnum_pos
  have hcross : (4 * (2 * p7000) * (2 * p7000 + n1)) * (n2 * n2) ≤
      (4 * (2 * p7000) * (2 * p7000 + n2)) * (n1 * n1) := by
    have h1 : n2 * n2 ≤ n1 * n1 := Nat.mul_le_mul hnum_le hnum_le
    have h2 : n2 * (n1 * n2) ≤ n1 * (n1 * n2) := Nat.mul_le_mul_right _ hnum_le
    nlinarith
  set q2 := (10000 * (4 * (2 * p7000) * (2 * p7000 + n2)) + n2 * n2 - 1) / (n2 * n2)
  have hq2_ge : 10000 * (4 * (2 * p7000) * (2 * p7000 + n2)) ≤ q2 * (n2 * n2) := by
    have h1 := Nat.div_add_mod (10000 * (4 * (2 * p7000) * (2 * p7000 + n2)) + n2 * n2 - 1) (n2 * n2)
    have h2 := Nat.mod_lt (10000 * (4 * (2 * p7000) * (2 * p7000 + n2)) + n2 * n2 - 1) h2sq
    have h3 : n2 * n2 * q2 = q2 * (n2 * n2) := mul_comm _ _
    have h4 : 10000 * (4 * (2 * p7000) * (2 * p7000 + n2)) + n2 * n2 - 1 + 1 =
        10000 * (4 * (2 * p7000) * (2 * p7000 + n2)) + n2 * n2 := by omega
    have h5 : q2 * (n2 * n2) + (10000 * (4 * (2 * p7000) * (2 * p7000 + n2)) + n2 * n2 - 1) % (n2 * n2) + 1 =
        10000 * (4 * (2 * p7000) * (2 * p7000 + n2)) + n2 * n2 := by rw [← h3, h1, h4]
    omega
  have hmul1 : 10000 * (4 * (2 * p7000) * (2 * p7000 + n1)) * (n2 * n2) ≤
      q2 * (n1 * n1) * (n2 * n2) := by nlinarith
  have hmul2 : 10000 * (4 * (2 * p7000) * (2 * p7000 + n1)) ≤ q2 * (n1 * n1) :=
    Nat.le_of_mul_le_mul_right hmul1 h2sq
  rw [Nat.div_le_iff_le_mul_add_pred h1sq]
  have hsub : 10000 * (4 * (2 * p7000) * (2 * p7000 + n1)) + n1 * n1 - 1 =
      10000 * (4 * (2 * p7000) * (2 * p7000 + n1)) + (n1 * n1 - 1) := by omega
  rw [hsub, mul_comm (n1 * n1) q2]; exact Nat.add_le_add_right hmul2 (n1 * n1 - 1)

private lemma Cstat_mono_mid {kM k : ℕ} (hkM_lo : 131071 ≤ kM) (hkM_hi : kM ≤ 134446) (hk : kM ≤ k) :
    Cstat kM ≤ Cstat k := by
  have hC_eq : Cstat kM = 4 * kM := by
    unfold Cstat
    refine max_eq_left ?_
    have hT : T7000 = 179322 := rfl
    have hdiff : n7000 - T7000 = 82822 := by decide
    have hd : 0 < T7000 - kM := by rw [hT]; omega
    have hdiv : (2 * kM * (n7000 - T7000) + (T7000 - kM) - 1) / (T7000 - kM) ≤ 4 * kM - 2 := by
      rw [Nat.div_le_iff_le_mul_add_pred hd]
      have hmul : (4 * kM - 2) * 44876 ≤ (4 * kM - 2) * (T7000 - kM) :=
        Nat.mul_le_mul_left _ (by rw [hT]; omega)
      have hbound : 2 * kM * (n7000 - T7000) ≤ (4 * kM - 2) * 44876 := by
        rw [hdiff]
        have h1 : 2 * kM * 82822 + 89752 ≤ 4 * kM * 44876 := by
          have hA : 2 * kM * 82822 = 165644 * kM := by ring
          have hB : 4 * kM * 44876 = 179504 * kM := by ring
          rw [hA, hB]
          have hC : 89752 ≤ 13860 * kM :=
            le_trans (by decide : 89752 ≤ 13860 * 131071) (Nat.mul_le_mul_left 13860 hkM_lo)
          calc 165644 * kM + 89752 ≤ 165644 * kM + 13860 * kM := Nat.add_le_add_left hC _
            _ = 179504 * kM := by ring
        have h2 : (4 * kM - 2) * 44876 + 89752 = 4 * kM * 44876 := by
          calc (4 * kM - 2) * 44876 + 89752
              = (4 * kM - 2) * 44876 + 2 * 44876 := rfl
            _ = (4 * kM - 2 + 2) * 44876 := (Nat.add_mul _ _ _).symm
            _ = 4 * kM * 44876 := by rw [Nat.sub_add_cancel (by omega)]
        exact Nat.le_of_add_le_add_right (h1.trans_eq h2.symm)
      have hle : 2 * kM * (n7000 - T7000) ≤ (4 * kM - 2) * (T7000 - kM) := hbound.trans hmul
      have hsub : 2 * kM * (n7000 - T7000) + (T7000 - kM) - 1 =
          2 * kM * (n7000 - T7000) + (T7000 - kM - 1) := by omega
      rw [hsub, mul_comm (T7000 - kM) (4 * kM - 2)]; exact Nat.add_le_add_right hle _
    omega
  rw [hC_eq]; exact le_trans (Nat.mul_le_mul_left 4 hk) (le_max_left _ _)

private lemma cpConst_mono_mid {kM k : ℕ} (hkM_hi : kM ≤ 134446) :
    cpConst kM ≤ cpConst k := by
  have hcp_eq : cpConst kM = 587255 := by
    unfold cpConst
    refine max_eq_left (max_le (by omega) ?_)
    have hT : T7000 = 179322 := rfl
    have hdiff : n7000 - T7000 = 82822 := by decide
    have hd : 0 < T7000 - kM := by rw [hT]; omega
    have hdiv : ((2 * kM + 8) * (n7000 - T7000) + (T7000 - kM) - 1) / (T7000 - kM) ≤ 587243 := by
      rw [Nat.div_le_iff_le_mul_add_pred hd]
      have hmul : 587243 * 44876 ≤ 587243 * (T7000 - kM) :=
        Nat.mul_le_mul_left _ (by rw [hT]; omega)
      have hbound : (2 * kM + 8) * (n7000 - T7000) ≤ 587243 * 44876 := by
        rw [hdiff]
        exact (Nat.mul_le_mul_right 82822 (show 2 * kM + 8 ≤ 2 * 134446 + 8 by omega)).trans (by decide)
      have hle : (2 * kM + 8) * (n7000 - T7000) ≤ 587243 * (T7000 - kM) := hbound.trans hmul
      have hsub : (2 * kM + 8) * (n7000 - T7000) + (T7000 - kM) - 1 =
          (2 * kM + 8) * (n7000 - T7000) + (T7000 - kM - 1) := by omega
      rw [hsub, mul_comm (T7000 - kM) 587243]; exact Nat.add_le_add_right hle _
    omega
  rw [hcp_eq]; exact le_max_left _ _

/-- **Theorem `(26.C)`: Two-Donor Decoupled Cascade Pair Bound (`cascade_pair_bound`).**
Given an anchored model/family `(M, F)` at `T = 179322` (`1609 ≤ M.overhead ≤ 3375`),
coprime polynomials `(P1, P2)` (`P1` irreducible of class `x ≤ xbar`, `P2` of class `y`, `¬ P1 ∣ P2`),
two static-stripped symmetric donors `(H0', C0, B0, g0)` and `(H1', C1, B1, g1)` vanishing with all
mixed Hasse tests on every shift `γ ∈ Γ_pair`, and `IsolatedJet22JSpec`, the retained shift count
on `V(P1, P2)` satisfies `(Γ_pair.card : ℚ) ≤ ∑ i : Fin 4, pairRatesNat ... i * coord4 x i`. -/
theorem cascade_pair_bound {u del} (M : P1.ModelAt 34571 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 1609 ≤ M.overhead) (hhi : M.overhead ≤ 3375)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    (h22J : IsolatedJet22JSpec)
    {k : ℕ} (hk : b7000 + M.overhead.toNat ≤ k)
    {x xbar y : Class3} (hx : Chamber3 x.1) (hxbar : Chamber3 xbar.1) (hy : Chamber3 y.1)
    (hle_x : leClass3 x xbar)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hP1_cap : HasCap3 x P1) (hP2_cap : HasCap3 y P2)
    {C0 C1 : Cap3} {B0 g0 B1 g1 : ℕ} (hC0 : Chamber3 C0) (hC1 : Chamber3 C1)
    {H0' H1' : Poly5} (hH0'_ne : H0' ≠ 0) (hH1'_ne : H1' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH1'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H1'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ B0) (hH0'_cap : ∀ j, HasCap3 (C0, B0) (H0'.coeff j))
    (hH1'_deg : H1'.natDegree ≤ B1) (hH1'_cap : ∀ j, HasCap3 (C1, B1) (H1'.coeff j))
    (hguards : pairGuardsBool k xbar y C0 B0 g0 C1 B1 g1 = true)
    {Γ_pair : Finset K} (hsub : Γ_pair ⊆ Γ)
    (hvan1 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P1 = 0)
    (hvan2 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P2 = 0)
    (hvanH0 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ g0, ∀ r1 ≤ g0,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (hvanH1 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ g1, ∀ r1 ≤ g1,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H1'))) = 0) :
    (Γ_pair.card : ℚ) ≤
      ∑ i : Fin 4, (pairRatesNat k xbar y C0 B0 g0 C1 B1 g1 i : ℚ) * (coord4 x i : ℚ) := by
  classical
  -- Unpack all guards from `pairGuardsBool = true`.
  unfold pairGuardsBool at hguards
  simp only [Bool.and_eq_true, decide_eq_true_eq, rateM3_eq, rateI3_eq] at hguards
  rcases hguards with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg0, hg1⟩, hB0_pos⟩, hB0_lt⟩, hB1_pos⟩, hB1_lt⟩,
    hxbar_u⟩, hxbar_lt⟩, hy_u⟩, hy_a⟩, hL0_u⟩, hL0_t⟩, hL0_d⟩, hsum_d⟩, hsum_t⟩, hsum_u⟩,
    heps_k⟩, hg_J0U⟩, hg_Y0J0⟩, hg_C0⟩, hg_R0Y0⟩, hg_R1Y0⟩
  let kM : ℕ := b7000 + M.overhead.toNat
  let L0 : Cap3 := pairL0 xbar.1 y.1 C0
  let R0 : Class3 := (C0, B0)
  let R1 : Class3 := (C1, B1)
  let A0 : Class3 := (C0, B0 * (p7000 + 1))
  let a1 : Class3 := (C0, B0 + (B0 - 1) * p7000)
  let A1 : Class3 := (C1, B1 * (p7000 + 1))
  let r0 : ℕ := g0 + 1
  let r1 : ℕ := g1 + 1
  let Dcl : Class3 := pairDcl C0 B0 g0 C1 B1
  let N : Cap3 := pairN k xbar.1 y.1 C0 B0 g0 C1 B1
  let A1hat : Class3 := pairA1hat C1 B1 g1
  have hL0_ch : Chamber3 L0 := ⟨hL0_t, hL0_d⟩
  have hDcl_ch : Chamber3 Dcl.1 := chamber3_max (chamber3_scale hC0 r0) hC1
  have hN_ch : Chamber3 N := chamber3_env3 _ _ _
  have hcov_xy : leClass3 unitClass3 (addClass3 x y) := by
    have hy1 := hy.1; have hy2 := hy.2
    simp only [leClass3, leCap3, addClass3, addCap3, unitClass3, unitCap3]; omega
  -- Monotonicity of `Kcost0` and `Cstat` in `kM ≤ k`:
  have hK_le : Kcost0 kM L0.1 ≤ Kcost0 k L0.1 := Kcost0_mono_k hk heps_k
  have hCstat_le : Cstat kM ≤ Cstat k := Cstat_mono_mid (by dsimp only [kM, b7000]; omega) (by dsimp only [kM, b7000]; omega) hk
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
            change Polynomial.C c * Polynomial.X ^ n = Polynomial.monomial n c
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
  -- Helper: guard monotonicity `I3 x y c3 c4 ≤ I3 xbar y c3 c4`!
  have hI3_mono_x : ∀ c3 c4 : Class3, Chamber3 c3.1 → Chamber3 c4.1 →
      I3 x y c3 c4 ≤ I3 xbar y c3 c4 := fun c3 c4 hc3 hc4 => by
    rw [I3_decomp_left x, I3_decomp_left xbar]
    have h0 := I3_axis_nonneg 0 hy hc3 hc4
    have h1 := I3_axis_nonneg 1 hy hc3 hc4
    have h2 := I3_axis_nonneg 2 hy hc3 hc4
    have h3 := I3_axis_nonneg 3 hy hc3 hc4
    have hd : (x.1.1 : ℤ) ≤ xbar.1.1 := by exact_mod_cast hle_x.1.1
    have ht : (x.1.2.1 : ℤ) ≤ xbar.1.2.1 := by exact_mod_cast hle_x.1.2.1
    have hu : (x.1.2.2 : ℤ) ≤ xbar.1.2.2 := by exact_mod_cast hle_x.1.2.2
    have ha : (x.2 : ℤ) ≤ xbar.2 := by exact_mod_cast hle_x.2
    nlinarith
  -- Step 2: Count shifts on `SpecSurfs = VertS ∪ AlgYS ∪ ProdS`!
  let Γ_on (S : Ideal Poly4) : Finset K := Γ_pair.filter fun γ => S ≤ pointKer4 (jetPoint M F γ)
  let Γ_vert := VertS.biUnion Γ_on
  let Γ_algY := AlgYS.biUnion Γ_on
  let Γ_prod := ProdS.biUnion Γ_on
  let Γ_spec := Γ_vert ∪ Γ_algY ∪ Γ_prod
  let Γ_res := Γ_pair \ Γ_spec
  have hvert_card : (Γ_vert.card : ℚ) ≤ (I3 x y J0Class J0Class : ℚ) := by
    have hbi : (Γ_vert.card : ℚ) ≤ ∑ S ∈ VertS, ((Γ_on S).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine hbi.trans ((Finset.sum_le_sum fun S hS => ?_).trans
      (sum_surfs_mixedDeg3_le_I3 hx hy chamber3_J0 chamber3_J0 hcov_xy hP1_irr hndvd hP1_cap hP2_cap VertS
        (fun S hS => hAll_min S (Finset.mem_filter.mp hS).1)))
    obtain ⟨hS_all, hS_vert⟩ := Finset.mem_filter.mp hS
    have hmin := hAll_min S hS_all
    have hdim := hAll_dim S hS_all
    by_cases hne : (Γ_on S).Nonempty
    · obtain ⟨γ0, hγ0⟩ := hne
      have hon0 : S ≤ pointKer4 (jetPoint M F γ0) := (Finset.mem_filter.mp hγ0).2
      have hcard1 : (Γ_on S).card ≤ 1 :=
        vertical_prime_count M F hmin.isPrime hS_vert (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      -- Extract linear factor `X 3 - C (pt 3) ∈ S` from `f(X 3) ∈ S` and `f(pt 3) = 0`:
      have hlin : MvPolynomial.X 3 - MvPolynomial.C (jetPoint M F γ0 3) ∈ S := by
        obtain ⟨f, hfne, hfin⟩ := hS_vert
        have hex : ∃ n, ∃ g : Polynomial BaseField, g ≠ 0 ∧ g.natDegree = n ∧ Polynomial.aeval (MvPolynomial.X 3) g ∈ S :=
          ⟨f.natDegree, f, hfne, rfl, hfin⟩
        obtain ⟨g, hgne, hgdeg, hgin⟩ := Nat.find_spec hex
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
      have h1le := one_le_mixedDeg3_J0J0_of_vertical_surf
        (cs := ![unitClass3, unitClass3, J0Class, J0Class])
        (coversCoords_of_unit (i := 0) (by simp [leClass3, leCap3]))
        (fun i => by fin_cases i <;> first | exact chamber3_unit | exact chamber3_J0)
        (by simp [leClass3, leCap3, addClass3, addCap3, unitClass3, unitCap3, J0Class])
        rfl rfl hmin.isPrime hdim.1 hdim.2 hon0 hlin
      have hswap_J : mixedDeg3 ![J0Class, J0Class, unitClass3, unitClass3] S {0, 1} =
          mixedDeg3 ![unitClass3, unitClass3, J0Class, J0Class] S {2, 3} :=
        mixedDeg3_surf_indep hdim.1 chamber3_J0 chamber3_J0 chamber3_unit chamber3_unit
          (by simp [leClass3, leCap3, addClass3, addCap3, unitClass3, unitCap3])
      rw [hswap_J]; exact le_trans (by exact_mod_cast hcard1) h1le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      exact mixedDeg3_nonneg _ S {0, 1} (by simpa using hdim.1)
  have halgY_card : (Γ_algY.card : ℚ) ≤ (I3 x y J0Class Y0Class : ℚ) + (p7000 : ℚ) * (I3 x y J0Class UClass : ℚ) := by
    have hbi : (Γ_algY.card : ℚ) ≤ ∑ S ∈ AlgYS, ((Γ_on S).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum1 := sum_surfs_mixedDeg3_le_I3 hx hy chamber3_J0 chamber3_Y0 hcov_xy hP1_irr hndvd hP1_cap hP2_cap AlgYS
      (fun S hS => hAll_min S (Finset.mem_filter.mp hS).1)
    have hsum2 := sum_surfs_mixedDeg3_le_I3 hx hy chamber3_J0 chamber3_U hcov_xy hP1_irr hndvd hP1_cap hP2_cap AlgYS
      (fun S hS => hAll_min S (Finset.mem_filter.mp hS).1)
    have hper : ∀ S ∈ AlgYS, ((Γ_on S).card : ℚ) ≤
        mixedDeg3 ![J0Class, Y0Class, unitClass3, unitClass3] S {0, 1} +
          (p7000 : ℚ) * mixedDeg3 ![J0Class, UClass, unitClass3, unitClass3] S {0, 1} := fun S hS => by
      obtain ⟨hS_all, hnv, ⟨R, hRne, hRin, hR1, hR2⟩⟩ := Finset.mem_filter.mp hS
      have hmin := hAll_min S hS_all
      have hdim := hAll_dim S hS_all
      have hdomZ : ∀ g : Polynomial BaseField, g ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) g ∉ S :=
        fun g hg hmem => hnv ⟨g, hg, by rwa [Polynomial.aeval_def, MvPolynomial.algebraMap_eq]⟩
      have hswY : mixedDeg3 ![J0Class, Y0Class, unitClass3, unitClass3] S {0, 1} =
          mixedDeg3 ![unitClass3, unitClass3, J0Class, Y0Class] S {2, 3} :=
        mixedDeg3_surf_indep hdim.1 chamber3_J0 chamber3_Y0 chamber3_unit chamber3_unit
          (by simp [leClass3, leCap3, addClass3, addCap3, unitClass3, unitCap3])
      have hswU : mixedDeg3 ![J0Class, UClass, unitClass3, unitClass3] S {0, 1} =
          mixedDeg3 ![unitClass3, unitClass3, J0Class, UClass] S {2, 3} :=
        mixedDeg3_surf_indep hdim.1 chamber3_J0 chamber3_U chamber3_unit chamber3_unit
          (by simp [leClass3, leCap3, addClass3, addCap3, unitClass3, unitCap3])
      have hguardS : mixedDeg3 ![unitClass3, unitClass3, J0Class, Y0Class] S {2, 3} < (p7000 : ℚ) := by
        rw [← hswY]
        have hle1 : mixedDeg3 ![J0Class, Y0Class, unitClass3, unitClass3] S {0, 1} ≤
            ∑ S' ∈ AlgYS, mixedDeg3 ![J0Class, Y0Class, unitClass3, unitClass3] S' {0, 1} :=
          Finset.single_le_sum (fun S' hS' => mixedDeg3_nonneg _ S' {0, 1} (by simpa using (hAll_dim S' (Finset.mem_filter.mp hS').1).1)) hS
        have hsym : I3 xbar y J0Class Y0Class = I3 xbar y Y0Class J0Class := by unfold I3 M3 M3Z cap3Z; ring
        have hle2 : I3 x y J0Class Y0Class ≤ I3 xbar y J0Class Y0Class := hI3_mono_x J0Class Y0Class chamber3_J0 chamber3_Y0
        have hltQ : (I3 xbar y J0Class Y0Class : ℚ) < (p7000 : ℚ) := by rw [hsym]; exact_mod_cast hg_Y0J0
        linarith [hle1, hsum1, (show (I3 x y J0Class Y0Class : ℚ) ≤ (I3 xbar y J0Class Y0Class : ℚ) by exact_mod_cast hle2)]
      rw [hswY, hswU]
      exact algY_surface_count M F (by omega) Dpole hres
        (coversCoords_of_unit (i := 0) (by simp [leClass3, leCap3]))
        (fun i => by fin_cases i <;> first | exact chamber3_unit | exact chamber3_J0 | exact chamber3_Y0)
        (by simp [leClass3, leCap3, addClass3, addCap3, unitClass3, unitCap3, J0Class]) rfl rfl
        (coversCoords_of_unit (i := 0) (by simp [leClass3, leCap3]))
        (fun i => by fin_cases i <;> first | exact chamber3_unit | exact chamber3_J0 | exact chamber3_U)
        (by simp [leClass3, leCap3, addClass3, addCap3, unitClass3, unitCap3, J0Class]) rfl rfl
        hmin.isPrime hdim.1 hdim.2 hdomZ hRne hRin hR1 hR2 hguardS
        ((Finset.filter_subset _ _).trans hsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    calc (Γ_algY.card : ℚ) ≤ ∑ S ∈ AlgYS, ((Γ_on S).card : ℚ) := hbi
      _ ≤ ∑ S ∈ AlgYS, (mixedDeg3 ![J0Class, Y0Class, unitClass3, unitClass3] S {0, 1} +
            (p7000 : ℚ) * mixedDeg3 ![J0Class, UClass, unitClass3, unitClass3] S {0, 1}) :=
          Finset.sum_le_sum hper
      _ = (∑ S ∈ AlgYS, mixedDeg3 ![J0Class, Y0Class, unitClass3, unitClass3] S {0, 1}) +
            (p7000 : ℚ) * ∑ S ∈ AlgYS, mixedDeg3 ![J0Class, UClass, unitClass3, unitClass3] S {0, 1} := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (I3 x y J0Class Y0Class : ℚ) + (p7000 : ℚ) * (I3 x y J0Class UClass : ℚ) :=
          add_le_add hsum1 (mul_le_mul_of_nonneg_left hsum2 (Nat.cast_nonneg _))
  have hprod_card : (Γ_prod.card : ℚ) ≤ (Cstat k : ℚ) * (I3 x y UClass (xbar.1, 0) : ℚ) := by
    have hbi : (Γ_prod.card : ℚ) ≤ ∑ S ∈ ProdS, ((Γ_on S).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsumP := sum_surfs_mixedDeg3_le_I3 (E1 := (xbar.1, 0)) hx hy chamber3_U hxbar hcov_xy hP1_irr hndvd hP1_cap hP2_cap ProdS
      (fun S hS => hAll_min S (Finset.mem_filter.mp hS).1)
    have hper : ∀ S ∈ ProdS, ((Γ_on S).card : ℚ) ≤
        (Cstat kM : ℚ) * mixedDeg3 ![UClass, (xbar.1, 0), unitClass3, unitClass3] S {0, 1} := fun S hS => by
      obtain ⟨hS_all, hnv, _, hpr⟩ := Finset.mem_filter.mp hS
      have hmin := hAll_min S hS_all
      have hdim := hAll_dim S hS_all
      have hz_nS : MvPolynomial.X 3 ∉ S := fun hm =>
        hnv ⟨Polynomial.X, Polynomial.X_ne_zero, by simpa using hm⟩
      have hsw : mixedDeg3 ![UClass, (xbar.1, 0), unitClass3, unitClass3] S {0, 1} =
          mixedDeg3 ![unitClass3, unitClass3, UClass, (xbar.1, 0)] S {2, 3} :=
        mixedDeg3_surf_indep hdim.1 chamber3_U hxbar chamber3_unit chamber3_unit
          (by simp [leClass3, leCap3, addClass3, addCap3, unitClass3, unitCap3])
      rw [hsw]
      exact product_1D_surface_count M F hlo hhi
        (coversCoords_of_unit (i := 0) (by simp [leClass3, leCap3]))
        (fun i => by fin_cases i <;> first | exact chamber3_unit | exact chamber3_U | exact hxbar)
        (by simp [leClass3, leCap3, addClass3, addCap3, unitClass3, unitCap3, UClass])
        hxbar hxbar_u hxbar_lt rfl rfl hmin.isPrime hdim.1 hdim.2 hz_nS hpr hP1_irr.ne_zero
        (hasCap3_mono hP1_cap hle_x) (hmin.le (Ideal.subset_span (by simp)))
        ((Finset.filter_subset _ _).trans hsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
    have hsum_nn : 0 ≤ ∑ S ∈ ProdS, mixedDeg3 ![UClass, (xbar.1, 0), unitClass3, unitClass3] S {0, 1} :=
      Finset.sum_nonneg fun S hS => mixedDeg3_nonneg _ S {0, 1} (by simpa using (hAll_dim S (Finset.mem_filter.mp hS).1).1)
    calc (Γ_prod.card : ℚ) ≤ ∑ S ∈ ProdS, ((Γ_on S).card : ℚ) := hbi
      _ ≤ ∑ S ∈ ProdS, (Cstat kM : ℚ) * mixedDeg3 ![UClass, (xbar.1, 0), unitClass3, unitClass3] S {0, 1} :=
          Finset.sum_le_sum hper
      _ = (Cstat kM : ℚ) * ∑ S ∈ ProdS, mixedDeg3 ![UClass, (xbar.1, 0), unitClass3, unitClass3] S {0, 1} := by
          rw [← Finset.mul_sum]
      _ ≤ (Cstat k : ℚ) * (I3 x y UClass (xbar.1, 0) : ℚ) :=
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
  -- Guards on EVERY `S ∈ Surfs`:
  have hS_guard : ∀ S ∈ Surfs,
      mixedDeg3 ![Y0Class, UClass, unitClass3, unitClass3] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg3 ![Z0Class, UClass, unitClass3, unitClass3] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg3 ![J0Class, UClass, unitClass3, unitClass3] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg3 ![Y0Class, R0, unitClass3, unitClass3] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg3 ![Y0Class, R1, unitClass3, unitClass3] S {0, 1} < (p7000 : ℚ) ∧
      mixedDeg3 ![UClass, A0, unitClass3, unitClass3] S {0, 1} < (p7000 : ℚ) := fun S hS => by
    have hSurf_min : ∀ S' ∈ Surfs, J12.IsMinimalPrime S' := fun S' hS' => hAll_min S' (Finset.mem_filter.mp hS').1
    have hle_I3 : ∀ E0 E1 : Class3, Chamber3 E0.1 → Chamber3 E1.1 →
        mixedDeg3 ![E0, E1, unitClass3, unitClass3] S {0, 1} ≤ (I3 xbar y E0 E1 : ℚ) := fun E0 E1 h0 h1 => by
      have hsingle : mixedDeg3 ![E0, E1, unitClass3, unitClass3] S {0, 1} ≤
          ∑ S' ∈ Surfs, mixedDeg3 ![E0, E1, unitClass3, unitClass3] S' {0, 1} :=
        Finset.single_le_sum (fun S' hS' => mixedDeg3_nonneg _ S' {0, 1}
          (by simpa using (hAll_dim S' (Finset.mem_filter.mp hS').1).1)) hS
      have hsum := sum_surfs_mixedDeg3_le_I3 hx hy h0 h1 hcov_xy hP1_irr hndvd hP1_cap hP2_cap Surfs hSurf_min
      have hmono : (I3 x y E0 E1 : ℚ) ≤ (I3 xbar y E0 E1 : ℚ) := by exact_mod_cast hI3_mono_x E0 E1 h0 h1
      linarith
    have hI_YU : I3 xbar y Y0Class UClass ≤ M3 xbar.1 y.1 J0Class.1 := by
      have h1 : I3 xbar y Y0Class UClass = M3 xbar.1 y.1 Y0Class.1 := by unfold I3 M3 M3Z cap3Z UClass Y0Class; ring
      rw [h1]; exact M3_mono_right hxbar hy ⟨le_rfl, Nat.zero_le _, Nat.zero_le _⟩
    have hI_ZU : I3 xbar y Z0Class UClass ≤ M3 xbar.1 y.1 J0Class.1 := by
      have h1 : I3 xbar y Z0Class UClass = M3 xbar.1 y.1 Z0Class.1 := by unfold I3 M3 M3Z cap3Z UClass Z0Class; ring
      rw [h1]; exact M3_mono_right hxbar hy ⟨le_rfl, le_rfl, Nat.zero_le _⟩
    have hI_JU : I3 xbar y J0Class UClass = M3 xbar.1 y.1 J0Class.1 := by unfold I3 M3 M3Z cap3Z UClass J0Class; ring
    have hI_YR0 : I3 xbar y Y0Class R0 = I3 xbar y R0 Y0Class := by unfold I3 M3 M3Z cap3Z; ring
    have hI_YR1 : I3 xbar y Y0Class R1 = I3 xbar y R1 Y0Class := by unfold I3 M3 M3Z cap3Z; ring
    have hI_UA0 : I3 xbar y UClass A0 = M3 xbar.1 y.1 C0 := by unfold I3 M3 M3Z cap3Z UClass A0; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hle_I3 Y0Class UClass chamber3_Y0 chamber3_U).trans_lt (by exact_mod_cast hI_YU.trans_lt hg_J0U)
    · exact (hle_I3 Z0Class UClass chamber3_Z0 chamber3_U).trans_lt (by exact_mod_cast hI_ZU.trans_lt hg_J0U)
    · exact (hle_I3 J0Class UClass chamber3_J0 chamber3_U).trans_lt (by rw [hI_JU]; exact_mod_cast hg_J0U)
    · exact (hle_I3 Y0Class R0 chamber3_Y0 hC0).trans_lt (by rw [hI_YR0]; exact_mod_cast hg_R0Y0)
    · exact (hle_I3 Y0Class R1 chamber3_Y0 hC1).trans_lt (by rw [hI_YR1]; exact_mod_cast hg_R1Y0)
    · exact (hle_I3 UClass A0 chamber3_U hC0).trans_lt (by rw [hI_UA0]; exact_mod_cast hg_C0)
  -- Helper: vanishing of `F_I` and `F_II` Hasse derivatives on shifts lying on `S`:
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
  -- Assign shifts in `Γ_res` to `Surfs_II` BEFORE `Surfs_I`:
  let Surfs_II := Surfs.filter fun S => ¬ IsTypeI H0' g0 S
  let Surfs_I := Surfs.filter fun S => IsTypeI H0' g0 S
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
  -- Step 4: Per-surface bound on EVERY `S ∈ Surfs`!
  let beta0 : ℚ := max (1 : ℚ) (((2 * B0 : ℚ) - 2) / (g0 : ℚ))
  let beta1 : ℚ := max (1 : ℚ) (((2 * B1 : ℚ) - 2) / (g1 : ℚ))
  let K : ℕ := Kcost0 k L0.1
  let surfRHS (S : Ideal Poly4) : ℚ :=
    mixedDeg3 ![J0Class, A0, unitClass3, unitClass3] S {0, 1} +
    mixedDeg3 ![UClass, A0, unitClass3, unitClass3] S {0, 1} +
    ((Dcl.2 : ℚ) * mixedDeg3 ![UClass, A0, unitClass3, unitClass3] S {0, 1} +
      ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * mixedDeg3 ![Y0Class, A0, unitClass3, unitClass3] S {0, 1} +
      ((Dcl.1.2.1 - Dcl.1.2.2 : ℕ) : ℚ) * mixedDeg3 ![Z0Class, A0, unitClass3, unitClass3] S {0, 1} +
      (Dcl.1.2.2 : ℚ) * mixedDeg3 ![J0Class, A0, unitClass3, unitClass3] S {0, 1}) / (r0 : ℚ) +
    (1 / 10000 : ℚ) * (
      ((N.1 - N.2.1 : ℕ) : ℚ) * (mixedDeg3 ![Y0Class, R1, unitClass3, unitClass3] S {0, 1} / (r1 : ℚ) +
        ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg3 ![Y0Class, UClass, unitClass3, unitClass3] S {0, 1}) +
      ((N.2.1 - N.2.2 : ℕ) : ℚ) * (mixedDeg3 ![Z0Class, R1, unitClass3, unitClass3] S {0, 1} / (r1 : ℚ) +
        ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg3 ![Z0Class, UClass, unitClass3, unitClass3] S {0, 1}) +
      (N.2.2 : ℚ) * (mixedDeg3 ![J0Class, R1, unitClass3, unitClass3] S {0, 1} / (r1 : ℚ) +
        ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg3 ![J0Class, UClass, unitClass3, unitClass3] S {0, 1})) +
    ((K : ℚ) / 10000) * (
      beta0 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg3 ![Y0Class, R0, unitClass3, unitClass3] S {0, 1} +
        ((L0.2.1 - L0.2.2 : ℕ) : ℚ) * mixedDeg3 ![Z0Class, R0, unitClass3, unitClass3] S {0, 1} +
        (L0.2.2 : ℚ) * mixedDeg3 ![J0Class, R0, unitClass3, unitClass3] S {0, 1}) +
      beta1 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg3 ![Y0Class, R1, unitClass3, unitClass3] S {0, 1} +
        ((L0.2.1 - L0.2.2 : ℕ) : ℚ) * mixedDeg3 ![Z0Class, R1, unitClass3, unitClass3] S {0, 1} +
        (L0.2.2 : ℚ) * mixedDeg3 ![J0Class, R1, unitClass3, unitClass3] S {0, 1}))
  have hper_surf : ∀ S ∈ Surfs, ((Γ_S_of S).card : ℚ) ≤ surfRHS S := by
    intro S hS
    have hRes := hSurfs_res S hS
    haveI : S.IsPrime := hRes.isPrime
    obtain ⟨hgYU, hgZU, hgJU, hgYR0, hgYR1, hgUA0⟩ := hS_guard S hS
    let F0_S : Poly5 := if IsTypeI H0' g0 S then F0_I else F0_II
    let F1_S : Poly5 := if IsTypeI H1' g1 S then F1_I else F1_II
    have hF0_deg : F0_S.natDegree ≤ B0 := by dsimp only [F0_S]; split_ifs <;> assumption
    have hF0_cap : ∀ j, HasCap3 R0 (F0_S.coeff j) := fun j => by
      dsimp only [F0_S]; split_ifs
      · exact hF0I_cap j
      · exact hasCap3_mono (hF0II_cap j) (leClass3_mk le_rfl le_rfl le_rfl (Nat.zero_le _))
    have hF0_nz : ∃ j, F0_S.coeff j ∉ S := by
      dsimp only [F0_S]; split_ifs with hI
      · exact hF0I_I S hS hI
      · exact hF0II_II S hS hI
    have hF0_prop : specFrob F0_S ∉ S := surface_proper_cut hRes hC0 hF0_nz hF0_cap hgYU hgYR0
    have hF1_deg : F1_S.natDegree ≤ B1 := by dsimp only [F1_S]; split_ifs <;> assumption
    have hF1_cap : ∀ j, HasCap3 R1 (F1_S.coeff j) := fun j => by
      dsimp only [F1_S]; split_ifs
      · exact hF1I_cap j
      · exact hasCap3_mono (hF1II_cap j) (leClass3_mk le_rfl le_rfl le_rfl (Nat.zero_le _))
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
    -- Decompose minimal primes of `S ⊔ Ideal.span {specFrob F0_S}` with at least one shift in `Γ_S_of S`!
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
    have hA0_cap : HasCap3 A0 (specFrob F0_S) := by
      have h := hasCap3_specFrob hF0_deg hF0_cap
      exact hasCap3_mono h (by
        simp only [A0, R0, addClass3, addCap3, scaleClass3, scaleCap3, UClass, leClass3, leCap3, mul_zero, add_zero, mul_one]
        exact ⟨⟨le_rfl, le_rfl, le_rfl⟩, by rw [Nat.mul_add, mul_one, Nat.add_comm]⟩)
    have hA0_div : ∀ (gen : Class3) (hgen : Chamber3 gen.1) (Sub : Finset (Ideal Poly4)),
        Sub ⊆ AllC → ∑ C ∈ Sub, curveDeg C gen ≤ mixedDeg3 ![gen, A0, unitClass3, unitClass3] S {0, 1} := fun gen hgen Sub hSub => by
      let cs : Fin 4 → Class3 := ![gen, A0, unitClass3, unitClass3]
      have hcov_c : CoversCoords cs := coversCoords_of_unit (i := 2) (by simp [cs, leClass3, leCap3])
      have hch_c : ∀ i, Chamber3 (cs i).1 := fun i => by
        fin_cases i <;> first | exact hgen | exact hC0 | exact chamber3_unit
      have hdiv := divisorBound_poly4 hcov_c S {0} 1 hRes.isPrime (by decide) (by simpa using hRes.dim2)
        (specFrob F0_S) (by simpa [cs] using hA0_cap) hF0_prop Sub id (fun _ => 1) (Set.injOn_id _)
        (fun C hC => ⟨hAllC_min C (hSub hC), one_le_lengthAt4 (hAllC_min C (hSub hC))⟩)
      have hsum_eq : ∑ C ∈ Sub, ((1 : ℕ) : ℚ) * mixedDeg3 cs C {0} = ∑ C ∈ Sub, curveDeg C gen := by
        refine Finset.sum_congr rfl fun C hC => ?_
        rw [Nat.cast_one, one_mul]
        exact mixedDeg3_curve_eq_curveDeg (hAllC_dim C (hSub hC)).1 hch_c
          (by simp [cs, leClass3, leCap3, addClass3, addCap3, unitClass3, unitCap3])
      dsimp only [id] at hdiv
      rw [hsum_eq] at hdiv
      simpa [cs, show insert (1 : Fin 4) ({0} : Finset (Fin 4)) = {0, 1} by decide] using hdiv
    -- Count `VertC`:
    have hVertC_le : ∑ C ∈ VertC, ((Γ_onC C).card : ℚ) ≤ mixedDeg3 ![J0Class, A0, unitClass3, unitClass3] S {0, 1} := by
      refine (Finset.sum_le_sum fun C hC => ?_).trans (hA0_div J0Class chamber3_J0 VertC (Finset.filter_subset _ _))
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
      exact le_trans (by exact_mod_cast hcard1) (one_le_curveDeg_J0_of_vertical hmin.isPrime hdim.1 hdim.2 hon0 hlin)
    -- Count `ConstYC`:
    have hConstYC_le : ∑ C ∈ ConstYC, ((Γ_onC C).card : ℚ) ≤ mixedDeg3 ![UClass, A0, unitClass3, unitClass3] S {0, 1} := by
      refine (Finset.sum_le_sum fun C hC => ?_).trans (hA0_div UClass chamber3_U ConstYC (Finset.filter_subset _ _))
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
      exact le_trans (by exact_mod_cast hcard1) (one_le_curveDeg_U_of_domZ hmin.isPrime hdim.1 hon0 hdom)
    -- Verify `Curves` hypotheses for `exists_four_slice_data` AND `IsolatedCurve22J`:
    have hCurves_props : ∀ C ∈ Curves, C.IsPrime ∧ S ≤ C ∧ DimLE4 C 1 ∧
        (∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 3) q ∉ C) ∧
        (∀ q : Polynomial BaseField, q ≠ 0 → Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) q ∉ C) ∧
        curveDeg C UClass < (p7000 : ℚ) := fun C hC => by
      obtain ⟨hC_all, hCnv, hCnY⟩ := Finset.mem_filter.mp hC
      have hmin := hAllC_min C hC_all
      have hdim := hAllC_dim C hC_all
      have hdegU : curveDeg C UClass < (p7000 : ℚ) := by
        have h1 := hA0_div UClass chamber3_U {C} (Finset.singleton_subset_iff.mpr hC_all)
        rw [Finset.sum_singleton] at h1
        exact h1.trans_lt hgUA0
      exact ⟨hmin.isPrime, le_trans le_sup_left hmin.le, hdim.1,
        fun q hq hm => hCnv ⟨q, hq, by rwa [Polynomial.aeval_def, MvPolynomial.algebraMap_eq]⟩,
        fun q hq hm => hCnY ⟨q, hq, by rwa [Polynomial.aeval_def, MvPolynomial.algebraMap_eq]⟩,
        hdegU⟩
    -- Prove `IsolatedCurve22J kM L0 C` for EVERY `C ∈ Curves` (Type II before Type I!):
    have hCurves_22J : ∀ C ∈ Curves, IsolatedCurve22J kM L0 C := fun C hC => by
      obtain ⟨hC_all, hCnv, hCnY⟩ := Finset.mem_filter.mp hC
      obtain ⟨hCP, hSC, hdimC, _, _, hdegU⟩ := hCurves_props C hC
      obtain ⟨γ0, hγ0⟩ := (Finset.mem_filter.mp hC_all).2
      have hγ0_S : γ0 ∈ Γ_S_of S := (Finset.mem_filter.mp hγ0).1
      have hγ0_C : C ≤ pointKer4 (jetPoint M F γ0) := (Finset.mem_filter.mp hγ0).2
      have hdomZ : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 3) f ∉ C :=
        fun f hf hm => hCnv ⟨f, hf, hm⟩
      have hdomY : ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X 0) f ∉ C :=
        fun f hf hm => hCnY ⟨f, hf, hm⟩
      have heps_kM : 8 * kM * L0.1 < p7000 :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)) heps_k
      -- Choose the third isolating polynomial `P3`: `specFrob F0_I` for Type I, `specFrob F0_comb` for Type II!
      let P3 : Poly4 := if IsTypeI H0' g0 S then specFrob F0_I else specFrob F0_comb
      have hP3_cap : HasCap3 A0 P3 := by
        dsimp only [P3]; split_ifs
        · exact hasCap3_mono (hasCap3_specFrob hF0I_deg hF0I_cap) (by
            simp only [A0, addClass3, addCap3, scaleClass3, scaleCap3, UClass, leClass3, leCap3, mul_zero, add_zero, mul_one]
            exact ⟨⟨le_rfl, le_rfl, le_rfl⟩, by rw [Nat.mul_add, mul_one, Nat.add_comm]⟩)
        · exact hasCap3_mono (hasCap3_specFrob hF0comb_deg hF0comb_cap) (by
            simp only [A0, addClass3, addCap3, scaleClass3, scaleCap3, UClass, leClass3, leCap3, mul_zero, add_zero, mul_one]
            exact ⟨⟨le_rfl, le_rfl, le_rfl⟩, by rw [Nat.mul_add, mul_one, Nat.add_comm]⟩)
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
            obtain ⟨hgYU0, _, _, hgYR00, _, _⟩ := hS_guard S0 hS0_Surfs
            dsimp only [P3]; split_ifs with hI
            · -- `S` is Type I, so `γ0 ∉ Γ_II_all` -> `S0` is ALSO Type I!
              have hS0_I : IsTypeI H0' g0 S0 := by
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
      exact isolatedCurve22J_of_minimalPrime hL0_ch (hL0_u.trans (hL0_ch.1.trans hL0_ch.2)) heps_kM hCP hdimC hdomZ hdomY hdegU
        hxbar hy hC0 hsum_d hsum_t hsum_u (hasCap3_mono hP1_cap hle_x) hP2_cap hP3_cap hmin3
    -- Construct `FourSliceData S Curves` and partition `Curves` into the 5 disjoint groups!
    obtain ⟨data⟩ := exists_four_slice_data hRes hgYU hgZU hgJU Curves hCurves_props
    let G1 := Curves.filter fun C => if h : C ∈ Curves then ¬ CurveFull data F0_S g0 C h else False
    let G2 := Curves.filter fun C => if h : C ∈ Curves then CurveFull data F0_S g0 C h ∧ ¬ CurveGood data F0_S g0 C h else False
    let G3 := Curves.filter fun C => if h : C ∈ Curves then CurveFull data F0_S g0 C h ∧ CurveGood data F0_S g0 C h ∧ ¬ CurveFull data F1_S g1 C h else False
    let G4 := Curves.filter fun C => if h : C ∈ Curves then CurveFull data F0_S g0 C h ∧ CurveGood data F0_S g0 C h ∧ CurveFull data F1_S g1 C h ∧ ¬ CurveGood data F1_S g1 C h else False
    let G5 := Curves.filter fun C => if h : C ∈ Curves then CurveFull data F0_S g0 C h ∧ CurveGood data F0_S g0 C h ∧ CurveFull data F1_S g1 C h ∧ CurveGood data F1_S g1 C h else False
    have hCurves_part : ∑ C ∈ Curves, ((Γ_onC C).card : ℚ) ≤
        ∑ C ∈ G1, ((Γ_onC C).card : ℚ) + ∑ C ∈ G2, ((Γ_onC C).card : ℚ) +
        ∑ C ∈ G3, ((Γ_onC C).card : ℚ) + ∑ C ∈ G4, ((Γ_onC C).card : ℚ) +
        ∑ C ∈ G5, ((Γ_onC C).card : ℚ) := by
      have hsub_u : Curves ⊆ G1 ∪ G2 ∪ G3 ∪ G4 ∪ G5 := fun C hC => by
        by_cases hf0 : CurveFull data F0_S g0 C hC
        · by_cases hg0' : CurveGood data F0_S g0 C hC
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
      have u1 := hunion_le (G1 ∪ G2 ∪ G3 ∪ G4) G5
      have u2 := hunion_le (G1 ∪ G2 ∪ G3) G4
      have u3 := hunion_le (G1 ∪ G2) G3
      have u4 := hunion_le G1 G2
      linarith
    -- Per-curve bounds on each of the 5 groups!
    have h22J_C : ∀ C ∈ Curves, ((Γ_onC C).card : ℚ) ≤ ((K : ℚ) / 10000) * curveDeg C (L0, 0) := fun C hC => by
      have h1 := h22J M F hlo hhi L0 C (hCurves_22J C hC) (Γ_onC C)
        ((Finset.filter_subset _ _).trans (hΓS_sub_pair.trans hsub))
        (fun γ hγ f hf => RingHom.mem_ker.mp ((Finset.mem_filter.mp hγ).2 hf))
      rw [deg3Cap_eq_curveDeg (hCurves_props C hC).2.2.1 hL0_ch] at h1
      have hdeg_nn : 0 ≤ curveDeg C (L0, 0) := mixedDeg3_nonneg _ C {0} (by simpa using (hCurves_props C hC).2.2.1)
      have hK_Q : (Kcost0 kM L0.1 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK_le
      have h1' : (10000 : ℚ) * ((Γ_onC C).card : ℚ) ≤ (K : ℚ) * curveDeg C (L0, 0) := by
        have hcast : ((10000 * (Γ_onC C).card : ℕ) : ℚ) = (10000 : ℚ) * ((Γ_onC C).card : ℚ) := by push_cast; ring
        rw [← hcast]; exact h1.trans (mul_le_mul_of_nonneg_right hK_Q hdeg_nn)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℚ) < 10000), mul_comm]
      exact h1'
    have hG1_le : ∑ C ∈ G1, ((Γ_onC C).card : ℚ) ≤ (1 / (r0 : ℚ)) * ∑ C ∈ G1, curveDeg C Dcl := by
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
      have ha1_eq : addClass3 R0 (scaleClass3 ((B0 - 1) * p7000) UClass) = a1 := by
        simp [R0, a1, addClass3, addCap3, scaleClass3, scaleCap3, UClass]
      rw [ha1_eq] at hnf
      have hr0_a1 : leClass3 (scaleClass3 r0 a1) Dcl := by
        change leClass3 (scaleClass3 r0 a1) (maxClass3 (scaleClass3 r0 a1) A1)
        exact leClass3_max_left (scaleClass3 r0 a1) A1
      have hsc := curveDeg_mono hprops.2.2.1 (chamber3_scale hC0 r0) hDcl_ch hr0_a1
      rw [curveDeg_scale hprops.2.2.1 hC0 r0] at hsc
      have hr0_pos : (0 : ℚ) < (r0 : ℚ) := by positivity
      have hdiv : curveDeg C a1 ≤ (1 / (r0 : ℚ)) * curveDeg C Dcl := by
        rw [one_div_mul_eq_div, le_div_iff₀ hr0_pos, mul_comm]; exact hsc
      exact hnf.trans hdiv
    have hG3_le : ∑ C ∈ G3, ((Γ_onC C).card : ℚ) ≤ ∑ C ∈ G3, curveDeg C Dcl := by
      refine Finset.sum_le_sum fun C hC => ?_
      obtain ⟨hC_in, hcond⟩ := Finset.mem_filter.mp hC
      rw [dif_pos hC_in] at hcond
      have hprops := hCurves_props C hC_in
      have hnf := curve_nonfull_count M F data hC_in hprops.1 hprops.2.2.1 hC1 hF1_deg hF1_cap hcond.2.2
        (jetPoint_injOn M F) ((Finset.filter_subset _ _).trans (hΓS_sub_pair.trans hsub))
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        (fun r hr γ hγ => hΓS_vanF1 r hr γ (Finset.mem_filter.mp hγ).1)
      have hA1_eq : addClass3 R1 (scaleClass3 (B1 * p7000) UClass) = A1 := by
        simp only [R1, A1, addClass3, addCap3, scaleClass3, scaleCap3, UClass, mul_zero, add_zero, mul_one]
        exact Prod.ext rfl (by rw [Nat.mul_add, mul_one, Nat.add_comm])
      have ha1'_le : leClass3 (addClass3 R1 (scaleClass3 ((B1 - 1) * p7000) UClass)) A1 := by
        simp only [R1, A1, addClass3, addCap3, scaleClass3, scaleCap3, UClass, leClass3, leCap3, mul_zero, add_zero, mul_one]
        refine ⟨⟨le_rfl, le_rfl, le_rfl⟩, ?_⟩
        have hsub1 : (B1 - 1) * p7000 ≤ B1 * p7000 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        rw [Nat.mul_add, mul_one, Nat.add_comm]
        exact Nat.add_le_add_right hsub1 B1
      have hleA1 : ((Γ_onC C).card : ℚ) ≤ curveDeg C A1 := by
        by_cases hm : specFrob F1_S ∈ C
        · exact (hnf.2 hm).trans (curveDeg_mono hprops.2.2.1 (chamber3_add hC1 (chamber3_scale chamber3_U _)) hC1 ha1'_le)
        · rw [hA1_eq] at hnf; exact hnf.1 hm
      exact hleA1.trans (curveDeg_mono hprops.2.2.1 hC1 hDcl_ch (by
        change leClass3 A1 (maxClass3 (scaleClass3 r0 a1) A1)
        exact leClass3_max_right (scaleClass3 r0 a1) A1))
    have hG5_le : ∑ C ∈ G5, ((Γ_onC C).card : ℚ) ≤
        ∑ C ∈ G5, curveDeg C Dcl + (1 / 10000 : ℚ) * ∑ C ∈ G5, curveDeg C (N, 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun C hC => ?_
      have hC_in := (Finset.mem_filter.mp hC).1
      exact (h22J_C C hC_in).trans (curveDeg_envelope_26C (hCurves_props C hC_in).2.2.1 hL0_ch hC0 hC1)
    -- Combine `G1` + `r0 * (G3 ∪ G5)` via `surface_cycle_mult_gen` on all 4 generators!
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
    have hmult_Dcl : (1 / (r0 : ℚ)) * ∑ C ∈ G1, curveDeg C Dcl +
        ∑ C ∈ G3, curveDeg C Dcl + ∑ C ∈ G5, curveDeg C Dcl ≤
        ((Dcl.2 : ℚ) * mixedDeg3 ![UClass, A0, unitClass3, unitClass3] S {0, 1} +
          ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * mixedDeg3 ![Y0Class, A0, unitClass3, unitClass3] S {0, 1} +
          ((Dcl.1.2.1 - Dcl.1.2.2 : ℕ) : ℚ) * mixedDeg3 ![Z0Class, A0, unitClass3, unitClass3] S {0, 1} +
          (Dcl.1.2.2 : ℚ) * mixedDeg3 ![J0Class, A0, unitClass3, unitClass3] S {0, 1}) / (r0 : ℚ) := by
      have hgen_m : ∀ idx : Fin 4,
          ∑ C ∈ G1, curveDeg C (data.gen idx) + (r0 : ℚ) * (∑ C ∈ G3 ∪ G5, curveDeg C (data.gen idx)) ≤
            mixedDeg3 ![data.gen idx, A0, unitClass3, unitClass3] S {0, 1} := fun idx => by
        have h := surface_cycle_mult_gen hRes data idx hC0 hF0_deg hF0_cap hF0_prop
          (Finset.filter_subset _ _) (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          hG1_G35_disj
          (fun C hC => (hAllC_min C (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1).le (Ideal.mem_sup_right (Ideal.subset_span rfl)))
          (fun C hC => by
            have hC_in : C ∈ Curves := (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) hC
            rcases Finset.mem_union.mp hC with h3 | h5
            · have h' := (Finset.mem_filter.mp h3).2; rw [dif_pos hC_in] at h'; exact h'.2.1
            · have h' := (Finset.mem_filter.mp h5).2; rw [dif_pos hC_in] at h'; exact h'.2.1)
        have hA0_eq : addClass3 R0 (scaleClass3 (B0 * p7000) UClass) = A0 := by
          simp only [R0, A0, addClass3, addCap3, scaleClass3, scaleCap3, UClass, mul_zero, add_zero, mul_one]
          exact Prod.ext rfl (by rw [Nat.mul_add, mul_one, Nat.add_comm])
        rw [hA0_eq] at h
        exact h
      have h0 := hgen_m 0; have h1 := hgen_m 1; have h2 := hgen_m 2; have h3 := hgen_m 3
      simp only [data.gen_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
      have hdecomp_sum : ∀ Sub : Finset (Ideal Poly4), Sub ⊆ Curves →
          ∑ C ∈ Sub, curveDeg C Dcl =
            (Dcl.2 : ℚ) * ∑ C ∈ Sub, curveDeg C UClass +
            ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ Sub, curveDeg C Y0Class +
            ((Dcl.1.2.1 - Dcl.1.2.2 : ℕ) : ℚ) * ∑ C ∈ Sub, curveDeg C Z0Class +
            (Dcl.1.2.2 : ℚ) * ∑ C ∈ Sub, curveDeg C J0Class := fun Sub hSub => by
        rw [Finset.sum_congr rfl fun C hC => curveDeg_decomp (hCurves_props C (hSub hC)).2.2.1 hDcl_ch]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hdecomp_sum G1 (Finset.filter_subset _ _), hdecomp_sum G3 (Finset.filter_subset _ _),
        hdecomp_sum G5 (Finset.filter_subset _ _)]
      have hunion_gen : ∀ g : Class3, ∑ C ∈ G3 ∪ G5, curveDeg C g =
          ∑ C ∈ G3, curveDeg C g + ∑ C ∈ G5, curveDeg C g := fun g => Finset.sum_union hG3_G5_disj
      rw [hunion_gen UClass] at h0; rw [hunion_gen Y0Class] at h1
      rw [hunion_gen Z0Class] at h2; rw [hunion_gen J0Class] at h3
      have hr0_pos : (0 : ℚ) < (r0 : ℚ) := by positivity
      rw [le_div_iff₀ hr0_pos]
      have hd1 : (0 : ℚ) ≤ (Dcl.2 : ℚ) := Nat.cast_nonneg _
      have hd2 : (0 : ℚ) ≤ ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) := Nat.cast_nonneg _
      have hd3 : (0 : ℚ) ≤ ((Dcl.1.2.1 - Dcl.1.2.2 : ℕ) : ℚ) := Nat.cast_nonneg _
      have hd4 : (0 : ℚ) ≤ (Dcl.1.2.2 : ℚ) := Nat.cast_nonneg _
      have hr0_cancel : (1 / (r0 : ℚ)) * (r0 : ℚ) = 1 := one_div_mul_cancel hr0_pos.ne'
      have hcomb := add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h0 hd1) (mul_le_mul_of_nonneg_left h1 hd2))
        (mul_le_mul_of_nonneg_left h2 hd3)) (mul_le_mul_of_nonneg_left h3 hd4)
      have hlin_lhs : ((1 / (r0 : ℚ)) * ((Dcl.2 : ℚ) * ∑ C ∈ G1, curveDeg C UClass +
            ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G1, curveDeg C Y0Class +
            ((Dcl.1.2.1 - Dcl.1.2.2 : ℕ) : ℚ) * ∑ C ∈ G1, curveDeg C Z0Class +
            (Dcl.1.2.2 : ℚ) * ∑ C ∈ G1, curveDeg C J0Class) +
          ((Dcl.2 : ℚ) * ∑ C ∈ G3, curveDeg C UClass +
            ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G3, curveDeg C Y0Class +
            ((Dcl.1.2.1 - Dcl.1.2.2 : ℕ) : ℚ) * ∑ C ∈ G3, curveDeg C Z0Class +
            (Dcl.1.2.2 : ℚ) * ∑ C ∈ G3, curveDeg C J0Class) +
          ((Dcl.2 : ℚ) * ∑ C ∈ G5, curveDeg C UClass +
            ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ C ∈ G5, curveDeg C Y0Class +
            ((Dcl.1.2.1 - Dcl.1.2.2 : ℕ) : ℚ) * ∑ C ∈ G5, curveDeg C Z0Class +
            (Dcl.1.2.2 : ℚ) * ∑ C ∈ G5, curveDeg C J0Class)) * (r0 : ℚ) =
          (Dcl.2 : ℚ) * (∑ C ∈ G1, curveDeg C UClass + (r0 : ℚ) * (∑ C ∈ G3, curveDeg C UClass + ∑ C ∈ G5, curveDeg C UClass)) +
          ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * (∑ C ∈ G1, curveDeg C Y0Class + (r0 : ℚ) * (∑ C ∈ G3, curveDeg C Y0Class + ∑ C ∈ G5, curveDeg C Y0Class)) +
          ((Dcl.1.2.1 - Dcl.1.2.2 : ℕ) : ℚ) * (∑ C ∈ G1, curveDeg C Z0Class + (r0 : ℚ) * (∑ C ∈ G3, curveDeg C Z0Class + ∑ C ∈ G5, curveDeg C Z0Class)) +
          (Dcl.1.2.2 : ℚ) * (∑ C ∈ G1, curveDeg C J0Class + (r0 : ℚ) * (∑ C ∈ G3, curveDeg C J0Class + ∑ C ∈ G5, curveDeg C J0Class)) := by
        field_simp [hr0_pos.ne']; ring
      rw [hlin_lhs]; exact hcomb
    -- Bound `G5` against `(N, 0)` via `surface_26F_good_gen` on generators `Y0, Z0, J0`:
    have hG5_N_le : ∑ C ∈ G5, curveDeg C (N, 0) ≤
        ((N.1 - N.2.1 : ℕ) : ℚ) * (mixedDeg3 ![Y0Class, R1, unitClass3, unitClass3] S {0, 1} / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg3 ![Y0Class, UClass, unitClass3, unitClass3] S {0, 1}) +
        ((N.2.1 - N.2.2 : ℕ) : ℚ) * (mixedDeg3 ![Z0Class, R1, unitClass3, unitClass3] S {0, 1} / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg3 ![Z0Class, UClass, unitClass3, unitClass3] S {0, 1}) +
        (N.2.2 : ℚ) * (mixedDeg3 ![J0Class, R1, unitClass3, unitClass3] S {0, 1} / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg3 ![J0Class, UClass, unitClass3, unitClass3] S {0, 1}) := by
      have hgen_f : ∀ idx : Fin 4,
          ∑ C ∈ G5, curveDeg C (data.gen idx) ≤
            mixedDeg3 ![data.gen idx, R1, unitClass3, unitClass3] S {0, 1} / (r1 : ℚ) +
              ((B1 / r1 * p7000 : ℕ) : ℚ) * mixedDeg3 ![data.gen idx, UClass, unitClass3, unitClass3] S {0, 1} := fun idx =>
        surface_26F_good_gen hRes data idx hC1 hF1_nz hF1_deg hF1_cap hF1_prop (Finset.filter_subset _ _)
          (fun C hC => by
            have hC_in := (Finset.mem_filter.mp hC).1
            have h' := (Finset.mem_filter.mp hC).2; rw [dif_pos hC_in] at h'; exact h'.2.2.2)
      have h1 := hgen_f 1; have h2 := hgen_f 2; have h3 := hgen_f 3
      simp only [data.gen_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
      rw [Finset.sum_congr rfl fun C hC => curveDeg_decomp (hCurves_props C (Finset.mem_filter.mp hC).1).2.2.1 hN_ch]
      simp only [Nat.cast_zero, zero_mul, zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))) (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    -- Bound `G2` and `G4` via `h22J_C` + `surface_25V_exc_gen`:
    have hG2_le : ∑ C ∈ G2, ((Γ_onC C).card : ℚ) ≤
        ((K : ℚ) / 10000) * (beta0 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg3 ![Y0Class, R0, unitClass3, unitClass3] S {0, 1} +
          ((L0.2.1 - L0.2.2 : ℕ) : ℚ) * mixedDeg3 ![Z0Class, R0, unitClass3, unitClass3] S {0, 1} +
          (L0.2.2 : ℚ) * mixedDeg3 ![J0Class, R0, unitClass3, unitClass3] S {0, 1})) := by
      have hstep1 : ∑ C ∈ G2, ((Γ_onC C).card : ℚ) ≤ ((K : ℚ) / 10000) * ∑ C ∈ G2, curveDeg C (L0, 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun C hC => h22J_C C (Finset.mem_filter.mp hC).1
      refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hgen_e : ∀ idx : Fin 4,
          ∑ C ∈ G2, curveDeg C (data.gen idx) ≤
            beta0 * mixedDeg3 ![data.gen idx, R0, unitClass3, unitClass3] S {0, 1} := fun idx =>
        surface_25V_exc_gen hRes data idx hC0 hB0_lt hg0 hF0_nz hF0_deg hF0_cap (Finset.filter_subset _ _)
          (fun C hC => by
            have hC_in := (Finset.mem_filter.mp hC).1
            have h' := (Finset.mem_filter.mp hC).2; rw [dif_pos hC_in] at h'; exact h')
      have h1 := hgen_e 1; have h2 := hgen_e 2; have h3 := hgen_e 3
      simp only [data.gen_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
      rw [Finset.sum_congr rfl fun C hC => curveDeg_decomp (hCurves_props C (Finset.mem_filter.mp hC).1).2.2.1 hL0_ch]
      simp only [Nat.cast_zero, zero_mul, zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsum := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (L0.1 - L0.2.1)))
        (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (L0.2.1 - L0.2.2)))) (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg L0.2.2))
      exact hsum.trans_eq (by ring)
    have hG4_le : ∑ C ∈ G4, ((Γ_onC C).card : ℚ) ≤
        ((K : ℚ) / 10000) * (beta1 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg3 ![Y0Class, R1, unitClass3, unitClass3] S {0, 1} +
          ((L0.2.1 - L0.2.2 : ℕ) : ℚ) * mixedDeg3 ![Z0Class, R1, unitClass3, unitClass3] S {0, 1} +
          (L0.2.2 : ℚ) * mixedDeg3 ![J0Class, R1, unitClass3, unitClass3] S {0, 1})) := by
      have hstep1 : ∑ C ∈ G4, ((Γ_onC C).card : ℚ) ≤ ((K : ℚ) / 10000) * ∑ C ∈ G4, curveDeg C (L0, 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun C hC => h22J_C C (Finset.mem_filter.mp hC).1
      refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hgen_e : ∀ idx : Fin 4,
          ∑ C ∈ G4, curveDeg C (data.gen idx) ≤
            beta1 * mixedDeg3 ![data.gen idx, R1, unitClass3, unitClass3] S {0, 1} := fun idx =>
        surface_25V_exc_gen hRes data idx hC1 hB1_lt hg1 hF1_nz hF1_deg hF1_cap (Finset.filter_subset _ _)
          (fun C hC => by
            have hC_in := (Finset.mem_filter.mp hC).1
            have h' := (Finset.mem_filter.mp hC).2; rw [dif_pos hC_in] at h'; exact h'.2.2)
      have h1 := hgen_e 1; have h2 := hgen_e 2; have h3 := hgen_e 3
      simp only [data.gen_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
      rw [Finset.sum_congr rfl fun C hC => curveDeg_decomp (hCurves_props C (Finset.mem_filter.mp hC).1).2.2.1 hL0_ch]
      simp only [Nat.cast_zero, zero_mul, zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsum := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (L0.1 - L0.2.1)))
        (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (L0.2.1 - L0.2.2)))) (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg L0.2.2))
      exact hsum.trans_eq (by ring)
    -- Assemble all curves on `S` (`VertC`, `ConstYC`, `G1..G5`):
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
        ((K : ℚ) / 10000) * (beta0 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg3 ![Y0Class, R0, unitClass3, unitClass3] S {0, 1} +
          ((L0.2.1 - L0.2.2 : ℕ) : ℚ) * mixedDeg3 ![Z0Class, R0, unitClass3, unitClass3] S {0, 1} +
          (L0.2.2 : ℚ) * mixedDeg3 ![J0Class, R0, unitClass3, unitClass3] S {0, 1}) +
          beta1 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * mixedDeg3 ![Y0Class, R1, unitClass3, unitClass3] S {0, 1} +
          ((L0.2.1 - L0.2.2 : ℕ) : ℚ) * mixedDeg3 ![Z0Class, R1, unitClass3, unitClass3] S {0, 1} +
          (L0.2.2 : ℚ) * mixedDeg3 ![J0Class, R1, unitClass3, unitClass3] S {0, 1})) := by
      rw [mul_add]; exact add_le_add hG2_le hG4_le
    dsimp only [surfRHS]
    linarith [hAllC_part, hVertC_le, hConstYC_le, hCurves_part, hG1_le, hG3_le, hG5_le, hmult_Dcl,
      hG5_N_scaled, hG24]
  -- Step 5: Sum `surfRHS S` over `S ∈ Surfs`, recombine into `pairCostQ`, and apply `pairCostQ_le_ratesNat`!
  have hSurf_min : ∀ S ∈ Surfs, J12.IsMinimalPrime S := fun S hS => hAll_min S (Finset.mem_filter.mp hS).1
  have hsum_I3 : ∀ E0 E1 : Class3, Chamber3 E0.1 → Chamber3 E1.1 →
      ∑ S ∈ Surfs, mixedDeg3 ![E0, E1, unitClass3, unitClass3] S {0, 1} ≤ (I3 x y E0 E1 : ℚ) := fun E0 E1 h0 h1 =>
    sum_surfs_mixedDeg3_le_I3 hx hy h0 h1 hcov_xy hP1_irr hndvd hP1_cap hP2_cap Surfs hSurf_min
  have hres_card : (Γ_res.card : ℚ) ≤
      (I3 x y J0Class A0 : ℚ) + (I3 x y UClass A0 : ℚ) +
      (I3 x y Dcl A0 : ℚ) / (r0 : ℚ) +
      (I3 x y (N, 0) A1hat : ℚ) / ((r1 * 10000 : ℕ) : ℚ) +
      ((K : ℚ) / 10000) * (beta0 * (I3 x y (L0, 0) R0 : ℚ) + beta1 * (I3 x y (L0, 0) R1 : ℚ)) := by
    have hbi : (Γ_res.card : ℚ) ≤ ∑ S ∈ Surfs, ((Γ_S_of S).card : ℚ) := by
      exact_mod_cast (Finset.card_le_card hres_cov).trans Finset.card_biUnion_le
    have hsum_s : ∑ S ∈ Surfs, ((Γ_S_of S).card : ℚ) ≤ ∑ S ∈ Surfs, surfRHS S :=
      Finset.sum_le_sum hper_surf
    refine (hbi.trans hsum_s).trans ?_
    dsimp only [surfRHS]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    have s_JA0 := hsum_I3 J0Class A0 chamber3_J0 hC0
    have s_UA0 := hsum_I3 UClass A0 chamber3_U hC0
    have s_YA0 := hsum_I3 Y0Class A0 chamber3_Y0 hC0
    have s_ZA0 := hsum_I3 Z0Class A0 chamber3_Z0 hC0
    have s_YR1 := hsum_I3 Y0Class R1 chamber3_Y0 hC1
    have s_ZR1 := hsum_I3 Z0Class R1 chamber3_Z0 hC1
    have s_JR1 := hsum_I3 J0Class R1 chamber3_J0 hC1
    have s_YU := hsum_I3 Y0Class UClass chamber3_Y0 chamber3_U
    have s_ZU := hsum_I3 Z0Class UClass chamber3_Z0 chamber3_U
    have s_JU := hsum_I3 J0Class UClass chamber3_J0 chamber3_U
    have s_YR0 := hsum_I3 Y0Class R0 chamber3_Y0 hC0
    have s_ZR0 := hsum_I3 Z0Class R0 chamber3_Z0 hC0
    have s_JR0 := hsum_I3 J0Class R0 chamber3_J0 hC0
    have hD_dec := I3_decomp_slot2 x y Dcl A0 hDcl_ch
    have hN_dec := I3_decomp_slot2 x y (N, 0) A1hat hN_ch
    have hL0_R0 := I3_decomp_slot2 x y (L0, 0) R0 hL0_ch
    have hL0_R1 := I3_decomp_slot2 x y (L0, 0) R1 hL0_ch
    have hA1Y := I3_A1hat_decomp x y Y0Class C1 B1 g1
    have hA1Z := I3_A1hat_decomp x y Z0Class C1 B1 g1
    have hA1J := I3_A1hat_decomp x y J0Class C1 B1 g1
    have hbeta0_nn : 0 ≤ beta0 := le_trans (by norm_num) (le_max_left _ _)
    have hbeta1_nn : 0 ≤ beta1 := le_trans (by norm_num) (le_max_left _ _)
    have hr0_pos : (0 : ℚ) < (r0 : ℚ) := by positivity
    have hr1_pos : (0 : ℚ) < (r1 : ℚ) := by positivity
    have htermD : ((Dcl.2 : ℚ) * ∑ S ∈ Surfs, mixedDeg3 ![UClass, A0, unitClass3, unitClass3] S {0, 1} +
        ((Dcl.1.1 - Dcl.1.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg3 ![Y0Class, A0, unitClass3, unitClass3] S {0, 1} +
        ((Dcl.1.2.1 - Dcl.1.2.2 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg3 ![Z0Class, A0, unitClass3, unitClass3] S {0, 1} +
        (Dcl.1.2.2 : ℚ) * ∑ S ∈ Surfs, mixedDeg3 ![J0Class, A0, unitClass3, unitClass3] S {0, 1}) / (r0 : ℚ) ≤
        (I3 x y Dcl A0 : ℚ) / (r0 : ℚ) := by
      apply div_le_div_of_nonneg_right _ hr0_pos.le
      rw [hD_dec]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left s_UA0 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left s_YA0 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left s_ZA0 (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left s_JA0 (Nat.cast_nonneg _))
    have htermN : (1 / 10000 : ℚ) * (
        ((N.1 - N.2.1 : ℕ) : ℚ) * ((∑ S ∈ Surfs, mixedDeg3 ![Y0Class, R1, unitClass3, unitClass3] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg3 ![Y0Class, UClass, unitClass3, unitClass3] S {0, 1}) +
        ((N.2.1 - N.2.2 : ℕ) : ℚ) * ((∑ S ∈ Surfs, mixedDeg3 ![Z0Class, R1, unitClass3, unitClass3] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg3 ![Z0Class, UClass, unitClass3, unitClass3] S {0, 1}) +
        (N.2.2 : ℚ) * ((∑ S ∈ Surfs, mixedDeg3 ![J0Class, R1, unitClass3, unitClass3] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg3 ![J0Class, UClass, unitClass3, unitClass3] S {0, 1})) ≤
        (I3 x y (N, 0) A1hat : ℚ) / ((r1 * 10000 : ℕ) : ℚ) := by
      have hY1 : (∑ S ∈ Surfs, mixedDeg3 ![Y0Class, R1, unitClass3, unitClass3] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg3 ![Y0Class, UClass, unitClass3, unitClass3] S {0, 1} ≤
          (I3 x y Y0Class A1hat : ℚ) / (r1 : ℚ) := by
        rw [← hA1Y]; exact add_le_add (div_le_div_of_nonneg_right s_YR1 hr1_pos.le) (mul_le_mul_of_nonneg_left s_YU (Nat.cast_nonneg _))
      have hZ1 : (∑ S ∈ Surfs, mixedDeg3 ![Z0Class, R1, unitClass3, unitClass3] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg3 ![Z0Class, UClass, unitClass3, unitClass3] S {0, 1} ≤
          (I3 x y Z0Class A1hat : ℚ) / (r1 : ℚ) := by
        rw [← hA1Z]; exact add_le_add (div_le_div_of_nonneg_right s_ZR1 hr1_pos.le) (mul_le_mul_of_nonneg_left s_ZU (Nat.cast_nonneg _))
      have hJ1 : (∑ S ∈ Surfs, mixedDeg3 ![J0Class, R1, unitClass3, unitClass3] S {0, 1}) / (r1 : ℚ) +
          ((B1 / r1 * p7000 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg3 ![J0Class, UClass, unitClass3, unitClass3] S {0, 1} ≤
          (I3 x y J0Class A1hat : ℚ) / (r1 : ℚ) := by
        rw [← hA1J]; exact add_le_add (div_le_div_of_nonneg_right s_JR1 hr1_pos.le) (mul_le_mul_of_nonneg_left s_JU (Nat.cast_nonneg _))
      have hsumN := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hY1 (Nat.cast_nonneg (N.1 - N.2.1)))
        (mul_le_mul_of_nonneg_left hZ1 (Nat.cast_nonneg (N.2.1 - N.2.2)))) (mul_le_mul_of_nonneg_left hJ1 (Nat.cast_nonneg N.2.2))
      have hrhs : (I3 x y (N, 0) A1hat : ℚ) / ((r1 * 10000 : ℕ) : ℚ) =
          (1 / 10000 : ℚ) * (((N.1 - N.2.1 : ℕ) : ℚ) * ((I3 x y Y0Class A1hat : ℚ) / (r1 : ℚ)) +
            ((N.2.1 - N.2.2 : ℕ) : ℚ) * ((I3 x y Z0Class A1hat : ℚ) / (r1 : ℚ)) +
            (N.2.2 : ℚ) * ((I3 x y J0Class A1hat : ℚ) / (r1 : ℚ))) := by
        rw [hN_dec]; simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_mul]; ring
      rw [hrhs]; exact mul_le_mul_of_nonneg_left hsumN (by positivity)
    have htermB : ((K : ℚ) / 10000) * (
        beta0 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg3 ![Y0Class, R0, unitClass3, unitClass3] S {0, 1} +
          ((L0.2.1 - L0.2.2 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg3 ![Z0Class, R0, unitClass3, unitClass3] S {0, 1} +
          (L0.2.2 : ℚ) * ∑ S ∈ Surfs, mixedDeg3 ![J0Class, R0, unitClass3, unitClass3] S {0, 1}) +
        beta1 * (((L0.1 - L0.2.1 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg3 ![Y0Class, R1, unitClass3, unitClass3] S {0, 1} +
          ((L0.2.1 - L0.2.2 : ℕ) : ℚ) * ∑ S ∈ Surfs, mixedDeg3 ![Z0Class, R1, unitClass3, unitClass3] S {0, 1} +
          (L0.2.2 : ℚ) * ∑ S ∈ Surfs, mixedDeg3 ![J0Class, R1, unitClass3, unitClass3] S {0, 1})) ≤
        ((K : ℚ) / 10000) * (beta0 * (I3 x y (L0, 0) R0 : ℚ) + beta1 * (I3 x y (L0, 0) R1 : ℚ)) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · refine mul_le_mul_of_nonneg_left ?_ hbeta0_nn
        rw [hL0_R0]; simp only [Nat.cast_zero, zero_mul, zero_add]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left s_YR0 (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left s_ZR0 (Nat.cast_nonneg _))) (mul_le_mul_of_nonneg_left s_JR0 (Nat.cast_nonneg _))
      · refine mul_le_mul_of_nonneg_left ?_ hbeta1_nn
        rw [hL0_R1]; simp only [Nat.cast_zero, zero_mul, zero_add]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left s_YR1 (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left s_ZR1 (Nat.cast_nonneg _))) (mul_le_mul_of_nonneg_left s_JR1 (Nat.cast_nonneg _))
    linarith [s_JA0, s_UA0, htermD, htermN, htermB]
  -- Combine `Γ_pair ⊆ Γ_vert ∪ Γ_algY ∪ Γ_prod ∪ Γ_res` and match symmetry of `I3` slots 2 & 3!
  have hpair_tot : (Γ_pair.card : ℚ) ≤ (Γ_vert.card : ℚ) + (Γ_algY.card : ℚ) + (Γ_prod.card : ℚ) + (Γ_res.card : ℚ) := by
    have hsub_t : Γ_pair ⊆ Γ_spec ∪ Γ_res := fun γ hγ => by
      by_cases hs : γ ∈ Γ_spec
      · exact Finset.mem_union_left _ hs
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hγ, hs⟩)
    have h1 := (Finset.card_le_card hsub_t).trans (Finset.card_union_le Γ_spec Γ_res)
    have h2 := (Finset.card_union_le (Γ_vert ∪ Γ_algY) Γ_prod)
    have h3 := (Finset.card_union_le Γ_vert Γ_algY)
    have hspec_eq : Γ_spec = (Γ_vert ∪ Γ_algY) ∪ Γ_prod := rfl
    rw [hspec_eq] at h1
    have hnat : Γ_pair.card ≤ Γ_vert.card + Γ_algY.card + Γ_prod.card + Γ_res.card := by omega
    exact_mod_cast hnat
  have hsym34 : ∀ a b : Class3, I3 x y a b = I3 x y b a := fun a b => by unfold I3 M3 M3Z cap3Z; ring
  have hle_cost : (Γ_pair.card : ℚ) ≤ pairCostQ k x xbar y C0 B0 g0 C1 B1 g1 := by
    refine hpair_tot.trans ((add_le_add (add_le_add (add_le_add hvert_card halgY_card) hprod_card) hres_card).trans_eq ?_)
    unfold pairCostQ
    dsimp only [r0, r1, K, beta0, beta1, L0, A0, R0, R1, Dcl, N, A1hat]
    rw [hsym34 (C0, B0 * (p7000 + 1)) J0Class, hsym34 (C0, B0 * (p7000 + 1)) UClass,
      hsym34 (C0, B0 * (p7000 + 1)) (pairDcl C0 B0 g0 C1 B1),
      hsym34 (pairA1hat C1 B1 g1) (pairN k xbar.1 y.1 C0 B0 g0 C1 B1, 0),
      hsym34 (C0, B0) (pairL0 xbar.1 y.1 C0, 0),
      hsym34 (C1, B1) (pairL0 xbar.1 y.1 C0, 0)]
    ring
  exact hle_cost.trans (pairCostQ_le_ratesNat hxbar hy hC0 hC1 hg0 hg1 hB0_pos hB1_pos hL0_ch)

/-! ### Section 4: UFD Prime Decomposition, Hasse Divisibility, Stage-9 Closure, and 10-Stage Ladder -/

private lemma leCap3_trans {a b c : Cap3} (h1 : leCap3 a b) (h2 : leCap3 b c) : leCap3 a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

private lemma leClass3_trans {a b c : Class3} (h1 : leClass3 a b) (h2 : leClass3 b c) : leClass3 a c :=
  ⟨leCap3_trans h1.1 h2.1, h1.2.trans h2.2⟩

/-- Exact 3-cap + `deg_z` class of any polynomial `f : Poly4`. -/
def exactClass3 (f : Poly4) : Class3 := (exactCap3 f, f.degreeOf 3)

lemma chamber3_exactClass3 (f : Poly4) : Chamber3 (exactClass3 f).1 := chamber3_exactCap3 f

lemma hasCap3_exactClass3 (f : Poly4) : HasCap3 (exactClass3 f) f := by
  intro m hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 0 + s 1 + s 2) hm
  · exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1 + s 2) hm
  · exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm
  · rw [exactClass3, MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm

lemma leClass3_exactClass3_of_hasCap3 {c : Class3} {f : Poly4} (hf : HasCap3 c f) :
    leClass3 (exactClass3 f) c := by
  refine ⟨⟨Finset.sup_le fun m hm => (hf m hm).1, Finset.sup_le fun m hm => (hf m hm).2.1,
    Finset.sup_le fun m hm => (hf m hm).2.2.1⟩, ?_⟩
  rw [exactClass3, MvPolynomial.degreeOf_eq_sup]
  exact Finset.sup_le fun m hm => (hf m hm).2.2.2

lemma exactClass3_mul {f g : Poly4} (hf : f ≠ 0) (hg : g ≠ 0) :
    exactClass3 (f * g) = addClass3 (exactClass3 f) (exactClass3 g) := by
  unfold exactClass3 addClass3
  rw [exactCap3_mul hf hg, MvPolynomial.degreeOf_mul_eq hf hg]

lemma exactClass3_pow {f : Poly4} (hf : f ≠ 0) : ∀ n : ℕ,
    exactClass3 (f ^ n) = scaleClass3 n (exactClass3 f)
  | 0 => by
    have h1 : exactCap3 (1 : Poly4) = (0, 0, 0) := by
      unfold exactCap3; simp
    simp [exactClass3, scaleClass3, scaleCap3, h1]
  | n + 1 => by
    rw [pow_succ, exactClass3_mul (pow_ne_zero n hf) hf, exactClass3_pow hf n]
    rcases exactClass3 f with ⟨⟨d, t, u⟩, a⟩
    simp only [addClass3, addCap3, scaleClass3, scaleCap3]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> ring

lemma exactClass3_prod {ι : Type*} (s : Finset ι) (f : ι → Poly4) (hf : ∀ i ∈ s, f i ≠ 0) :
    exactClass3 (∏ i ∈ s, f i) =
      ((∑ i ∈ s, (exactClass3 (f i)).1.1,
        ∑ i ∈ s, (exactClass3 (f i)).1.2.1,
        ∑ i ∈ s, (exactClass3 (f i)).1.2.2),
       ∑ i ∈ s, (exactClass3 (f i)).2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : exactCap3 (1 : Poly4) = (0, 0, 0) := by unfold exactCap3; simp
    simp [exactClass3, h1]
  | insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self _ _)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert ha, exactClass3_mul hfa hprod_ne, ih hfs]
    simp [addClass3, addCap3, Finset.sum_insert ha]

lemma exactClass3_le_of_dvd {f g : Poly4} (hg : g ≠ 0) (hdvd : f ∣ g) :
    leClass3 (exactClass3 f) (exactClass3 g) := by
  obtain ⟨q, rfl⟩ := hdvd
  have hf : f ≠ 0 := left_ne_zero_of_mul hg
  have hq : q ≠ 0 := right_ne_zero_of_mul hg
  rw [exactClass3_mul hf hq]
  simp only [leClass3, leCap3, addClass3, addCap3]; omega

/-- Elementary Hasse-derivative divisibility on `θ^m`: for `k < m`, `θ ∣ hasseZ4 k (θ^m)`,
and `hasseZ4 m (θ^m) ≡ (hasseZ4 1 θ)^m (mod θ)`. -/
private lemma hasseZ4_pow_mod (θ : Poly4) : ∀ m : ℕ,
    (∀ k < m, θ ∣ hasseZ4 k (θ ^ m)) ∧
    ∃ r : Poly4, hasseZ4 m (θ ^ m) = (hasseZ4 1 θ) ^ m + θ * r
  | 0 => ⟨fun _ hk => (Nat.not_lt_zero _ hk).elim, ⟨0, by simp [hasseZ4_zero]⟩⟩
  | m + 1 => by
    obtain ⟨ih_lt, r, ihr⟩ := hasseZ4_pow_mod θ m
    constructor
    · intro k hk
      rw [pow_succ', hasseZ4_mul]
      refine Finset.dvd_sum fun ab hab => ?_
      have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
      by_cases h0 : ab.1 = 0
      · rw [h0, hasseZ4_zero]; exact dvd_mul_right θ _
      · exact dvd_mul_of_dvd_right (ih_lt ab.2 (by omega)) _
    · rw [pow_succ', hasseZ4_mul]
      have h1m : (1, m) ∈ Finset.antidiagonal (m + 1) := Finset.mem_antidiagonal.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h1m]
      have hrest : θ ∣ ∑ x ∈ (Finset.antidiagonal (m + 1)).erase (1, m), hasseZ4 x.1 θ * hasseZ4 x.2 (θ ^ m) := by
        refine Finset.dvd_sum fun ab hab => ?_
        have hne : ab ≠ (1, m) := (Finset.mem_erase.mp hab).1
        have hsum : ab.1 + ab.2 = m + 1 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hab).2
        by_cases h0 : ab.1 = 0
        · rw [h0, hasseZ4_zero]; exact dvd_mul_right θ _
        · have hlt : ab.2 < m := by
            by_contra hge; have h1 : ab.1 = 1 := by omega
            have h2 : ab.2 = m := by omega
            exact hne (Prod.ext h1 h2)
          exact dvd_mul_of_dvd_right (ih_lt ab.2 hlt) _
      obtain ⟨q, hq⟩ := hrest
      refine ⟨hasseZ4 1 θ * r + q, ?_⟩
      rw [ihr, hq, pow_succ']; ring

/-- **Hasse Divisibility Lemma (`pow_dvd_of_forall_hasseZ4_dvd`):**
If `θ : Poly4` is irreducible with `1 ≤ θ.degreeOf 3 < p7000` and `θ ∣ hasseZ4 r F` for all `r ≤ g`,
then `θ ^ (g + 1) ∣ F`. -/
theorem pow_dvd_of_forall_hasseZ4_dvd {θ : Poly4} (hθ_irr : Irreducible θ)
    (ha_pos : 1 ≤ θ.degreeOf 3) (ha_lt : θ.degreeOf 3 < p7000) :
    ∀ (g : ℕ) (F : Poly4), (∀ r ≤ g, θ ∣ hasseZ4 r F) → θ ^ (g + 1) ∣ F := by
  have hθ_prime : Prime θ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hθ_irr
  have hndvd_der : ¬ (θ ∣ hasseZ4 1 θ) := by
    -- `hasseZ4 1 θ` has `degreeOf 3 = θ.degreeOf 3 - 1` and is nonzero since `1 ≤ deg_3 θ < p7000`!
    set a := θ.degreeOf 3
    have hex_m : ∃ m ∈ θ.support, m 3 = a := by
      have hne_s : θ.support.Nonempty := MvPolynomial.support_nonempty.mpr hθ_irr.ne_zero
      obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun s : Fin 4 →₀ ℕ => s 3)
      exact ⟨m, hm, by rw [show a = θ.degreeOf 3 from rfl, MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup hne_s]; exact hmax.symm⟩
    obtain ⟨m, hm_supp, hm3⟩ := hex_m
    let m' : Fin 4 →₀ ℕ := m - Finsupp.single 3 1
    have hm'_add : m' + Finsupp.single (3 : Fin 4) 1 = m := by
      ext j; by_cases hj : j = 3
      · subst hj; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [m', Finsupp.single_apply, Ne.symm hj]
    have hcoeff_ne : (hasseZ4 1 θ).coeff m' ≠ 0 := by
      rw [Koala7000.FloorBeforeFrob.coeff_hasseZ4, hm'_add]
      have hch : (m' 3 + 1).choose 1 = a := by
        have : m' 3 + 1 = a := by simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_same, hm3]; omega
        rw [this, Nat.choose_one_right]
      rw [hch]
      exact mul_ne_zero (Koala7000.StaticDiff.natCast_ne_zero_baseField (by omega) ha_lt)
        (MvPolynomial.mem_support_iff.mp hm_supp)
    have hder_ne : hasseZ4 1 θ ≠ 0 := fun h0 => hcoeff_ne (by simp [h0])
    have hder_deg : (hasseZ4 1 θ).degreeOf 3 < a := by
      rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff (by omega : 0 < a)]
      intro s hs
      rw [MvPolynomial.mem_support_iff, Koala7000.FloorBeforeFrob.coeff_hasseZ4] at hs
      have hnz := right_ne_zero_of_mul hs
      have hle : (s + Finsupp.single (3 : Fin 4) (1 : ℕ)) 3 ≤ a := by
        rw [show a = θ.degreeOf 3 from rfl, MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun u : Fin 4 →₀ ℕ => u 3) (MvPolynomial.mem_support_iff.mpr hnz)
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
    rintro ⟨q, hq⟩
    have hq_ne : q ≠ 0 := fun h0 => hder_ne (by rw [hq, h0, mul_zero])
    have hmul := MvPolynomial.degreeOf_mul_eq (n := (3 : Fin 4)) hθ_irr.ne_zero hq_ne
    rw [← hq] at hmul; omega
  intro g
  induction g with
  | zero =>
    intro F hF; simpa [hasseZ4_zero] using hF 0 le_rfl
  | succ g ih =>
    intro F hF
    obtain ⟨Q, hFQ⟩ := ih F (fun r hr => hF r (by omega))
    have hdvd_g1 : θ ∣ hasseZ4 (g + 1) (θ ^ (g + 1) * Q) := hFQ ▸ hF (g + 1) le_rfl
    rw [hasseZ4_mul] at hdvd_g1
    have htop : (g + 1, 0) ∈ Finset.antidiagonal (g + 1) := Finset.mem_antidiagonal.mpr (add_zero _)
    rw [← Finset.add_sum_erase _ _ htop, hasseZ4_zero] at hdvd_g1
    obtain ⟨hlt_mod, r, hr_eq⟩ := hasseZ4_pow_mod θ (g + 1)
    have hrest : θ ∣ ∑ x ∈ (Finset.antidiagonal (g + 1)).erase (g + 1, 0),
        hasseZ4 x.1 (θ ^ (g + 1)) * hasseZ4 x.2 Q := by
      refine Finset.dvd_sum fun ab hab => ?_
      have hne : ab ≠ (g + 1, 0) := (Finset.mem_erase.mp hab).1
      have hsum : ab.1 + ab.2 = g + 1 := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hab).2
      have hlt : ab.1 < g + 1 := by
        by_contra hge; exact hne (Prod.ext (by omega) (by omega))
      exact dvd_mul_of_dvd_left (hlt_mod ab.1 hlt) _
    have hmain : θ ∣ hasseZ4 (g + 1) (θ ^ (g + 1)) * Q := (dvd_add_left hrest).mp hdvd_g1
    rw [hr_eq, add_mul, mul_assoc] at hmain
    have hpow_Q : θ ∣ (hasseZ4 1 θ) ^ (g + 1) * Q := (dvd_add_left (dvd_mul_right θ _)).mp hmain
    have hQ_dvd : θ ∣ Q := by
      rcases hθ_prime.dvd_or_dvd hpow_Q with hp | hq
      · exact (hndvd_der (hθ_prime.dvd_of_dvd_pow hp)).elim
      · exact hq
    obtain ⟨Q', rfl⟩ := hQ_dvd
    exact ⟨Q', by rw [hFQ, pow_succ]; ring⟩

/-- Bridge: `(sourceToPoly5 Q).coeff 0 = sourceToPoly4 Q` for every `Q : Source2`. -/
lemma sourceToPoly5_coeff_zero (Q : Source2) :
    (sourceToPoly5 Q).coeff 0 = sourceToPoly4 Q := by
  let lhs : Source2 →+* Poly4 := (Polynomial.evalRingHom 0).comp sourceToPoly5
  let rhs : Source2 →+* Poly4 := (MvPolynomial.map (algebraMap (Polynomial L) BaseField)).comp Koala7000.Anchor25Q.toPoly4
  have heq : lhs = rhs := by
    apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply MvPolynomial.ringHom_ext'
        · ext c
          simp [lhs, rhs, sourceToPoly5, Koala7000.FloorBeforeFrob.polySeedToPoly5,
            Koala7000.FloorBeforeFrob.seedToPoly5, Koala7000.Anchor25Q.toPoly4,
            Koala7000.Anchor25Q.seedToPoly4]
        · intro i; fin_cases i <;>
            simp [lhs, rhs, sourceToPoly5, Koala7000.FloorBeforeFrob.polySeedToPoly5,
              Koala7000.FloorBeforeFrob.seedToPoly5, Koala7000.Anchor25Q.toPoly4,
              Koala7000.Anchor25Q.seedToPoly4]
      · simp [lhs, rhs, sourceToPoly5, Koala7000.FloorBeforeFrob.polySeedToPoly5,
          Koala7000.Anchor25Q.toPoly4]
    · intro i; fin_cases i <;>
        simp [lhs, rhs, sourceToPoly5, Koala7000.Anchor25Q.toPoly4]
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact RingHom.congr_fun heq Q

/-- Bridge: for a 1-pole `Source2` polynomial `P`, `sourceToPoly4 (sourceHasse2 0 r P) = hasseZ4 r (sourceToPoly4 P)`. -/
lemma sourceToPoly4_sourceHasse2_zero {P : Source2} (_h1p : Koala7000.Anchor25Q.IsOnePole P) (r : ℕ) :
    sourceToPoly4 (sourceHasse2 0 r P) = hasseZ4 r (sourceToPoly4 P) := by
  have h5 := sourceToPoly5_hasseZ r P
  have hc := congrArg (fun p : Poly5 => p.coeff 0) h5
  rw [Koala7000.FloorBeforeFrob.coeff_hasseZ5, sourceToPoly5_coeff_zero, sourceToPoly5_coeff_zero] at hc
  exact hc

/-- **Stage-9 Moving Slope Partner (`D2_partner_of_slope_prime`):**
For an irreducible `E`-free slope prime `θ` (`1 ≤ t_θ < p7000`, `u_θ = 0`), `D2 θ` is coprime
to `θ`, vanishes on all shifts where `θ` vanishes, and has cap `((d_θ, t_θ + 1, 1), a_θ)`. -/
theorem D2_partner_of_slope_prime {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) {θ : Poly4} (hθ_irr : Irreducible θ)
    (ht_pos : 1 ≤ (exactClass3 θ).1.2.1) (ht_lt : (exactClass3 θ).1.2.1 < p7000)
    (hu0 : (exactClass3 θ).1.2.2 = 0) :
    HasCap3 (((exactClass3 θ).1.1, (exactClass3 θ).1.2.1 + 1, 1), (exactClass3 θ).2) (D2 θ) ∧
    ¬ (θ ∣ D2 θ) ∧
    ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) θ = 0 →
      MvPolynomial.eval (jetPoint M F γ) (D2 θ) = 0 := by
  have hE0 : ∀ m ∈ θ.support, m 2 = 0 := fun m hm =>
    Nat.eq_zero_of_le_zero ((hasCap3_exactClass3 θ m hm).2.2.1.trans (le_of_eq hu0))
  have hθ_deg2 : θ.degreeOf 2 = 0 := by
    rw [MvPolynomial.degreeOf_eq_sup]; exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => le_of_eq (hE0 m hm))
  have hd_pos : 1 ≤ (exactClass3 θ).1.1 := ht_pos.trans (chamber3_exactClass3 θ).2
  have hcap_D2 : HasCap3 (((exactClass3 θ).1.1, (exactClass3 θ).1.2.1 + 1, 1), (exactClass3 θ).2) (D2 θ) := by
    have hθc := hasCap3_exactClass3 θ
    unfold D2
    have hpx : HasCap3 (((exactClass3 θ).1.1, (exactClass3 θ).1.2.1 + 1, 1), (exactClass3 θ).2)
        (Koala7000.StaticDiff.pderivX θ) := by
      intro m hm
      obtain ⟨h1, h2, h3, h4⟩ := hθc m (Koala7000.StaticDiff.support_pderivX_subset θ hm)
      have h2z := hE0 m (Koala7000.StaticDiff.support_pderivX_subset θ hm)
      dsimp only
      exact ⟨h1, by omega, by omega, h4⟩
    have hp0 : HasCap3 (((exactClass3 θ).1.1, (exactClass3 θ).1.2.1 + 1, 1), (exactClass3 θ).2)
        (MvPolynomial.X 1 * MvPolynomial.pderiv 0 θ) := by
      intro m hm
      obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm1; subst hm1
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm2
      have hnz : θ.coeff (m2 + Finsupp.single (0 : Fin 4) (1 : ℕ)) ≠ 0 := fun h0 => hm2 (by simp [h0])
      obtain ⟨h1, h2, h3, h4⟩ := hθc _ (MvPolynomial.mem_support_iff.mpr hnz)
      have h2z : m2 2 = 0 := by have := hE0 _ (MvPolynomial.mem_support_iff.mpr hnz); simpa using this
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at h1 h2 h3 h4 ⊢; omega)
    have hp1 : HasCap3 (((exactClass3 θ).1.1, (exactClass3 θ).1.2.1 + 1, 1), (exactClass3 θ).2)
        (2 * MvPolynomial.X 2 * MvPolynomial.pderiv 1 θ) := by
      intro m hm
      rw [mul_assoc] at hm
      have hm' : m ∈ (MvPolynomial.X (2 : Fin 4) * MvPolynomial.pderiv 1 θ).support := by
        rw [show (2 : Poly4) = MvPolynomial.C (2 : BaseField) from rfl, MvPolynomial.mem_support_iff,
          MvPolynomial.coeff_C_mul] at hm
        exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)
      obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm')
      rw [MvPolynomial.support_X, Finset.mem_singleton] at hm1; subst hm1
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm2
      have hnz : θ.coeff (m2 + Finsupp.single (1 : Fin 4) (1 : ℕ)) ≠ 0 := fun h0 => hm2 (by simp [h0])
      obtain ⟨h1, h2, h3, h4⟩ := hθc _ (MvPolynomial.mem_support_iff.mpr hnz)
      have h2z : m2 2 = 0 := by
        have := hE0 _ (MvPolynomial.mem_support_iff.mpr hnz)
        simpa using this
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at h1 h2 h3 h4 ⊢; omega)
    exact hasCap3_add (hasCap3_add hpx hp0) hp1
  have hndvd : ¬ (θ ∣ D2 θ) := by
    have hdeg1_eq : θ.degreeOf 1 = (exactClass3 θ).1.2.1 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      change θ.support.sup (fun m => m 1) = θ.support.sup (fun m => m 1 + m 2)
      refine Finset.sup_congr rfl fun m hm => by rw [hE0 m hm, add_zero]
    have hp1_ne : MvPolynomial.pderiv 1 θ ≠ 0 := by
      have hne_s : θ.support.Nonempty := MvPolynomial.support_nonempty.mpr hθ_irr.ne_zero
      obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun s : Fin 4 →₀ ℕ => s 1)
      have hm1 : m 1 = θ.degreeOf 1 := by rw [MvPolynomial.degreeOf_eq_sup, ← Finset.sup'_eq_sup hne_s]; exact hmax.symm
      let m' : Fin 4 →₀ ℕ := m - Finsupp.single (1 : Fin 4) (1 : ℕ)
      have hm'a : m' + Finsupp.single (1 : Fin 4) (1 : ℕ) = m := by
        ext j; by_cases hj : j = 1
        · subst hj; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [m', Ne.symm hj]
      have hm'1 : m' 1 + 1 = (exactClass3 θ).1.2.1 := by
        simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_same, hm1, hdeg1_eq]; omega
      intro h0
      have hc := congrArg (fun p : Poly4 => p.coeff m') h0
      rw [MvPolynomial.coeff_pderiv, hm'a] at hc
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      rw [← Nat.cast_one, ← Nat.cast_add, hm'1] at hc
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm)
        (Koala7000.StaticDiff.natCast_ne_zero_baseField (by omega) ht_lt) hc
    have hp1_lt : (MvPolynomial.pderiv 1 θ).degreeOf 1 < θ.degreeOf 1 := by
      rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff (by omega : 0 < θ.degreeOf 1)]
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
      have hnz : θ.coeff (m + Finsupp.single (1 : Fin 4) (1 : ℕ)) ≠ 0 := fun h0 => hm (by simp [h0])
      have hle : (m + Finsupp.single (1 : Fin 4) (1 : ℕ)) 1 ≤ θ.degreeOf 1 := by
        rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 1) (MvPolynomial.mem_support_iff.mpr hnz)
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
    rintro ⟨q, hq⟩
    let coeff2_1 (f : Poly4) : Poly4 :=
      ∑ m ∈ f.support.filter (fun m => m 2 = 1), MvPolynomial.monomial (m - Finsupp.single (2 : Fin 4) (1 : ℕ)) (f.coeff m)
    have hcoeff2_1 : ∀ (f : Poly4) (u : Fin 4 →₀ ℕ),
        (coeff2_1 f).coeff u = if u 2 = 0 then f.coeff (u + Finsupp.single (2 : Fin 4) (1 : ℕ)) else 0 := fun f u => by
      dsimp only [coeff2_1]; rw [MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      by_cases hu2 : u 2 = 0
      · rw [ite_eq_left hu2]
        let u1 : Fin 4 →₀ ℕ := u + Finsupp.single (2 : Fin 4) (1 : ℕ)
        have hu1_sub : u1 - Finsupp.single (2 : Fin 4) (1 : ℕ) = u := by
          ext j; by_cases hj : j = 2
          · subst hj; simp [u1, hu2]
          · simp [u1, Ne.symm hj]
        by_cases hm : u1 ∈ f.support
        · have hm_f : u1 ∈ f.support.filter (fun m => m 2 = 1) := Finset.mem_filter.mpr ⟨hm, by simp [u1, hu2]⟩
          rw [Finset.sum_eq_single u1]
          · rw [ite_eq_left hu1_sub]
          · intro m hm' hne; refine ite_eq_right fun heq => hne ?_
            have hm2 := (Finset.mem_filter.mp hm').2
            ext j; by_cases hj : j = 2
            · subst hj; simp [u1, hu2, hm2]
            · have := congrArg (fun s : Fin 4 →₀ ℕ => s j) heq
              simpa [u1, Ne.symm hj] using this
          · intro hnot; exact (hnot hm_f).elim
        · rw [MvPolynomial.notMem_support_iff.mp hm]
          refine Finset.sum_eq_zero fun m hm' => ite_eq_right fun heq => hm ?_
          have hm2 := (Finset.mem_filter.mp hm').2
          have : m = u1 := by
            ext j; by_cases hj : j = 2
            · subst hj; simp [u1, hu2, hm2]
            · have := congrArg (fun s : Fin 4 →₀ ℕ => s j) heq
              simpa [u1, Ne.symm hj] using this
          exact this ▸ (Finset.mem_filter.mp hm').1
      · rw [ite_eq_right hu2]
        refine Finset.sum_eq_zero fun m hm' => ite_eq_right fun heq => hu2 ?_
        have hm2 := (Finset.mem_filter.mp hm').2
        rw [← heq]; simp [hm2]
    have hD2_c : coeff2_1 (D2 θ) = 2 * MvPolynomial.pderiv 1 θ := by
      apply MvPolynomial.ext; intro u
      rw [hcoeff2_1]
      have hp1_E0 : ∀ s ∈ (MvPolynomial.pderiv 1 θ).support, s 2 = 0 := fun s hs => by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
        have hnz : θ.coeff (s + Finsupp.single (1 : Fin 4) (1 : ℕ)) ≠ 0 := fun h0 => hs (by simp [h0])
        have := hE0 _ (MvPolynomial.mem_support_iff.mpr hnz)
        simpa using this
      by_cases hu2 : u 2 = 0
      · rw [ite_eq_left hu2]; unfold D2
        rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]
        have hc1 : (Koala7000.StaticDiff.pderivX θ).coeff (u + Finsupp.single (2 : Fin 4) (1 : ℕ)) = 0 := by
          rw [Koala7000.StaticDiff.coeff_pderivX]
          have : θ.coeff (u + Finsupp.single (2 : Fin 4) (1 : ℕ)) = 0 := by
            by_contra hne; have := hE0 _ (MvPolynomial.mem_support_iff.mpr hne); simp at this
          rw [this, Koala7000.StaticDiff.dX_zero]
        have hc2 : (MvPolynomial.X 1 * MvPolynomial.pderiv 0 θ).coeff (u + Finsupp.single (2 : Fin 4) (1 : ℕ)) = 0 := by
          by_contra hne
          obtain ⟨m1, hm1, m2, hm2, heq⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hne))
          rw [MvPolynomial.support_X, Finset.mem_singleton] at hm1; subst hm1
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm2
          have hnz : θ.coeff (m2 + Finsupp.single (0 : Fin 4) (1 : ℕ)) ≠ 0 := fun h0 => hm2 (by simp [h0])
          have h2z := hE0 _ (MvPolynomial.mem_support_iff.mpr hnz)
          have h2e := congrArg (fun s : Fin 4 →₀ ℕ => s 2) heq
          simp at h2z h2e; omega
        rw [hc1, hc2, zero_add, zero_add, mul_assoc,
          show (2 : Poly4) = MvPolynomial.C (2 : BaseField) from rfl, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_C_mul, add_comm u (Finsupp.single (2 : Fin 4) (1 : ℕ)), MvPolynomial.coeff_X_mul]
      · rw [ite_eq_right hu2]; symm
        rw [show (2 : Poly4) = MvPolynomial.C (2 : BaseField) from rfl, MvPolynomial.coeff_C_mul]
        have : (MvPolynomial.pderiv 1 θ).coeff u = 0 := by
          by_contra hne; exact hu2 (hp1_E0 u (MvPolynomial.mem_support_iff.mpr hne))
        rw [this, mul_zero]
    have hmul_c : coeff2_1 (θ * q) = θ * coeff2_1 q := by
      apply MvPolynomial.ext; intro u
      rw [hcoeff2_1, MvPolynomial.coeff_mul]
      by_cases hu2 : u 2 = 0
      · rw [ite_eq_left hu2, MvPolynomial.coeff_mul]
        let u1 : Fin 4 →₀ ℕ := u + Finsupp.single (2 : Fin 4) (1 : ℕ)
        have hfl_L : ∑ ab ∈ Finset.antidiagonal u1, θ.coeff ab.1 * q.coeff ab.2 =
            ∑ ab ∈ (Finset.antidiagonal u1).filter (fun ab => ab.1 2 = 0),
              θ.coeff ab.1 * q.coeff ab.2 := by
          symm; refine Finset.sum_filter_of_ne fun ab _ hne => ?_
          exact hE0 _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
        have hfl_R : ∑ ab ∈ Finset.antidiagonal u, θ.coeff ab.1 * (coeff2_1 q).coeff ab.2 =
            ∑ ab ∈ (Finset.antidiagonal u).filter (fun ab => ab.1 2 = 0),
              θ.coeff ab.1 * (coeff2_1 q).coeff ab.2 := by
          symm; refine Finset.sum_filter_of_ne fun ab _ hne => ?_
          exact hE0 _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
        change (∑ ab ∈ Finset.antidiagonal u1, θ.coeff ab.1 * q.coeff ab.2) = _
        rw [hfl_L, hfl_R]
        symm
        refine Finset.sum_bij (fun ab _ => (ab.1, ab.2 + Finsupp.single (2 : Fin 4) (1 : ℕ))) ?_ ?_ ?_ ?_
        · intro ab hab
          obtain ⟨hsum, ha2⟩ := Finset.mem_filter.mp hab
          rw [Finset.mem_antidiagonal] at hsum
          exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by dsimp only [u1]; rw [← hsum, add_assoc]), ha2⟩
        · intro a _ b _ h; simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (add_right_cancel h.2)
        · intro ab hab
          obtain ⟨hsum, ha2⟩ := Finset.mem_filter.mp hab
          rw [Finset.mem_antidiagonal] at hsum
          have hb2 : ab.2 2 = 1 := by
            have := congrArg (fun s : Fin 4 →₀ ℕ => s 2) hsum
            simp [u1, ha2, hu2] at this; exact this
          refine ⟨(ab.1, ab.2 - Finsupp.single (2 : Fin 4) (1 : ℕ)), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, ha2⟩, Prod.ext rfl ?_⟩
          · ext j; by_cases hj : j = 2
            · subst hj; simp [ha2, hb2, hu2]
            · have := congrArg (fun s : Fin 4 →₀ ℕ => s j) hsum
              simp [u1, Ne.symm hj] at this ⊢; exact this
          · ext j; by_cases hj : j = 2
            · subst hj; simp [hb2]
            · simp [Ne.symm hj]
        · intro ab hab
          obtain ⟨hsum, ha2⟩ := Finset.mem_filter.mp hab
          have hb2 : ab.2 2 = 0 := by
            have := congrArg (fun s : Fin 4 →₀ ℕ => s 2) (Finset.mem_antidiagonal.mp hsum)
            simp [ha2, hu2] at this; exact this
          rw [hcoeff2_1, ite_eq_left hb2]
      · rw [ite_eq_right hu2]; symm; rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab => ?_
        rw [hcoeff2_1]
        by_cases hb2 : ab.2 2 = 0
        · have ha2 : ab.1 2 ≠ 0 := fun h0 => hu2 (by
            have := congrArg (fun s : Fin 4 →₀ ℕ => s 2) (Finset.mem_antidiagonal.mp hab)
            simp [h0, hb2] at this; exact this.symm)
          have h0 : θ.coeff ab.1 = 0 := by by_contra hne; exact ha2 (hE0 _ (MvPolynomial.mem_support_iff.mpr hne))
          rw [h0, zero_mul]
        · rw [ite_eq_right hb2, mul_zero]
    rw [hq, hmul_c] at hD2_c
    have h2p1_ne : (2 : Poly4) * MvPolynomial.pderiv 1 θ ≠ 0 := by
      rw [show (2 : Poly4) = MvPolynomial.C (2 : BaseField) from rfl]
      exact mul_ne_zero (by simpa using Koala7000.StaticDiff.two_ne_zero_baseField) hp1_ne
    have hcq_ne : coeff2_1 q ≠ 0 := fun h0 => h2p1_ne (by rw [← hD2_c, h0, mul_zero])
    have hmul_d := MvPolynomial.degreeOf_mul_eq (n := (1 : Fin 4)) hθ_irr.ne_zero hcq_ne
    rw [hD2_c] at hmul_d
    have h2d : ((2 : Poly4) * MvPolynomial.pderiv 1 θ).degreeOf 1 ≤ (MvPolynomial.pderiv 1 θ).degreeOf 1 := by
      rw [show (2 : Poly4) = MvPolynomial.C (2 : BaseField) from rfl]
      exact (MvPolynomial.degreeOf_mul_le 1 _ _).trans (by rw [MvPolynomial.degreeOf_C, zero_add])
    omega
  refine ⟨hcap_D2, hndvd, fun γ _ hθ0 => ?_⟩
  have hd := congrArg dX hθ0
  rw [Koala7000.StaticDiff.dX_zero, dX_eval, Fin.sum_univ_four] at hd
  have hp2 : MvPolynomial.pderiv 2 θ = 0 := by
    ext m; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
    by_cases hm : m + Finsupp.single 2 1 ∈ θ.support
    · have := hE0 _ hm; simp at this
    · rw [MvPolynomial.notMem_support_iff.mp hm]; simp
  have hd3 : dX (jetPoint M F γ 3) = 0 := dX_C (algebraMap K L (M.label γ))
  have hd0 : dX (jetPoint M F γ 0) = jetPoint M F γ 1 :=
    Koala7000.StaticDiff.dX_algebraMap (liftPoly (F.scalar γ))
  have hd1 : dX (jetPoint M F γ 1) = 2 * jetPoint M F γ 2 := by
    have h1 := Koala7000.StaticDiff.dX_algebraMap (liftPoly (F.scalar γ)).derivative
    have h2 := congrArg (algebraMap (Polynomial L) BaseField) (Koala7000.StaticDiff.two_mul_hasse2 (liftPoly (F.scalar γ)))
    simpa [jetPoint, map_mul, map_ofNat] using h1.trans h2.symm
  rw [hp2, hd3, hd0, hd1] at hd
  simp only [map_zero, zero_mul, mul_zero, add_zero] at hd
  unfold D2
  simp only [map_add, map_mul, map_ofNat, MvPolynomial.eval_X]
  linear_combination hd

/-- Helper: iterate `cofactor_mem_triWeightedAmbient` `n` times to bound `n * exactCaps k θ`. -/
private lemma cofactor_pow_bounds {k : ℕ} (hk : 2 ≤ k) {θ : Source2}
    (hθ1 : Koala7000.Anchor25Q.IsOnePole θ) (hθne : θ ≠ 0) :
    ∀ (n D w u A W : ℕ) (Q : Source2),
      Koala7000.Anchor25Q.IsOnePole Q → Q ≠ 0 →
      θ ^ n * Q ∈ Koala7000.Plucker.TriWeightedAmbient D w w u A 0 k W →
      n * (Koala7000.Anchor25Q.exactCaps k θ).1 ≤ D ∧
      n * (Koala7000.Anchor25Q.exactCaps k θ).2.1 ≤ w ∧
      n * (Koala7000.Anchor25Q.exactCaps k θ).2.2.1 ≤ u ∧
      n * (Koala7000.Anchor25Q.exactCaps k θ).2.2.2.1 ≤ A ∧
      n * (Koala7000.Anchor25Q.exactCaps k θ).2.2.2.2 < W := by
  rcases hcaps : Koala7000.Anchor25Q.exactCaps k θ with ⟨d, r, h, a, H⟩
  intro n
  induction n with
  | zero =>
    intro D w u A W Q hQ1 hQne hmem
    simp only [zero_mul, Nat.zero_le, true_and]
    rw [pow_zero, one_mul] at hmem
    by_contra hW0; have hWz : W = 0 := by omega
    apply hQne
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a0; apply MvPolynomial.ext; intro s
    change Koala6971.Order2.coeffAt2 Q e a0 s = 0
    exact hmem e a0 s (fun hc => by
      have hW' := hc.2.2
      rw [hWz, zero_add] at hW'
      simp only [Koala6971.Order2.grade2, Koala6971.Order2.jetOrder2, Fin.sum_univ_three] at hW'
      have h2k : (e 0 + e 1 + e 2) * 2 ≤ (e 0 + e 1 + e 2) * k := Nat.mul_le_mul_left _ hk
      omega)
  | succ n ih =>
    intro D w u A W Q hQ1 hQne hmem
    have hmul : θ * (θ ^ n * Q) ∈ Koala7000.Plucker.TriWeightedAmbient D w w u A 0 k W := by
      rwa [← mul_assoc, ← pow_succ']
    have h1p_rest : Koala7000.Anchor25Q.IsOnePole (θ ^ n * Q) := by
      have h1p_pow : ∀ m, Koala7000.Anchor25Q.IsOnePole (θ ^ m) := by
        intro m; induction m with
        | zero =>
          rw [pow_zero, show (1 : Source2) = Koala7000.Anchor25Q.ofPoly4 1 from (map_one _).symm]
          exact Koala7000.Anchor25Q.isOnePole_ofPoly4 1
        | succ m ihm => rw [pow_succ]; exact Koala7000.Anchor25Q.isOnePole_mul ihm hθ1
      exact Koala7000.Anchor25Q.isOnePole_mul (h1p_pow n) hQ1
    have hne_rest : θ ^ n * Q ≠ 0 := mul_ne_zero (pow_ne_zero n hθne) hQne
    have hstep := Koala7000.Anchor25Q.cofactor_mem_triWeightedAmbient hk hθ1 hθne h1p_rest hne_rest hmul
    rw [hcaps] at hstep
    obtain ⟨hd, hr, hh, ha, hH, hmem_rest⟩ := hstep
    obtain ⟨hdn, hrn, hhn, han, hHn⟩ := ih (D - d) (w - r) (u - h) (A - a) (W - H) Q hQ1 hQne hmem_rest
    dsimp only at hdn hrn hhn han hHn ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · rw [Nat.succ_mul]; omega
    · rw [Nat.succ_mul]; omega
    · rw [Nat.succ_mul]; omega
    · rw [Nat.succ_mul]; omega

/-- Helper: clear `Polynomial L`-denominators and content of any nonzero `θ : Poly4` into a primitive
`IsOnePole` `θ0 : Source2` with `sourceToPoly4 θ0 = C c * θ` (`c ≠ 0`). -/
private lemma exists_primitive_source2_of_poly4 {θ : Poly4} (hθ_ne : θ ≠ 0) :
    ∃ (θ0 : Source2) (c : BaseField),
      c ≠ 0 ∧ Koala7000.Anchor25Q.IsOnePole θ0 ∧ Koala7000.Anchor25Q.IsPrimitiveX θ0 ∧
      sourceToPoly4 θ0 = MvPolynomial.C c * θ := by
  classical
  let inc : Polynomial L →+* BaseField := algebraMap (Polynomial L) BaseField
  -- Clear denominators on `θ.support`:
  have hclear : ∀ S : Finset (Fin 4 →₀ ℕ),
      ∃ (d : Polynomial L) (Q0 : MvPolynomial (Fin 4) (Polynomial L)),
        d ≠ 0 ∧ ∀ m ∈ S, inc d * θ.coeff m = inc (Q0.coeff m) := by
    intro S; induction S using Finset.induction_on with
    | empty => exact ⟨1, 0, one_ne_zero, fun _ h => by simp at h⟩
    | insert m0 S hm0 ih =>
      obtain ⟨d1, Q1, hd1, h1⟩ := ih
      obtain ⟨a0, b0, hb0_mem, hq0⟩ := IsFractionRing.div_surjective (A := Polynomial L) (θ.coeff m0)
      have hb0 : b0 ≠ 0 := nonZeroDivisors.ne_zero hb0_mem
      refine ⟨d1 * b0, MvPolynomial.C b0 * Q1 + MvPolynomial.monomial m0 (d1 * a0 - b0 * Q1.coeff m0),
        mul_ne_zero hd1 hb0, fun m hm => ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hmS
      · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, ite_eq_left rfl]
        have hba : inc b0 * θ.coeff m = inc a0 := by
          rw [← hq0, mul_div_cancel₀ _ ((map_ne_zero_iff inc (IsFractionRing.injective (Polynomial L) BaseField)).mpr hb0)]
        simp only [map_mul, map_add, map_sub]; linear_combination inc d1 * hba
      · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
          ite_eq_right (fun h : m0 = m => hm0 (h ▸ hmS)), add_zero, map_mul, map_mul]
        linear_combination inc b0 * h1 m hmS
  obtain ⟨d, Q0, hd_ne, hQ0⟩ := hclear θ.support
  -- Restrict `Q0` to `θ.support`:
  let Q1 : MvPolynomial (Fin 4) (Polynomial L) := ∑ m ∈ θ.support, MvPolynomial.monomial m (Q0.coeff m)
  have hQ1_eq : MvPolynomial.map inc Q1 = MvPolynomial.C (inc d) * θ := by
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    dsimp only [Q1]; rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ θ.support
    · rw [Finset.sum_eq_single m (fun _ _ h => ite_eq_right h) (fun h => (h hm).elim), ite_eq_left rfl, hQ0 m hm]
    · rw [Finset.sum_eq_zero fun m' hm' => ite_eq_right (fun h : m' = m => hm (h ▸ hm')), map_zero,
        MvPolynomial.notMem_support_iff.mp hm, mul_zero]
  have hQ1_ne : Q1 ≠ 0 := fun h0 => mul_ne_zero
    ((map_ne_zero_iff MvPolynomial.C (MvPolynomial.C_injective (Fin 4) BaseField)).mpr
      ((map_ne_zero_iff inc (IsFractionRing.injective (Polynomial L) BaseField)).mpr hd_ne)) hθ_ne
    (by rw [← hQ1_eq, h0, map_zero])
  -- Divide out the `Polynomial L`-gcd `g` of all coefficients of `Q1`:
  let g : Polynomial L := Q1.support.gcd fun m => Q1.coeff m
  have hg_ne : g ≠ 0 := by
    obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.mpr hQ1_ne
    intro h0
    have hdvd : g ∣ Q1.coeff m0 := Finset.gcd_dvd hm0
    rw [h0, zero_dvd_iff] at hdvd
    exact MvPolynomial.mem_support_iff.mp hm0 hdvd
  have hdiv_all : ∀ m ∈ Q1.support, ∃ r : Polynomial L, Q1.coeff m = g * r := fun m hm => Finset.gcd_dvd hm
  choose rOf hrOf using hdiv_all
  let Q2 : MvPolynomial (Fin 4) (Polynomial L) := ∑ m ∈ Q1.support.attach, MvPolynomial.monomial m.1 (rOf m.1 m.2)
  have hQ1_fac : Q1 = MvPolynomial.C g * Q2 := by
    apply MvPolynomial.ext; intro m
    rw [MvPolynomial.coeff_C_mul]
    conv_rhs => dsimp only [Q2]; rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ Q1.support
    · rw [Finset.sum_eq_single ⟨m, hm⟩ (fun a _ h => ite_eq_right fun heq => h (Subtype.ext heq))
        (fun h => (h (Finset.mem_attach _ _)).elim), ite_eq_left rfl, hrOf m hm]
    · rw [Finset.sum_eq_zero fun a _ => ite_eq_right fun (heq : a.1 = m) => hm (heq ▸ a.2), mul_zero,
        MvPolynomial.notMem_support_iff.mp hm]
  have hQ2_prim : ∀ q : Polynomial L, Irreducible q → ∃ m, ¬ (q ∣ Q2.coeff m) := by
    intro q hq_irr; by_contra! hall
    have hqg_dvd : q * g ∣ g := by
      refine Finset.dvd_gcd fun m hm => ?_
      obtain ⟨r, hr⟩ := hall m
      have hcm : Q1.coeff m = g * Q2.coeff m := by rw [hQ1_fac, MvPolynomial.coeff_C_mul]
      exact ⟨r, by rw [hcm, hr]; ring⟩
    obtain ⟨u, hu⟩ := hqg_dvd
    have h1 : q * u = 1 := mul_right_cancel₀ hg_ne (by linear_combination hu.symm)
    exact hq_irr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨u, h1⟩)
  let θ0 : Source2 := Koala7000.Anchor25Q.ofPoly4 Q2
  have hθ0_1p : Koala7000.Anchor25Q.IsOnePole θ0 := Koala7000.Anchor25Q.isOnePole_ofPoly4 Q2
  have hto4 : Koala7000.Anchor25Q.toPoly4 θ0 = Q2 := Koala7000.Anchor25Q.toPoly4_ofPoly4 Q2
  have hθ0_prim : Koala7000.Anchor25Q.IsPrimitiveX θ0 := by
    refine ⟨fun h0 => hQ1_ne (by rw [hQ1_fac, ← hto4, h0, map_zero, mul_zero]), fun q hq_irr ⟨R, hR⟩ => ?_⟩
    obtain ⟨m, hm_ndvd⟩ := hQ2_prim q hq_irr
    apply hm_ndvd
    rw [← hto4, hR, MvPolynomial.coeff_C_mul]
    exact dvd_mul_right q (R.coeff m)
  have hg_inc_ne : inc g ≠ 0 := (map_ne_zero_iff inc (IsFractionRing.injective (Polynomial L) BaseField)).mpr hg_ne
  have hd_inc_ne : inc d ≠ 0 := (map_ne_zero_iff inc (IsFractionRing.injective (Polynomial L) BaseField)).mpr hd_ne
  refine ⟨θ0, inc d / inc g, div_ne_zero hd_inc_ne hg_inc_ne, hθ0_1p, hθ0_prim, ?_⟩
  unfold sourceToPoly4; rw [hto4]
  have hmap_fac : MvPolynomial.map inc Q1 = MvPolynomial.C (inc g) * MvPolynomial.map inc Q2 := by
    rw [hQ1_fac, map_mul, MvPolynomial.map_C]
  rw [hQ1_eq] at hmap_fac
  have hC_ne : MvPolynomial.C (inc g) ≠ (0 : Poly4) :=
    (map_ne_zero_iff MvPolynomial.C (MvPolynomial.C_injective (Fin 4) BaseField)).mpr hg_inc_ne
  apply mul_left_cancel₀ hC_ne
  rw [← hmap_fac, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hg_inc_ne]

/-- A regular quotient witness and the exceptional derivative together cover the
retained points of a moving positive-E prime. Each is coprime to the prime. -/
theorem anchor25q_partner_of_posE_prime {u del} (M : P1.ModelAt 34571 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 1609 ≤ M.overhead) (hhi : M.overhead ≤ 3375)
    {D8 w8 t8 u8 A8 W8 : ℕ} {P8 : Source2} (hP8_ne : P8 ≠ 0)
    (hP8_amb : P8 ∈ Koala7000.Plucker.TriWeightedAmbient D8 w8 t8 u8 A8 0 (b7000 + M.overhead.toNat) W8)
    (hD8 : D8 / 13 ≤ 24) (hw8 : w8 / 13 ≤ 7) (hu8 : u8 / 13 ≤ 3) (hA8 : A8 / 13 ≤ 3650) (hW8 : (W8 - 1) / 13 ≤ 3400000)
    {θ : Poly4} (hθ_irr : Irreducible θ)
    (hu_pos : 1 ≤ (exactClass3 θ).1.2.2) (ha_pos : 1 ≤ (exactClass3 θ).2)
    (hdvd13 : θ ^ 13 ∣ sourceToPoly4 P8) :
    ∃ G4 E4 : Poly4, ¬ (θ ∣ G4) ∧ ¬ (θ ∣ E4) ∧
      HasCap3 ((378, 106, 43), 4000000) G4 ∧ HasCap3 ((24, 7, 3), 3650) E4 ∧
      ((leClass3 (exactClass3 θ) ((5, 2, 1), 3650) ∧ HasCap3 ((5, 2, 1), 3650) E4) ∨ HasCap3 ((305, 96, 40), 4000000) G4) ∧
      ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) θ = 0 →
        MvPolynomial.eval (jetPoint M F γ) G4 = 0 ∨ MvPolynomial.eval (jetPoint M F γ) E4 = 0 := by
  obtain ⟨θ0, c, hc_ne, hθ0_1p, hθ0_prim, hθ0_eq⟩ := exists_primitive_source2_of_poly4 hθ_irr.ne_zero
  have hP8_1p : Koala7000.Anchor25Q.IsOnePole P8 :=
    Koala7000.Anchor25Q.isOnePole_of_rect (Koala7000.Plucker.triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hP8_amb)
  have hC_unit : IsUnit (MvPolynomial.C c : Poly4) := (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C
  have hθ0_irr : Irreducible (sourceToPoly4 θ0) := by
    rw [hθ0_eq]
    refine ⟨fun hu => hθ_irr.not_isUnit (isUnit_of_mul_isUnit_right hu), fun a b hab => ?_⟩
    have h1 : θ = (MvPolynomial.C c⁻¹ * a) * b := by
      have := congrArg (MvPolynomial.C c⁻¹ * ·) hab
      simpa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne] using this
    rcases hθ_irr.isUnit_or_isUnit h1 with hu1 | hu2
    · left; exact isUnit_of_mul_isUnit_right hu1
    · right; exact hu2
  have hθ0_ne : θ0 ≠ 0 := fun h0 => hθ0_irr.ne_zero (by rw [h0]; simp [sourceToPoly4])
  have hdvd13_0 : (sourceToPoly4 θ0) ^ 13 ∣ sourceToPoly4 P8 := by
    obtain ⟨q, hq⟩ := hdvd13
    refine ⟨MvPolynomial.C (c ^ 13)⁻¹ * q, ?_⟩
    rw [hq, hθ0_eq, mul_pow, ← map_pow]
    calc θ ^ 13 * q = (MvPolynomial.C (c ^ 13) * MvPolynomial.C (c ^ 13)⁻¹) * (θ ^ 13 * q) := by
          rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero 13 hc_ne), map_one, one_mul]
      _ = MvPolynomial.C (c ^ 13) * θ ^ 13 * (MvPolynomial.C (c ^ 13)⁻¹ * q) := by ring
  -- Pull `θ0^13 ∣ P8` down to `Source2` by applying `gauss_lemma_onePole` 13 times!
  have hpull : ∀ n : ℕ, ∀ M0 : Source2, Koala7000.Anchor25Q.IsOnePole M0 →
      (sourceToPoly4 θ0) ^ n ∣ sourceToPoly4 M0 →
      ∃ Q : Source2, Koala7000.Anchor25Q.IsOnePole Q ∧ M0 = θ0 ^ n * Q := by
    intro n; induction n with
    | zero => intro M0 h1 _; exact ⟨M0, h1, by simp⟩
    | succ n ih =>
      intro M0 hM1 hd
      have hd1 : sourceToPoly4 θ0 ∣ sourceToPoly4 M0 := (dvd_pow_self _ (Nat.succ_ne_zero n)).trans hd
      obtain ⟨Q1, hQ1_1p, hM0_eq⟩ := Koala7000.Anchor25Q.gauss_lemma_onePole hθ0_1p hM1 hθ0_prim hd1
      have hdn : (sourceToPoly4 θ0) ^ n ∣ sourceToPoly4 Q1 := by
        obtain ⟨q, hq⟩ := hd
        have hmap : sourceToPoly4 M0 = sourceToPoly4 θ0 * sourceToPoly4 Q1 := by
          rw [hM0_eq]; unfold sourceToPoly4; rw [map_mul, map_mul]
        rw [hmap, pow_succ', mul_assoc] at hq
        exact ⟨q, mul_left_cancel₀ hθ0_irr.ne_zero hq⟩
      obtain ⟨Q2, hQ2_1p, hQ1_eq⟩ := ih Q1 hQ1_1p hdn
      exact ⟨Q2, hQ2_1p, by rw [hM0_eq, hQ1_eq, pow_succ', mul_assoc]⟩
  obtain ⟨Q13, hQ13_1p, hP8_fac⟩ := hpull 13 P8 hP8_1p hdvd13_0
  have hQ13_ne : Q13 ≠ 0 := fun h0 => hP8_ne (by rw [hP8_fac, h0, mul_zero])
  have hP8_amb' : θ0 ^ 13 * Q13 ∈ Koala7000.Plucker.TriWeightedAmbient D8 w8 w8 u8 A8 0 (b7000 + M.overhead.toNat) W8 := by
    intro e a s hcond
    rw [← hP8_fac]
    refine hP8_amb e a s fun hc => hcond ⟨⟨hc.1.1, by have := hc.1.2.2.2; omega, hc.1.2.2.1, hc.1.2.2.2⟩, hc.2.1, hc.2.2⟩
  have hk2 : 2 ≤ b7000 + M.overhead.toNat := by unfold b7000; omega
  obtain ⟨h13d, h13r, h13h, h13a, h13H⟩ := cofactor_pow_bounds hk2 hθ0_1p hθ0_ne 13 D8 w8 u8 A8 W8 Q13 hQ13_1p hQ13_ne hP8_amb'
  -- Check `d`, `h` (`u`), and `a` on `exactCaps` match `exactClass3 θ`:
  have hsupp_eq : (sourceToPoly4 θ0).support = θ.support := by
    rw [hθ0_eq]; ext m; simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul]
    exact ⟨right_ne_zero_of_mul, fun h => mul_ne_zero hc_ne h⟩
  have hsupp4 : (Koala7000.Anchor25Q.toPoly4 θ0).support = θ.support := by
    rw [← hsupp_eq]; unfold sourceToPoly4; ext m
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).symm
  have hsup_match : ∀ (f4 : (Fin 4 →₀ ℕ) → ℕ) (f5 : (Fin 5 →₀ ℕ) → ℕ),
      (∀ m5 : Fin 5 →₀ ℕ, f5 m5 = f4 (Finsupp.equivFunOnFinite.symm ![m5 0, m5 1, m5 2, m5 3])) →
      (∀ (m4 : Fin 4 →₀ ℕ) (a : ℕ), f4 m4 = f5 (Finsupp.equivFunOnFinite.symm ![m4 0, m4 1, m4 2, m4 3, a])) →
      (Koala7000.Anchor25Q.toPoly5 θ0).support.sup f5 = θ.support.sup f4 := fun f4 f5 h54 h45 => by
    apply le_antisymm
    · refine Finset.sup_le fun m5 hm5 => ?_
      let m4 : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m5 0, m5 1, m5 2, m5 3]
      have hm4 : m4 ∈ θ.support := by
        rw [← hsupp4, MvPolynomial.mem_support_iff]; intro h0
        have ha0 := congrArg (fun p : Polynomial L => p.coeff (m5 4)) h0
        rw [Polynomial.coeff_zero, Koala7000.Anchor25Q.coeff_toPoly4 hθ0_1p] at ha0
        rw [MvPolynomial.mem_support_iff, Koala7000.Anchor25Q.coeff_toPoly5 hθ0_1p] at hm5
        exact hm5 (by simpa [m4] using ha0)
      rw [h54 m5]; exact Finset.le_sup (f := f4) hm4
    · refine Finset.sup_le fun m4 hm4 => ?_
      rw [← hsupp4, MvPolynomial.mem_support_iff] at hm4
      obtain ⟨a, ha⟩ : ∃ a, ((Koala7000.Anchor25Q.toPoly4 θ0).coeff m4).coeff a ≠ 0 := by
        by_contra! hall; exact hm4 (Polynomial.ext hall)
      let m5 : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m4 0, m4 1, m4 2, m4 3, a]
      have hm5 : m5 ∈ (Koala7000.Anchor25Q.toPoly5 θ0).support := by
        rw [MvPolynomial.mem_support_iff, Koala7000.Anchor25Q.coeff_toPoly5 hθ0_1p]
        rw [Koala7000.Anchor25Q.coeff_toPoly4 hθ0_1p] at ha
        simpa [m5] using ha
      rw [h45 m4 a]; exact Finset.le_sup (f := f5) hm5
  have hex_same_d : (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).1 = (exactClass3 θ).1.1 :=
    hsup_match (fun s => s 0 + s 1 + s 2) (fun s => s 0 + s 1 + s 2) (fun _ => rfl) (fun _ _ => rfl)
  have hex_same_u : (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.2.1 = (exactClass3 θ).1.2.2 :=
    hsup_match (fun s => s 2) (fun s => s 2) (fun _ => rfl) (fun _ _ => rfl)
  have hex_same_a : (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.2.2.1 = (exactClass3 θ).2 := by
    rw [exactClass3, MvPolynomial.degreeOf_eq_sup]
    exact hsup_match (fun s => s 3) (fun s => s 3) (fun _ => rfl) (fun _ _ => rfl)
  have pull : ∀ R : Source2, ¬ (sourceToPoly4 θ0 ∣ sourceToPoly4 R) → ¬ (θ ∣ sourceToPoly4 R) := by
    intro R hR hd
    apply hR
    obtain ⟨q, hq⟩ := hd
    exact ⟨MvPolynomial.C c⁻¹ * q, by
      rw [hq, hθ0_eq]
      calc θ * q = (MvPolynomial.C c * MvPolynomial.C c⁻¹) * (θ * q) := by
            rw [← map_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul]
        _ = MvPolynomial.C c * θ * (MvPolynomial.C c⁻¹ * q) := by ring⟩
  have hex_same_r : (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.1 =
      θ.support.sup (fun m => m 1 + 2 * m 2) :=
    hsup_match (fun s => s 1 + 2 * s 2) (fun s => s 1 + 2 * s 2) (fun _ => rfl) (fun _ _ => rfl)
  by_cases narrow : (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).1 ≤ 5 ∧ (Koala7000.Anchor25Q.exactCaps (b7000 + M.overhead.toNat) θ0).2.1 ≤ 2
  · have hb_eq : Koala7000.Anchor25QCert.b7000 = b7000 := rfl
    obtain ⟨G, E, hG_1p, hE_1p, hG_ndvd, hE_ndvd, hG_amb, hE_amb, hG_van⟩ :=
      Koala7000.Anchor25Q.anchor_25q_7000 M F hlo hhi hθ0_1p hθ0_prim hθ0_irr
        (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega)
        (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; exact narrow)
    have sharp : leClass3 (exactClass3 θ) ((5, 2, 1), 3650) := by
      have h : θ.support.sup (fun m => m 1 + 2 * m 2) ≤ 2 := hex_same_r ▸ narrow.2
      have h2 : (exactClass3 θ).1.2.1 ≤ 2 := by
        refine Finset.sup_le fun m hm => ?_
        have hm' : m 1 + 2 * m 2 ≤ 2 := (Finset.le_sup (f := fun n => n 1 + 2 * n 2) hm).trans h
        omega
      have h3 : (exactClass3 θ).1.2.2 ≤ 1 := by
        refine Finset.sup_le fun m hm => ?_
        have hm' : m 1 + 2 * m 2 ≤ 2 := (Finset.le_sup (f := fun n => n 1 + 2 * n 2) hm).trans h
        omega
      exact ⟨⟨by change (exactClass3 θ).1.1 ≤ 5; omega, h2, h3⟩,
        by change (exactClass3 θ).2 ≤ 3650; omega⟩
    have capE : HasCap3 ((5, 2, 1), 3650) (sourceToPoly4 E) := sourceToPoly4_hasCap3 hE_amb
    refine ⟨sourceToPoly4 G, sourceToPoly4 E, pull G hG_ndvd, pull E hE_ndvd,
      sourceToPoly4_hasCap3 hG_amb, hasCap3_mono capE ⟨⟨by decide, by decide, by decide⟩, le_rfl⟩,
      Or.inl ⟨sharp, capE⟩, ?_⟩
    intro γ hγ hθ0
    have hev0 : evalAt2 θ0 (M.label γ) (F.scalar γ) = 0 := by
      apply IsFractionRing.injective (Polynomial L) BaseField
      rw [map_zero, ← aeval_jetPoint_sourceToPoly4 M F γ hθ0_1p, hθ0_eq]
      change MvPolynomial.eval (jetPoint M F γ) (MvPolynomial.C c * θ) = 0
      rw [map_mul, hθ0, mul_zero]
    rcases hG_van γ hγ hev0 with hG | hE
    · left
      change MvPolynomial.aeval (jetPoint M F γ) (sourceToPoly4 G) = 0
      rw [aeval_jetPoint_sourceToPoly4 M F γ hG_1p, hG, map_zero]
    · right
      change MvPolynomial.aeval (jetPoint M F γ) (sourceToPoly4 E) = 0
      rw [aeval_jetPoint_sourceToPoly4 M F γ hE_1p, hE, map_zero]
  · have hb_eq : Koala7000.Anchor25QMinorCert.b7000 = b7000 := rfl
    obtain ⟨G, E, hG_1p, hE_1p, hG_ndvd, hE_ndvd, hG_amb, hE_amb, hG_van⟩ :=
      Koala7000.Anchor25Q.Minor.anchor_25q_7000 M F hlo hhi hθ0_1p hθ0_prim hθ0_irr
        (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega)
        (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; omega) (by rw [hb_eq]; exact narrow)
    have capG : HasCap3 ((305, 96, 40), 4000000) (sourceToPoly4 G) := sourceToPoly4_hasCap3 hG_amb
    refine ⟨sourceToPoly4 G, sourceToPoly4 E, pull G hG_ndvd, pull E hE_ndvd,
      hasCap3_mono capG ⟨⟨by decide, by decide, by decide⟩, le_rfl⟩, sourceToPoly4_hasCap3 hE_amb,
      Or.inr capG, ?_⟩
    intro γ hγ hθ0
    have hev0 : evalAt2 θ0 (M.label γ) (F.scalar γ) = 0 := by
      apply IsFractionRing.injective (Polynomial L) BaseField
      rw [map_zero, ← aeval_jetPoint_sourceToPoly4 M F γ hθ0_1p, hθ0_eq]
      change MvPolynomial.eval (jetPoint M F γ) (MvPolynomial.C c * θ) = 0
      rw [map_mul, hθ0, mul_zero]
    rcases hG_van γ hγ hev0 with hG | hE
    · left
      change MvPolynomial.aeval (jetPoint M F γ) (sourceToPoly4 G) = 0
      rw [aeval_jetPoint_sourceToPoly4 M F γ hG_1p, hG, map_zero]
    · right
      change MvPolynomial.aeval (jetPoint M F γ) (sourceToPoly4 E) = 0
      rw [aeval_jetPoint_sourceToPoly4 M F γ hE_1p, hE, map_zero]

/-! ### Computable 10-Stage Ladder Budget & Guards (`ladderGuardsBool`, `ladderBoundNat`) -/

/-- Structural recursion helper for `ladderCur`. -/
def ladderCurAux (ones : Fin 9 → BankRow) : ℕ → Class3
  | 0 => (((ones 0).D, (ones 0).t, (ones 0).u), (ones 0).A)
  | j + 1 =>
    let prev := ladderCurAux ones j
    if hj : j + 1 < 9 then
      let r := ones ⟨j + 1, hj⟩
      let d := r.g + 1
      ((min prev.1.1 (r.D / d), min prev.1.2.1 (r.t / d), min prev.1.2.2 (r.u / d)), min prev.2 (r.A / d))
    else prev

/-- Stage caps sequence `cur : Fin 9 → Class3` along the 9 one-pole rows `ones 0..8`. -/
def ladderCur (ones : Fin 9 → BankRow) (j : Fin 9) : Class3 := ladderCurAux ones j.1

private lemma ladderCur_zero (ones : Fin 9 → BankRow) (h0 : 0 < 9) :
    ladderCur ones ⟨0, h0⟩ = (((ones 0).D, (ones 0).t, (ones 0).u), (ones 0).A) := rfl

private lemma ladderCur_succ (ones : Fin 9 → BankRow) (j : ℕ) (hj : j + 1 < 9) :
    ladderCur ones ⟨j + 1, hj⟩ =
      ((min (ladderCur ones ⟨j, by omega⟩).1.1 ((ones ⟨j + 1, hj⟩).D / ((ones ⟨j + 1, hj⟩).g + 1)),
        min (ladderCur ones ⟨j, by omega⟩).1.2.1 ((ones ⟨j + 1, hj⟩).t / ((ones ⟨j + 1, hj⟩).g + 1)),
        min (ladderCur ones ⟨j, by omega⟩).1.2.2 ((ones ⟨j + 1, hj⟩).u / ((ones ⟨j + 1, hj⟩).g + 1))),
       min (ladderCur ones ⟨j, by omega⟩).2 ((ones ⟨j + 1, hj⟩).A / ((ones ⟨j + 1, hj⟩).g + 1))) := by
  simp only [ladderCur, ladderCurAux, dite_eq_left hj]

/-- Separate budgets for regular points and the derivative locus. -/
def regularCap : Class3 := ((378, 106, 43), 4000000)
def exceptionCap : Class3 := ((24, 7, 3), 3650)
def narrowInputCap : Class3 := ((5, 2, 1), 3650)
def smallRegularCap : Class3 := ((305, 96, 40), 4000000)


/-! ### Separating the first discharged primes from the remaining prime factors -/

abbrev TailBand := Cap3 × Cap3

/-- An adaptive cover of the three residual degrees. -/
inductive GradePartition
  | leaf
  | d (atD : ℕ) (l r : GradePartition)
  | t (atT : ℕ) (l r : GradePartition)
  | u (atU : ℕ) (l r : GradePartition)

private def splitBands : GradePartition → Cap3 → Cap3 → List TailBand
  | .leaf, a, b =>
    [((max a.1 (max a.2.1 a.2.2), max a.2.1 a.2.2, a.2.2),
      (b.1, min b.1 b.2.1, min b.1 (min b.2.1 b.2.2)))]
  | .d k l r, a, b =>
    splitBands l a (k,b.2) ++ splitBands r (k+1,a.2) b
  | .t k l r, a, b =>
    splitBands l a (b.1,k,b.2.2) ++ splitBands r (a.1,k+1,a.2.2) b
  | .u k l r, a, b =>
    splitBands l a (b.1,b.2.1,k) ++ splitBands r (a.1,a.2.1,k+1) b

private theorem splitBands_cover (g : GradePartition) (x a b : Cap3) (hx : Chamber3 x)
    (hl : leCap3 a x) (hh : leCap3 x b) :
    ∃ p ∈ splitBands g a b, leCap3 p.1 x ∧ leCap3 x p.2 := by
  induction g generalizing a b with
  | leaf =>
    rw [splitBands]
    refine ⟨_,List.mem_singleton_self _,?_⟩
    dsimp only [leCap3,Chamber3] at *
    omega
  | d k l r ihl ihr =>
    rw [splitBands]
    by_cases he : x.1 ≤ k
    · obtain ⟨p,hp,h⟩ := ihl a (k,b.2) hl ⟨he,hh.2⟩
      exact ⟨p,List.mem_append_left _ hp,h⟩
    · obtain ⟨p,hp,h⟩ := ihr (k+1,a.2) b ⟨by omega,hl.2⟩ hh
      exact ⟨p,List.mem_append_right _ hp,h⟩
  | t k l r ihl ihr =>
    rw [splitBands]
    by_cases he : x.2.1 ≤ k
    · obtain ⟨p,hp,h⟩ := ihl a (b.1,k,b.2.2) hl ⟨hh.1,he,hh.2.2⟩
      exact ⟨p,List.mem_append_left _ hp,h⟩
    · obtain ⟨p,hp,h⟩ := ihr (a.1,k+1,a.2.2) b ⟨hl.1,Nat.lt_of_not_ge he,hl.2.2⟩ hh
      exact ⟨p,List.mem_append_right _ hp,h⟩
  | u k l r ihl ihr =>
    rw [splitBands]
    by_cases he : x.2.2 ≤ k
    · obtain ⟨p,hp,h⟩ := ihl a (b.1,b.2.1,k) hl ⟨hh.1,hh.2.1,he⟩
      exact ⟨p,List.mem_append_left _ hp,h⟩
    · obtain ⟨p,hp,h⟩ := ihr (a.1,a.2.1,k+1) b ⟨hl.1,hl.2.1,Nat.lt_of_not_ge he⟩ hh
      exact ⟨p,List.mem_append_right _ hp,h⟩

private def gradeSplit0 : GradePartition :=
  (.u 1 (.d 8 (.t 1 (.u 0 (.t 0 .leaf .leaf) (.d 4 .leaf .leaf)) (.t 3 (.u 0 .leaf (.t 2 .leaf .leaf)) (.u 0 .leaf .leaf))) (.t 3 (.u 0 (.t 1 .leaf .leaf) (.d 15 .leaf .leaf)) (.d 15 (.u 0 .leaf .leaf) (.d 27 .leaf .leaf)))) (.d 13 (.t 3 (.d 6 (.t 2 (.d 3 (.d 2 .leaf .leaf) (.d 4 .leaf .leaf)) (.d 4 (.d 3 .leaf .leaf) .leaf)) (.d 9 (.t 2 .leaf .leaf) (.t 2 .leaf .leaf))) (.t 5 (.d 7 (.t 4 (.d 5 .leaf .leaf) .leaf) (.u 2 (.d 10 .leaf .leaf) .leaf)) (.u 2 (.d 9 .leaf .leaf) (.d 9 .leaf .leaf)))) (.t 5 (.d 18 (.t 3 (.t 2 .leaf .leaf) (.t 4 .leaf .leaf)) (.t 3 (.t 2 .leaf .leaf) (.d 28 .leaf .leaf))) (.d 21 (.t 7 (.d 17 .leaf .leaf) (.d 17 .leaf .leaf)) (.t 8 (.d 36 .leaf .leaf) (.d 36 .leaf .leaf))))))

private def gradeSplit1 : GradePartition :=
  (.u 1 (.d 8 (.t 1 (.u 0 .leaf .leaf) (.t 3 (.t 2 .leaf .leaf) .leaf)) (.t 3 (.d 13 (.t 1 .leaf .leaf) (.t 1 .leaf .leaf)) (.d 16 .leaf .leaf))) (.d 13 (.t 3 (.d 6 (.t 2 .leaf .leaf) (.t 2 .leaf .leaf)) (.t 5 (.d 7 .leaf .leaf) (.d 9 .leaf .leaf))) (.t 5 (.d 19 (.t 3 .leaf .leaf) (.t 3 .leaf .leaf)) (.d 22 (.t 7 (.t 6 .leaf .leaf) .leaf) (.t 9 .leaf .leaf)))))

private def gradeSplit2 : GradePartition :=
  (.u 1 (.d 8 (.t 1 (.u 0 (.t 0 .leaf .leaf) (.d 4 .leaf .leaf)) (.t 3 (.u 0 .leaf (.t 2 .leaf .leaf)) (.u 0 .leaf .leaf))) (.t 3 (.d 13 (.u 0 .leaf .leaf) (.u 0 .leaf (.d 33 .leaf .leaf))) (.d 16 (.t 5 .leaf .leaf) (.t 6 .leaf .leaf)))) (.d 13 (.t 3 (.d 6 (.t 2 (.d 3 (.d 2 .leaf .leaf) (.d 4 .leaf .leaf)) (.d 4 (.d 3 .leaf .leaf) .leaf)) (.d 9 (.t 2 .leaf .leaf) (.t 2 .leaf .leaf))) (.t 5 (.d 7 (.u 2 (.d 5 .leaf .leaf) .leaf) (.u 2 (.d 10 .leaf .leaf) .leaf)) (.u 2 (.d 9 .leaf .leaf) (.d 9 .leaf .leaf)))) (.t 5 (.d 19 (.t 3 (.d 16 .leaf .leaf) (.u 2 .leaf .leaf)) (.d 24 (.t 3 .leaf .leaf) (.t 3 .leaf .leaf))) (.d 22 (.t 7 (.u 2 .leaf (.t 6 .leaf .leaf)) (.u 3 .leaf .leaf)) (.t 8 (.d 32 .leaf .leaf) (.u 4 .leaf .leaf))))))

private def gradeSplit3 : GradePartition :=
  (.u 1 (.d 9 (.t 1 (.u 0 (.d 4 .leaf .leaf) (.d 4 .leaf .leaf)) (.t 3 (.u 0 .leaf (.d 5 .leaf .leaf)) (.d 6 .leaf .leaf))) (.t 3 (.d 15 (.u 0 .leaf .leaf) (.t 1 .leaf .leaf)) (.d 18 (.t 5 .leaf .leaf) (.t 8 .leaf .leaf)))) (.d 14 (.t 4 (.d 6 (.t 2 (.d 3 (.d 2 .leaf .leaf) (.d 4 .leaf .leaf)) (.t 3 (.d 4 (.d 3 .leaf .leaf) .leaf) (.d 4 .leaf .leaf))) (.d 9 (.t 2 .leaf (.t 3 .leaf .leaf)) (.t 3 (.t 2 .leaf .leaf) .leaf))) (.t 6 (.d 8 (.u 2 .leaf .leaf) (.u 2 .leaf .leaf)) (.u 3 (.d 10 .leaf .leaf) .leaf))) (.t 5 (.d 20 (.t 3 (.d 17 .leaf .leaf) (.d 17 .leaf .leaf)) (.d 25 (.t 3 .leaf .leaf) (.t 3 .leaf .leaf))) (.d 24 (.t 7 (.u 3 (.d 19 .leaf .leaf) .leaf) (.u 3 .leaf .leaf)) (.t 8 (.u 3 .leaf .leaf) (.d 35 .leaf .leaf))))))

private def gradeSplit4 : GradePartition :=
 (.t 4 (.d 15 (.u 1 (.u 0 (.d 4 (.t 1 (.t 0 .leaf .leaf) .leaf) (.t 1 .leaf .leaf)) (.d 8 (.t 2 (.d 4 .leaf .leaf) .leaf) (.t 2 .leaf .leaf))) (.d 8 (.u 3 (.t 2 (.d 5 .leaf .leaf) (.u 2 (.d 5 .leaf .leaf) .leaf)) .leaf) (.u 3 (.t 2 .leaf (.u 2 .leaf .leaf)) .leaf))) (.u 1 (.d 43 (.d 35 (.u 0 .leaf (.d 21 .leaf .leaf)) .leaf) .leaf) (.d 26 (.u 2 .leaf .leaf) (.d 34 .leaf .leaf)))) (.d 18 (.u 1 (.t 11 (.t 9 (.d 11 (.t 7 .leaf .leaf) .leaf) .leaf) .leaf) (.t 13 (.t 7 (.u 5 (.d 11 (.u 2 .leaf .leaf) (.u 2 .leaf .leaf)) .leaf) (.u 3 (.t 11 .leaf .leaf) .leaf)) .leaf)) (.u 1 (.t 8 (.d 28 .leaf .leaf) (.d 28 .leaf .leaf)) (.t 8 (.d 28 (.u 5 (.u 2 .leaf (.t 6 .leaf .leaf)) .leaf) (.u 3 (.d 36 .leaf .leaf) (.d 36 .leaf .leaf))) (.d 36 (.u 3 (.t 11 .leaf .leaf) (.t 11 .leaf .leaf)) (.u 4 .leaf .leaf))))))

private def gradeSplit5 : GradePartition :=
 (.u 1 (.t 11 (.t 3 (.d 15 (.u 0 (.d 4 (.t 1 .leaf .leaf) (.t 1 .leaf .leaf)) (.d 8 (.t 1 .leaf .leaf) .leaf)) (.d 43 (.u 0 .leaf .leaf) .leaf)) (.d 18 (.t 9 (.t 5 (.d 11 .leaf .leaf) (.d 12 .leaf .leaf)) .leaf) (.d 44 (.t 5 .leaf (.d 26 .leaf .leaf)) .leaf))) .leaf) (.d 16 (.t 5 (.t 3 (.d 9 (.u 2 (.d 5 .leaf .leaf) .leaf) (.u 2 .leaf .leaf)) (.u 3 (.d 10 (.u 2 .leaf .leaf) .leaf) (.d 10 .leaf .leaf))) (.t 13 (.u 3 (.t 11 (.t 7 (.d 11 .leaf .leaf) .leaf) .leaf) (.t 7 .leaf .leaf)) .leaf)) (.t 5 (.d 43 (.d 24 (.u 2 .leaf (.u 3 .leaf .leaf)) (.u 3 (.t 2 .leaf .leaf) .leaf)) .leaf) (.d 27 (.u 3 (.t 13 (.t 7 .leaf (.d 22 .leaf .leaf)) .leaf) (.t 8 (.d 22 .leaf .leaf) (.t 10 .leaf .leaf))) (.u 3 (.t 8 .leaf (.d 35 .leaf .leaf)) (.t 11 (.d 35 (.t 7 .leaf .leaf) .leaf) .leaf))))))

private def gradeSplit6 : GradePartition :=
 (.t 4 (.u 1 (.d 15 (.u 0 (.d 4 (.t 1 (.t 0 (.d 1 (.d 0 .leaf .leaf) (.d 2 .leaf .leaf)) .leaf) .leaf) (.t 1 (.d 7 .leaf (.d 11 .leaf .leaf)) (.d 10 .leaf .leaf))) (.d 8 (.t 2 (.d 4 (.t 1 (.d 2 (.d 1 .leaf .leaf) .leaf) .leaf) (.t 1 .leaf .leaf)) (.d 4 .leaf .leaf)) (.t 2 (.d 12 .leaf .leaf) .leaf))) (.d 44 (.d 23 (.u 0 (.t 1 .leaf .leaf) (.t 2 .leaf .leaf)) (.u 0 .leaf .leaf)) .leaf)) (.d 17 (.u 2 (.d 9 (.t 2 (.d 5 (.d 3 (.d 2 .leaf .leaf) (.d 4 .leaf .leaf)) (.d 7 .leaf .leaf)) (.d 6 (.t 3 (.d 4 .leaf .leaf) .leaf) (.t 3 .leaf .leaf))) (.d 13 (.t 2 .leaf .leaf) (.t 2 .leaf .leaf))) (.d 10 (.t 3 (.d 6 (.d 4 (.d 3 .leaf .leaf) (.d 5 .leaf .leaf)) (.d 8 (.d 7 .leaf .leaf) .leaf)) (.d 7 (.u 3 (.d 5 (.d 4 .leaf .leaf) .leaf) .leaf) (.u 3 (.d 8 .leaf .leaf) .leaf))) (.u 3 (.d 14 (.t 3 (.d 12 .leaf .leaf) .leaf) (.t 3 .leaf .leaf)) .leaf))) (.d 45 (.d 25 (.u 2 (.d 21 .leaf .leaf) (.d 21 (.u 3 (.t 3 .leaf .leaf) .leaf) (.u 3 .leaf .leaf))) (.u 2 (.d 39 .leaf .leaf) (.d 39 (.d 29 (.u 3 .leaf .leaf) (.u 3 .leaf .leaf)) .leaf))) .leaf))) (.d 19 (.u 2 (.t 13 (.t 10 (.u 1 (.t 6 (.d 12 (.u 0 .leaf .leaf) .leaf) (.d 13 .leaf .leaf)) (.t 6 (.d 12 (.d 8 .leaf .leaf) .leaf) (.d 13 (.t 7 .leaf .leaf) .leaf))) .leaf) .leaf) (.t 8 (.u 6 (.d 12 (.t 6 (.u 5 (.d 8 (.u 4 (.t 5 (.u 3 (.d 6 .leaf .leaf) .leaf) (.u 3 .leaf .leaf)) .leaf) (.u 3 (.t 5 .leaf .leaf) (.t 5 .leaf .leaf))) .leaf) (.u 5 (.u 3 (.d 9 (.t 7 .leaf .leaf) .leaf) (.d 9 .leaf .leaf)) .leaf)) (.t 6 (.u 5 (.u 3 (.d 16 (.t 5 .leaf .leaf) .leaf) (.d 16 .leaf .leaf)) .leaf) (.u 3 (.d 16 (.t 7 .leaf .leaf) .leaf) (.u 5 (.d 16 .leaf .leaf) .leaf)))) .leaf) (.t 14 (.u 6 (.d 14 (.t 12 (.u 3 (.t 11 (.d 11 .leaf .leaf) .leaf) (.t 11 (.u 5 (.d 11 .leaf .leaf) .leaf) .leaf)) .leaf) (.t 10 (.u 3 .leaf (.u 4 .leaf .leaf)) (.u 4 .leaf .leaf))) .leaf) .leaf))) (.u 2 (.t 8 (.d 45 (.d 27 (.u 1 (.t 6 .leaf .leaf) (.t 6 .leaf .leaf)) (.u 0 .leaf (.t 6 (.u 1 .leaf .leaf) (.d 32 .leaf .leaf)))) .leaf) (.d 30 (.u 0 .leaf (.t 13 (.d 25 .leaf .leaf) .leaf)) (.t 11 (.d 38 .leaf .leaf) (.d 43 .leaf .leaf)))) (.t 8 (.d 30 (.u 6 (.d 25 (.t 6 (.u 5 (.u 3 (.d 22 .leaf .leaf) (.d 22 .leaf .leaf)) .leaf) (.u 3 (.d 22 .leaf .leaf) (.u 5 (.d 22 .leaf .leaf) .leaf))) (.t 6 (.u 5 (.u 3 (.t 5 .leaf .leaf) (.t 5 .leaf .leaf)) .leaf) (.u 4 (.u 3 (.t 7 .leaf .leaf) .leaf) .leaf))) .leaf) (.u 6 (.d 38 (.t 6 (.u 5 (.u 3 .leaf .leaf) .leaf) (.u 4 (.u 3 .leaf .leaf) .leaf)) (.d 43 (.u 4 (.t 6 .leaf .leaf) .leaf) (.u 4 (.t 6 .leaf .leaf) .leaf))) (.d 43 .leaf .leaf))) (.d 38 (.t 11 (.u 4 (.d 25 (.u 3 (.d 22 .leaf .leaf) (.t 9 .leaf .leaf)) (.d 29 (.u 3 (.t 9 .leaf .leaf) .leaf) (.u 3 (.t 9 .leaf .leaf) (.d 32 .leaf .leaf)))) (.d 29 (.u 7 (.d 24 (.u 6 .leaf .leaf) (.u 5 .leaf .leaf)) .leaf) (.u 6 (.d 32 .leaf (.t 9 .leaf .leaf)) .leaf))) (.u 5 (.d 29 (.t 13 (.d 24 .leaf (.u 3 .leaf .leaf)) (.d 24 .leaf .leaf)) (.t 13 (.u 3 .leaf .leaf) (.u 3 .leaf (.t 15 .leaf .leaf)))) (.d 29 (.t 14 (.d 26 .leaf .leaf) .leaf) (.t 14 (.u 6 .leaf .leaf) .leaf)))) (.t 13 (.u 5 (.d 47 (.t 10 (.u 3 .leaf .leaf) (.u 3 .leaf (.d 43 .leaf .leaf))) (.t 10 .leaf (.u 3 .leaf .leaf))) (.d 47 (.t 11 (.u 6 .leaf .leaf) .leaf) (.t 11 .leaf .leaf))) (.u 5 (.d 47 (.u 4 .leaf .leaf) (.u 4 .leaf .leaf)) (.d 47 (.t 15 .leaf .leaf) (.t 15 .leaf (.u 7 .leaf .leaf))))))))))

private def gradeSplit7 : GradePartition :=
 (.t 4 (.u 1 (.d 15 (.u 0 (.d 4 (.t 1 (.t 0 (.d 1 (.d 0 .leaf .leaf) (.d 2 .leaf (.d 3 .leaf .leaf))) (.d 2 (.d 1 .leaf .leaf) .leaf)) (.t 2 .leaf .leaf)) (.t 1 (.d 10 (.d 6 (.t 0 .leaf .leaf) .leaf) .leaf) (.d 10 (.t 2 .leaf .leaf) .leaf))) (.d 8 (.t 2 (.d 4 (.t 1 (.d 2 (.d 1 .leaf .leaf) (.d 3 .leaf .leaf)) (.d 2 .leaf .leaf)) (.t 1 (.d 6 .leaf .leaf) .leaf)) (.d 4 .leaf .leaf)) (.t 2 (.d 12 .leaf .leaf) (.d 12 .leaf .leaf)))) (.d 44 (.d 23 (.u 0 (.t 1 .leaf .leaf) (.t 2 .leaf .leaf)) (.u 0 .leaf (.d 38 .leaf .leaf))) .leaf)) (.d 17 (.u 2 (.d 9 (.t 2 (.d 5 (.d 3 (.d 2 .leaf .leaf) (.d 4 .leaf .leaf)) (.d 7 .leaf .leaf)) (.d 6 (.t 3 (.d 4 .leaf .leaf) .leaf) (.t 3 .leaf .leaf))) (.d 13 (.t 2 .leaf (.t 3 .leaf .leaf)) (.t 2 .leaf .leaf))) (.d 10 (.u 3 (.d 6 (.t 3 (.d 4 (.d 3 .leaf .leaf) (.d 5 .leaf .leaf)) (.d 4 .leaf .leaf)) (.t 3 (.d 8 .leaf .leaf) (.d 8 .leaf .leaf))) (.d 7 .leaf .leaf)) (.u 3 (.d 14 (.t 3 .leaf .leaf) (.t 3 .leaf .leaf)) (.d 14 .leaf .leaf)))) (.d 45 (.d 25 (.u 2 (.d 21 .leaf .leaf) (.u 3 (.d 21 (.t 3 .leaf .leaf) .leaf) (.d 21 .leaf .leaf))) (.u 2 (.d 39 .leaf .leaf) (.d 31 (.u 3 .leaf .leaf) (.u 3 .leaf .leaf)))) .leaf))) (.d 19 (.u 1 (.t 13 (.t 7 (.d 12 (.u 0 .leaf (.t 5 .leaf .leaf)) (.u 0 .leaf .leaf)) (.d 13 .leaf .leaf)) .leaf) (.t 13 (.t 7 (.u 5 (.d 12 (.u 2 (.t 5 (.d 8 .leaf .leaf) (.d 9 .leaf .leaf)) (.u 3 (.t 5 (.d 8 (.d 6 .leaf .leaf) .leaf) (.d 9 (.t 6 (.d 7 .leaf .leaf) .leaf) (.t 6 .leaf .leaf))) (.t 5 (.d 8 .leaf .leaf) (.d 9 (.t 6 .leaf .leaf) (.t 6 .leaf .leaf))))) (.u 2 (.t 5 .leaf .leaf) (.u 3 (.t 5 (.d 16 .leaf .leaf) (.d 16 (.t 6 .leaf .leaf) .leaf)) (.t 6 (.d 16 (.t 5 .leaf .leaf) (.t 5 .leaf .leaf)) (.d 16 .leaf .leaf))))) (.d 12 .leaf .leaf)) (.u 3 (.d 13 (.t 11 (.u 2 (.t 8 .leaf .leaf) (.t 8 (.d 10 .leaf .leaf) (.t 10 .leaf .leaf))) .leaf) (.u 2 (.t 9 .leaf .leaf) (.t 9 (.d 16 .leaf .leaf) (.t 12 (.d 16 .leaf .leaf) .leaf)))) (.d 13 (.t 9 (.u 6 (.u 5 (.d 10 (.t 8 .leaf .leaf) (.t 8 .leaf .leaf)) .leaf) .leaf) (.u 6 (.t 12 (.u 4 .leaf .leaf) .leaf) .leaf)) (.t 9 (.u 6 (.u 5 (.d 16 (.t 8 .leaf .leaf) (.t 8 .leaf .leaf)) .leaf) .leaf) (.u 6 (.u 4 (.t 11 .leaf .leaf) (.t 11 .leaf .leaf)) .leaf))))) (.u 3 .leaf .leaf))) (.u 1 (.t 8 (.d 45 (.d 27 (.t 6 .leaf .leaf) (.t 6 .leaf .leaf)) .leaf) (.d 30 (.t 13 .leaf .leaf) (.t 11 .leaf .leaf))) (.t 8 (.d 30 (.u 3 (.t 6 (.u 2 (.d 25 .leaf .leaf) (.d 25 (.d 22 .leaf .leaf) (.t 5 .leaf .leaf))) (.u 2 (.d 25 .leaf .leaf) (.d 25 (.d 22 .leaf .leaf) (.t 7 .leaf .leaf)))) (.u 6 (.d 25 (.t 6 (.u 5 (.d 22 .leaf .leaf) .leaf) (.u 4 (.d 22 .leaf .leaf) (.d 22 .leaf .leaf))) (.t 6 (.u 5 (.t 5 .leaf .leaf) .leaf) (.u 4 (.t 7 .leaf .leaf) (.t 7 .leaf .leaf)))) .leaf)) (.u 3 (.d 49 (.u 2 (.d 43 (.t 6 .leaf .leaf) .leaf) (.d 36 (.t 6 .leaf .leaf) (.t 6 .leaf .leaf))) .leaf) (.d 38 (.u 6 (.t 6 (.u 5 (.u 4 .leaf .leaf) .leaf) (.u 4 (.t 7 .leaf .leaf) (.d 34 .leaf .leaf))) .leaf) (.d 47 (.u 6 (.t 5 .leaf (.u 4 .leaf (.t 7 .leaf .leaf))) .leaf) (.u 5 .leaf .leaf))))) (.d 38 (.u 3 (.t 14 (.d 25 (.u 2 .leaf (.t 10 (.d 22 .leaf .leaf) (.t 12 .leaf .leaf))) (.t 10 (.u 2 .leaf (.d 29 (.t 9 .leaf .leaf) (.d 32 .leaf .leaf))) (.u 2 .leaf (.d 32 (.t 12 .leaf .leaf) .leaf)))) (.d 29 .leaf .leaf)) (.t 11 (.d 25 (.u 6 (.u 4 (.d 22 (.t 9 .leaf .leaf) (.t 9 .leaf .leaf)) (.d 22 .leaf (.t 9 .leaf .leaf))) .leaf) (.u 5 (.d 32 (.t 9 (.u 4 (.d 27 .leaf .leaf) .leaf) (.u 4 (.d 29 (.t 10 .leaf .leaf) .leaf) (.d 29 .leaf .leaf))) (.u 4 (.t 9 .leaf (.t 10 .leaf .leaf)) (.t 9 .leaf .leaf))) (.d 32 (.t 9 .leaf (.d 29 .leaf .leaf)) (.t 9 .leaf .leaf)))) (.d 29 (.t 13 (.u 5 (.d 24 .leaf (.u 4 .leaf .leaf)) (.d 24 .leaf .leaf)) (.u 5 (.d 24 .leaf (.t 15 .leaf .leaf)) (.d 26 .leaf .leaf))) (.t 14 (.u 5 (.u 4 (.d 34 .leaf .leaf) (.d 34 .leaf .leaf)) (.d 34 .leaf .leaf)) (.u 5 (.d 34 .leaf .leaf) (.d 34 .leaf .leaf)))))) (.u 4 (.t 11 (.u 2 .leaf (.d 47 (.u 3 .leaf (.d 41 .leaf .leaf)) (.u 3 .leaf .leaf))) (.u 2 .leaf (.d 47 (.t 14 (.u 3 .leaf (.d 43 .leaf .leaf)) .leaf) (.t 14 (.u 3 .leaf .leaf) .leaf)))) (.t 13 (.d 47 (.t 10 (.u 5 .leaf .leaf) (.u 5 (.d 43 .leaf .leaf) (.d 43 .leaf .leaf))) (.t 11 (.u 5 .leaf .leaf) (.u 5 .leaf .leaf))) (.d 47 (.t 15 (.u 5 .leaf .leaf) (.u 6 .leaf .leaf)) (.t 15 (.u 6 (.d 52 .leaf .leaf) .leaf) (.u 6 (.d 52 .leaf .leaf) .leaf))))))))))

private def gradeSplit8 : GradePartition :=
 (.t 4 (.d 15 (.u 1 (.d 4 (.u 0 (.t 1 .leaf .leaf) (.t 2 .leaf .leaf)) (.u 0 (.t 1 .leaf .leaf) (.d 10 (.t 2 .leaf .leaf) .leaf))) (.u 2 (.d 8 (.t 2 .leaf .leaf) .leaf) (.d 9 (.u 3 (.d 6 .leaf .leaf) .leaf) (.u 3 .leaf .leaf)))) (.u 1 (.d 44 (.d 23 (.u 0 .leaf .leaf) (.u 0 .leaf .leaf)) .leaf) (.d 27 (.u 2 (.d 21 .leaf .leaf) (.d 21 .leaf .leaf)) (.d 35 (.u 2 .leaf .leaf) (.u 2 .leaf .leaf))))) (.d 19 (.u 2 (.t 11 (.t 6 (.u 1 (.d 12 .leaf .leaf) (.d 12 .leaf .leaf)) (.u 1 (.d 13 .leaf .leaf) (.d 13 .leaf .leaf))) .leaf) (.t 8 (.u 6 (.d 12 (.u 5 (.t 6 (.u 3 .leaf .leaf) (.u 3 .leaf .leaf)) .leaf) (.u 5 (.t 6 (.u 3 .leaf .leaf) (.u 3 .leaf .leaf)) .leaf)) .leaf) (.t 11 (.u 4 (.d 14 .leaf .leaf) (.d 14 .leaf .leaf)) (.u 4 .leaf .leaf)))) (.u 2 (.t 8 (.d 30 (.u 1 .leaf (.t 6 .leaf .leaf)) (.d 38 .leaf .leaf)) (.d 38 (.t 11 (.u 0 .leaf (.d 25 .leaf .leaf)) (.u 0 .leaf .leaf)) (.t 11 .leaf .leaf))) (.t 11 (.d 30 (.u 6 (.t 8 (.u 5 (.t 6 (.d 25 (.u 3 .leaf .leaf) .leaf) (.d 25 (.u 3 .leaf .leaf) (.u 3 .leaf .leaf))) .leaf) (.u 4 (.d 25 (.u 3 .leaf .leaf) (.u 3 .leaf .leaf)) (.d 25 .leaf .leaf))) (.t 8 .leaf .leaf)) (.u 4 (.d 38 (.t 8 (.t 6 .leaf .leaf) (.u 3 .leaf .leaf)) (.t 8 (.d 43 .leaf .leaf) (.d 43 .leaf .leaf))) (.d 38 (.t 8 (.u 7 (.t 5 .leaf .leaf) .leaf) (.u 6 .leaf .leaf)) (.t 6 .leaf (.d 47 (.t 9 (.u 7 (.u 5 .leaf .leaf) .leaf) (.u 6 .leaf .leaf)) (.u 6 (.t 9 .leaf .leaf) .leaf)))))) (.d 38 (.u 5 (.d 29 (.t 13 (.u 3 .leaf .leaf) (.d 26 .leaf .leaf)) (.t 13 (.u 3 .leaf .leaf) (.u 3 .leaf .leaf))) (.d 29 (.t 13 .leaf .leaf) (.t 14 (.u 6 .leaf .leaf) .leaf))) (.u 5 (.d 47 (.t 13 (.u 3 .leaf .leaf) (.u 3 .leaf (.t 15 .leaf .leaf))) (.t 14 (.u 3 .leaf .leaf) (.u 3 .leaf .leaf))) (.d 47 (.t 14 (.u 6 .leaf .leaf) (.u 6 .leaf .leaf)) (.t 14 (.u 6 .leaf .leaf) (.u 7 (.d 52 .leaf .leaf) .leaf)))))))))

private def gradeSplit9 : GradePartition :=
 (.t 4 (.d 15 (.u 1 (.d 4 (.t 1 (.u 0 (.t 0 (.d 1 (.d 0 .leaf .leaf) .leaf) .leaf) (.d 2 .leaf .leaf)) (.u 0 (.t 2 .leaf .leaf) (.t 2 .leaf .leaf))) (.u 0 (.t 1 (.d 10 (.d 6 .leaf .leaf) .leaf) (.d 10 (.t 2 .leaf .leaf) .leaf)) (.d 10 (.t 2 (.d 6 .leaf .leaf) .leaf) (.t 2 .leaf .leaf)))) (.u 2 (.d 8 (.t 2 (.d 5 .leaf .leaf) (.d 5 .leaf .leaf)) (.t 2 .leaf (.d 12 .leaf .leaf))) (.d 9 (.u 3 (.d 6 (.t 3 .leaf .leaf) .leaf) .leaf) (.u 3 (.d 12 .leaf .leaf) .leaf)))) (.u 1 (.d 45 (.d 24 (.u 0 (.t 1 .leaf .leaf) (.t 2 .leaf .leaf)) (.u 0 .leaf (.d 39 .leaf .leaf))) .leaf) (.d 27 (.u 2 (.d 21 (.t 2 .leaf .leaf) .leaf) (.d 21 (.u 3 (.d 18 .leaf .leaf) .leaf) (.u 3 .leaf .leaf))) (.d 48 (.u 2 (.d 42 .leaf .leaf) (.d 33 (.u 3 .leaf .leaf) (.u 3 .leaf .leaf))) .leaf)))) (.d 19 (.u 2 (.t 13 (.t 7 (.u 1 (.d 12 (.u 0 .leaf (.t 5 .leaf .leaf)) (.u 0 .leaf .leaf)) (.d 12 (.t 5 .leaf .leaf) (.t 5 .leaf .leaf))) (.u 1 (.d 13 .leaf .leaf) (.d 13 .leaf (.t 9 .leaf .leaf)))) .leaf) (.t 8 (.u 6 (.d 12 (.t 6 (.u 5 (.u 3 (.d 8 .leaf .leaf) (.d 8 .leaf .leaf)) .leaf) (.u 3 (.d 9 .leaf .leaf) (.u 5 (.d 9 .leaf .leaf) .leaf))) (.t 6 (.u 3 (.d 16 .leaf .leaf) (.u 5 (.d 16 .leaf .leaf) .leaf)) (.u 3 (.d 16 .leaf .leaf) (.d 16 (.u 5 (.t 7 .leaf .leaf) .leaf) (.u 4 .leaf .leaf))))) .leaf) (.u 4 (.t 14 (.d 14 (.t 12 (.u 3 .leaf (.t 9 .leaf .leaf)) .leaf) (.t 10 (.u 3 .leaf .leaf) (.u 3 .leaf .leaf))) .leaf) (.t 11 (.d 14 (.u 7 (.u 6 .leaf .leaf) .leaf) (.u 7 (.u 5 .leaf .leaf) .leaf)) (.t 13 (.u 6 .leaf .leaf) .leaf))))) (.u 2 (.t 8 (.d 30 (.u 1 (.t 6 (.d 25 .leaf .leaf) (.d 25 .leaf .leaf)) (.t 6 (.d 25 .leaf .leaf) (.d 25 .leaf .leaf))) (.d 49 (.u 0 .leaf (.t 6 (.d 43 .leaf .leaf) (.d 36 .leaf .leaf))) .leaf)) (.d 30 (.t 11 (.u 0 .leaf (.d 25 .leaf .leaf)) (.u 0 .leaf .leaf)) (.d 38 (.t 11 (.u 0 .leaf .leaf) .leaf) (.t 11 (.u 0 .leaf .leaf) (.u 0 .leaf (.d 48 .leaf .leaf)))))) (.t 8 (.d 30 (.u 6 (.d 25 (.u 3 (.t 6 (.d 22 .leaf .leaf) (.d 22 .leaf .leaf)) (.t 6 (.u 5 (.d 22 .leaf .leaf) .leaf) (.u 4 (.d 22 .leaf .leaf) (.d 22 .leaf .leaf)))) (.u 3 (.t 6 .leaf (.t 7 .leaf .leaf)) (.t 6 (.u 5 (.t 5 .leaf (.u 4 .leaf .leaf)) .leaf) (.u 4 (.t 7 .leaf (.d 28 .leaf .leaf)) (.t 7 .leaf (.u 5 .leaf .leaf)))))) (.d 25 .leaf .leaf)) (.u 4 (.d 38 (.t 6 (.u 3 .leaf .leaf) (.u 3 (.t 7 .leaf .leaf) (.t 7 .leaf (.d 34 .leaf .leaf)))) (.d 44 (.t 6 .leaf (.u 3 .leaf .leaf)) (.t 6 .leaf (.d 48 .leaf .leaf)))) (.d 44 (.u 7 (.t 5 .leaf (.d 37 (.u 6 (.t 7 (.u 5 .leaf .leaf) (.u 5 .leaf .leaf)) .leaf) (.u 5 .leaf (.t 6 .leaf .leaf)))) .leaf) (.t 5 .leaf (.u 6 (.d 48 .leaf .leaf) .leaf))))) (.d 38 (.u 4 (.t 11 (.d 25 (.u 3 (.t 9 .leaf .leaf) (.t 9 .leaf (.d 22 .leaf .leaf))) (.d 29 (.u 3 (.t 9 .leaf .leaf) (.t 9 .leaf (.t 10 .leaf .leaf))) (.u 3 (.t 9 (.d 32 .leaf .leaf) (.d 32 .leaf .leaf)) (.d 34 (.t 9 (.d 31 .leaf .leaf) (.t 10 .leaf .leaf)) (.t 9 .leaf .leaf))))) (.d 29 (.t 13 (.d 24 .leaf (.u 3 .leaf .leaf)) (.d 26 .leaf .leaf)) (.t 13 (.u 3 .leaf (.d 34 .leaf .leaf)) (.u 3 .leaf (.t 15 .leaf .leaf))))) (.t 11 (.d 29 (.u 6 (.d 24 (.t 9 .leaf .leaf) (.t 9 (.u 5 .leaf .leaf) (.u 5 (.d 27 .leaf .leaf) .leaf))) (.d 26 .leaf .leaf)) (.u 6 (.d 34 (.t 9 (.u 5 .leaf .leaf) (.u 5 (.t 10 .leaf .leaf) .leaf)) (.u 5 (.t 9 .leaf .leaf) (.t 9 .leaf .leaf))) (.d 34 (.t 10 .leaf .leaf) (.t 10 .leaf .leaf)))) (.d 29 (.t 13 (.u 6 (.d 26 .leaf .leaf) .leaf) (.u 6 (.d 26 .leaf .leaf) (.d 22 .leaf (.t 15 .leaf .leaf)))) (.u 6 (.t 14 (.d 34 (.u 5 (.t 12 .leaf .leaf) .leaf) (.u 5 .leaf .leaf)) (.d 34 (.u 5 .leaf .leaf) (.u 5 .leaf .leaf))) (.t 14 (.d 34 (.u 7 .leaf .leaf) (.u 7 .leaf .leaf)) (.d 34 .leaf (.u 7 .leaf .leaf))))))) (.u 5 (.t 13 (.d 44 (.t 10 (.u 3 .leaf (.u 4 .leaf .leaf)) (.u 3 .leaf (.u 4 (.t 11 .leaf .leaf) (.t 11 .leaf .leaf)))) (.t 10 (.u 3 .leaf (.d 48 .leaf (.u 4 .leaf .leaf))) (.u 3 .leaf (.d 51 (.u 4 (.t 11 .leaf .leaf) (.t 12 .leaf .leaf)) (.u 4 .leaf .leaf))))) (.d 48 (.u 3 .leaf (.t 15 (.d 43 .leaf .leaf) (.d 43 .leaf .leaf))) (.u 3 .leaf (.t 15 (.d 53 .leaf .leaf) (.u 4 .leaf .leaf))))) (.t 13 (.d 48 (.t 11 (.u 6 (.d 43 .leaf .leaf) (.d 43 (.t 10 .leaf .leaf) (.u 7 .leaf .leaf))) (.u 6 (.d 43 .leaf .leaf) (.d 43 .leaf .leaf))) (.t 11 (.u 6 (.d 53 .leaf .leaf) (.d 53 .leaf .leaf)) (.u 6 .leaf (.d 53 (.u 7 .leaf .leaf) .leaf)))) (.d 48 (.t 15 (.u 6 (.d 43 .leaf .leaf) (.d 43 (.u 7 .leaf .leaf) (.u 7 .leaf .leaf))) (.u 7 (.d 43 .leaf (.u 6 .leaf .leaf)) (.d 43 .leaf .leaf))) (.t 15 (.u 7 (.d 53 (.u 6 .leaf .leaf) (.u 6 .leaf .leaf)) (.d 53 .leaf .leaf)) (.u 7 (.d 53 (.u 6 .leaf .leaf) (.u 6 .leaf .leaf)) (.d 53 (.t 16 .leaf .leaf) (.t 16 .leaf .leaf))))))))))))

private def partitionAt (k : ℕ) : GradePartition :=
  if k ≤ b7000 + 1820 then gradeSplit0 else
  if k ≤ b7000 + 1970 then gradeSplit1 else
  if k ≤ b7000 + 2100 then gradeSplit2 else
  if k ≤ b7000 + 2400 then gradeSplit3 else
  if k ≤ b7000 + 2750 then gradeSplit4 else
  if k ≤ b7000 + 2950 then gradeSplit5 else
  if k ≤ b7000 + 3100 then gradeSplit6 else
  if k ≤ b7000 + 3200 then gradeSplit7 else
  if k ≤ b7000 + 3300 then gradeSplit8 else
  gradeSplit9

def tailBands (k : ℕ) : List TailBand :=
  splitBands (partitionAt k) (0,0,0) (p7000,p7000,p7000)

private theorem tailBands_cover (k : ℕ) (x : Cap3) (hx : Chamber3 x) (hd : x.1 ≤ p7000) :
    ∃ b ∈ tailBands k, leCap3 b.1 x ∧ leCap3 x b.2 :=
  splitBands_cover _ x _ _ hx ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
    ⟨hd,hx.2.trans hd,hx.1.trans (hx.2.trans hd)⟩

def firstCap (b : TailBand) (p : Class3) : Class3 :=
  let u := p.1.2.2 - b.1.2.2
  let t := max (p.1.2.1 - b.1.2.1) u
  ((max (p.1.1 - b.1.1) t, t, u), p.2)

private theorem firstCap_coord (b : TailBand) (p : Class3) (i : Fin 4) :
    coord4 p i - coord4 (b.1,0) i ≤ coord4 (firstCap b p) i := by
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_left _ _
  · exact le_rfl
  · exact Nat.sub_le _ _

def rateCap (b : TailBand) (ones : Fin 9 → BankRow) (j : Fin 9) : Class3 :=
  if j.val < 2 then firstCap b (ladderCur ones j) else ladderCur ones j

def partnerCap (b : TailBand) (r : BankRow) (s : ℕ) : Class3 :=
  let c : Class3 := ((r.D, r.t, r.u), r.A)
  if s ≤ 2 then firstCap b c else c

private theorem partnerCap_ch (b : TailBand) (r : BankRow) (s : ℕ)
    (hu : r.u ≤ r.t) (ht : r.t ≤ r.D) : Chamber3 (partnerCap b r s).1 := by
  unfold partnerCap
  dsimp only
  split
  · exact ⟨le_max_right _ _, le_max_right _ _⟩
  · exact ⟨hu,ht⟩

private theorem firstCap_cancel {A B P : Poly4} (b : TailBand) (c : Class3)
    (hP : HasCap3 c P) (hne : P ≠ 0) (he : P = A * B)
    (hA : leCap3 b.1 (exactClass3 A).1) : HasCap3 (firstCap b c) B := by
  have ha : A ≠ 0 := by intro h; apply hne; rw [he,h,zero_mul]
  have hb : B ≠ 0 := by intro h; apply hne; rw [he,h,mul_zero]
  have H := leClass3_exactClass3_of_hasCap3 hP
  rw [he,exactClass3_mul ha hb] at H
  refine hasCap3_mono (hasCap3_exactClass3 B) ?_
  obtain ⟨hd,ht,hu⟩ := hA
  dsimp only [leClass3, leCap3, addClass3, addCap3, firstCap] at H ⊢
  omega

/-- On the open complement of A = 0, the vanishing jet of a product
    gives a vanishing jet of the quotient by the whole factor. -/
private lemma away_hasse_quot {A V : Poly4} {s : ℕ} {z : Fin 4 → BaseField}
    (ha : MvPolynomial.eval z A ≠ 0)
    (h : ∀ r ≤ s, MvPolynomial.eval z (hasseZ4 r (A * V)) = 0) :
    ∀ r ≤ s, MvPolynomial.eval z (hasseZ4 r V) = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hrs
    have er := h r hrs
    rw [hasseZ4_mul, map_sum, Finset.sum_eq_single (0,r)] at er
    · rw [map_mul, hasseZ4_zero] at er
      exact (mul_eq_zero.mp er).resolve_left ha
    · intro a hmem hne
      have ea : a.1 + a.2 = r := Finset.mem_antidiagonal.mp hmem
      have lt : a.2 < r := by
        by_contra! ge
        exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      rw [map_mul, ih a.2 lt (lt.le.trans hrs), mul_zero]
    · simp

def remPartner (b : TailBand) (y : Class3) (s : ℕ) : Class3 :=
  let c := firstCap (scaleCap3 (s+1) b.1,b.2) y
  let u := max 1 c.1.2.2
  let t := max c.1.2.1 u
  ((max c.1.1 t, t, u),c.2)

def remGuards (b : TailBand) (k : ℕ) (x y : Class3) (s : ℕ)
    (C0 : Cap3) (B0 g0 : ℕ) (C1 : Cap3) (B1 g1 : ℕ) : Bool :=
  pairGuardsBool k x (remPartner b y s) C0 B0 g0 C1 B1 g1

def remRates (b : TailBand) (k : ℕ) (x y : Class3) (s : ℕ)
    (C0 : Cap3) (B0 g0 : ℕ) (C1 : Cap3) (B1 g1 : ℕ) : Fin 4 → ℕ :=
  pairRatesNat k x (remPartner b y s) C0 B0 g0 C1 B1 g1

private lemma choose_remnant {b : TailBand} {y : Class3} {s : ℕ}
    {θ A F : Poly4} (hF : F ≠ 0) (hdiv : A ^ (s + 1) ∣ F)
    (hb : leCap3 b.1 (exactClass3 A).1) (hy : HasCap3 y F)
    (hk : ∃ r ≤ s, ¬ (θ ∣ hasseZ4 r F)) :
    ∃ Q : Poly4, ¬ θ ∣ Q ∧ HasCap3 (remPartner b y s) Q ∧
      ∀ z : Fin 4 → BaseField, MvPolynomial.eval z A ≠ 0 →
        (∀ r ≤ s, MvPolynomial.eval z (hasseZ4 r F) = 0) → MvPolynomial.eval z Q = 0 := by
  obtain ⟨V,hV⟩ := hdiv
  have ha0 : A ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega : s + 1 ≠ 0),zero_mul] at hV
    exact hF hV
  obtain ⟨r,hr,hn⟩ : ∃ r ≤ s, ¬ θ ∣ hasseZ4 r V := by
    by_contra! hv
    obtain ⟨r,hr,hn⟩ := hk
    apply hn
    rw [hV, hasseZ4_mul]
    refine Finset.dvd_sum fun i hi => ?_
    have e : i.1 + i.2 = r := Finset.mem_antidiagonal.mp hi
    exact dvd_mul_of_dvd_right (hv i.2 (by omega)) _
  refine ⟨hasseZ4 r V,hn,?_,?_⟩
  · let b' : TailBand := (scaleCap3 (s+1) b.1,b.2)
    have hc : HasCap3 (firstCap b' y) V := by
      apply firstCap_cancel b' y hy hF hV
      rw [exactClass3_pow ha0]
      exact ⟨Nat.mul_le_mul_left (s+1) hb.1,Nat.mul_le_mul_left (s+1) hb.2.1,
        Nat.mul_le_mul_left (s+1) hb.2.2⟩
    exact hasCap3_mono (Koala7000.FloorBeforeFrob.hasCap3_hasseZ4 r hc)
      (leClass3_mk (le_max_left _ _) (le_max_left _ _) (le_max_right _ _) (Nat.sub_le _ _))
  · intro z hz hh
    rw [hV] at hh
    exact away_hasse_quot (A := A ^ (s + 1)) (by rw [map_pow]; exact pow_ne_zero _ hz) hh r hr

def billedCoord (b : TailBand) (ones : Fin 9 → BankRow) (j : Fin 9) (i : Fin 4) : ℕ :=
  if j.val < 2 then coord4 (ladderCur ones j) i
  else min (coord4 (ladderCur ones j) i) (coord4 (b.2,p7000) i)

private theorem bill_region (k : ℕ) (ones : Fin 9 → BankRow) (x : ℕ → Fin 4 → ℕ)
    (hd : (ones 0).D < p7000) (ha : (ones 0).A < p7000)
    (hch : Chamber3 (∑ j ∈ Finset.Icc 2 8, x j 0, ∑ j ∈ Finset.Icc 2 8, x j 1,
        ∑ j ∈ Finset.Icc 2 8, x j 2))
    (hm : ∀ (i : Fin 4) (k : ℕ) (_ : k ≤ 7),
      coord4 (ladderCur ones ⟨k+1,by omega⟩) i ≤ coord4 (ladderCur ones ⟨k,by omega⟩) i)
    (ht : ∀ (i : Fin 4) (k : ℕ) (_ : k ≤ 8),
      ∑ j ∈ Finset.Icc k 8, x j i ≤ coord4 (ladderCur ones ⟨k,by omega⟩) i) :
    ∃ b ∈ tailBands k,
      (∀ i, coord4 (b.1,0) i ≤ ∑ j ∈ Finset.Icc 2 8, x j i) ∧
      (∀ i, x 0 i ≤ coord4 (rateCap b ones 0) i ∧ x 1 i ≤ coord4 (rateCap b ones 1) i) ∧
      (∀ (i : Fin 4) (k : ℕ) (_ : k ≤ 7),
        billedCoord b ones ⟨k+1,by omega⟩ i ≤ billedCoord b ones ⟨k,by omega⟩ i) ∧
      ∀ (i : Fin 4) (k : ℕ) (_ : k ≤ 8),
        ∑ j ∈ Finset.Icc k 8, x j i ≤ billedCoord b ones ⟨k,by omega⟩ i := by
  let r (i : Fin 4) := ∑ j ∈ Finset.Icc 2 8, x j i
  let p := ladderCur ones 0
  have hsum1 (i : Fin 4) : x 1 i + r i ≤ coord4 (ladderCur ones 1) i := by
    have h := ht i 1 (by decide)
    rw [show Finset.Icc 1 8 = insert 1 (Finset.Icc 2 8) from by decide,
        Finset.sum_insert (by decide)] at h
    exact h
  have hsum (i : Fin 4) : x 0 i + r i ≤ coord4 p i := by
    have h := ht i 0 (by decide)
    rw [show Finset.Icc 0 8 = insert 0 (insert 1 (Finset.Icc 2 8)) from by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide)] at h
    exact (Nat.add_le_add_left (Nat.le_add_left _ _) _).trans h
  have hd' : r 0 ≤ p7000 := (Nat.le_add_left _ _).trans ((hsum 0).trans hd.le)
  have ha' : r 3 ≤ p7000 := (Nat.le_add_left _ _).trans ((hsum 3).trans ha.le)
  obtain ⟨b,hb,hl,hu⟩ := tailBands_cover k (r 0,r 1,r 2) hch hd'
  have hlo (i : Fin 4) : coord4 (b.1,0) i ≤ r i := by
    fin_cases i
    · exact hl.1
    · exact hl.2.1
    · exact hl.2.2
    · exact Nat.zero_le _
  have hhi (i : Fin 4) : r i ≤ coord4 (b.2,p7000) i := by
    fin_cases i
    · exact hu.1
    · exact hu.2.1
    · exact hu.2.2
    · exact ha'
  refine ⟨b,hb,hlo,?_,?_,?_⟩
  · intro i
    constructor
    · exact (Nat.le_sub_of_add_le ((Nat.add_le_add_left (hlo i) (x 0 i)).trans
        (hsum i))).trans (firstCap_coord b p i)
    · exact (Nat.le_sub_of_add_le ((Nat.add_le_add_left (hlo i) (x 1 i)).trans
        (hsum1 i))).trans (firstCap_coord b (ladderCur ones 1) i)
  · intro i k hk
    unfold billedCoord
    dsimp only
    split <;> split <;> have h := hm i k hk <;> omega
  · intro i k hk
    unfold billedCoord
    dsimp only
    split
    · exact ht i k hk
    · refine le_min (ht i k hk) (le_trans ?_ (hhi i))
      exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc (by omega) le_rfl)

def bandMax (f : TailBand → ℕ) (l : List TailBand) : ℕ :=
  l.foldr (fun b n => max (f b) n) 0

private theorem bandMax_le_from_mem {l : List TailBand} (f : TailBand → ℕ)
    {b : TailBand} (hb : b ∈ l) : f b ≤ bandMax f l := by
  induction l with
  | nil => simp at hb
  | cons c l ih =>
    change f b ≤ max (f c) (bandMax f l)
    rcases List.mem_cons.mp hb with h | h
    · rw [h]; exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

def sharedRates (n b q : Fin 4 → ℕ) : Fin 4 → ℕ :=
  let d := max (b 0) (q 0)
  let t := max (b 1) (q 1)
  ![d, t, max (b 2) (n 2 + 5 * (n 0 - d) + 2 * (n 1 - t)), max (n 3) (b 3)]

private theorem sharedRates_big (n b q : Fin 4 → ℕ) (i : Fin 4) :
    b i ≤ sharedRates n b q i := by
  fin_cases i <;> simp [sharedRates]

private theorem sharedRates_tiny (n b q x : Fin 4 → ℕ)
    (hd : x 0 ≤ 5 * x 2) (ht : x 1 ≤ 2 * x 2) :
    ∑ i : Fin 4, (n i : ℚ) * (x i : ℚ) ≤
      ∑ i : Fin 4, (sharedRates n b q i : ℚ) * (x i : ℚ) := by
  let d := max (b 0) (q 0)
  let t := max (b 1) (q 1)
  have offset (j r m : ℕ) (h : j ≤ m * x 2) (u : ℕ) :
      u * j ≤ r * j + m * (u - r) * x 2 := by
    calc
      _ ≤ (r + (u-r)) * j := Nat.mul_le_mul_right j (by omega)
      _ = r*j + (u-r)*j := by ring
      _ ≤ r*j + (u-r)*(m*x 2) := Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
      _ = _ := by ring
  have h0 := offset (x 0) d 5 hd (n 0)
  have h1 := offset (x 1) t 2 ht (n 1)
  have h2 : n 2 * x 2 + 5 * (n 0 - d) * x 2 + 2 * (n 1 - t) * x 2 ≤
      sharedRates n b q 2 * x 2 := by
    rw [← add_mul, ← add_mul]
    exact Nat.mul_le_mul_right _ (le_max_right _ _)
  have h3 : n 3 * x 3 ≤ sharedRates n b q 3 * x 3 := Nat.mul_le_mul_right _ (le_max_left _ _)
  have hn : ∑ i : Fin 4, n i * x i ≤ ∑ i : Fin 4, sharedRates n b q i * x i := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    change _ ≤ d * x 0 + t * x 1 + _ + _
    omega
  exact_mod_cast hn

/-- Raw per-stage ordinary-basis rates `rawRate : Fin 10 → Fin 4 → ℕ`. -/
def ladderRawRate (band : TailBand) (k : ℕ) (ones : Fin 9 → BankRow) (C0 : Cap3) (B0 g0 : ℕ)
    (C1 : Cap3) (B1 g1 : ℕ) : Fin 10 → Fin 4 → ℕ
  | ⟨0, _⟩ => fun i =>
    let p0 : Cap3 := ((ones 0).D, (ones 0).t, (ones 0).u)
    (csConst k) * (M3 (eAxis i).1 p0 p0).toNat
  | ⟨j + 1, hj⟩ =>
    if hlt : j + 1 < 9 then
      let r := ones ⟨j + 1, hlt⟩
      if j < 2 then remRates band k (rateCap band ones ⟨j, by omega⟩)
        ((r.D, r.t, r.u), r.A) (j+1) C0 B0 g0 C1 B1 g1
      else pairRatesNat k (ladderCur ones ⟨j, by omega⟩)
        ((r.D, r.t, r.u), r.A) C0 B0 g0 C1 B1 g1
    else
      let c8 := ladderCur ones ⟨8, by decide⟩
      let r8 := ones ⟨8, by decide⟩
      sharedRates
        (fun i => pairRatesNat k narrowInputCap regularCap C0 B0 g0 C1 B1 g1 i +
            pairRatesNat k narrowInputCap narrowInputCap C0 B0 g0 C1 B1 g1 i)
        (fun i => pairRatesNat k c8 smallRegularCap C0 B0 g0 C1 B1 g1 i +
            pairRatesNat k c8 exceptionCap C0 B0 g0 C1 B1 g1 i)
        (pairRatesNat k (ladderCur ones 7) ((r8.D, r8.t, r8.u), r8.A) C0 B0 g0 C1 B1 g1)

/-- Structural recursion helper for `ladderPrefixMax`. -/
def ladderPrefixMaxAux (band : TailBand) (k : ℕ) (ones : Fin 9 → BankRow) (C0 : Cap3) (B0 g0 : ℕ)
    (C1 : Cap3) (B1 g1 : ℕ) : ℕ → Fin 4 → ℕ
  | 0 => fun i =>
    max (ladderRawRate band k ones C0 B0 g0 C1 B1 g1 ⟨0, by decide⟩ i)
        (ladderRawRate band k ones C0 B0 g0 C1 B1 g1 ⟨1, by decide⟩ i)
  | j + 1 => fun i =>
    let prev := ladderPrefixMaxAux band k ones C0 B0 g0 C1 B1 g1 j i
    if hj : j + 2 < 10 then
      max prev (ladderRawRate band k ones C0 B0 g0 C1 B1 g1 ⟨j + 2, hj⟩ i)
    else prev

/-- Prefix-max rate `M_k` across stages `0..9` (`Fin 9` indexed after merging stages 0 and 1 into `M 0`!). -/
def ladderPrefixMax (band : TailBand) (k : ℕ) (ones : Fin 9 → BankRow) (C0 : Cap3) (B0 g0 : ℕ)
    (C1 : Cap3) (B1 g1 : ℕ) (j : Fin 9) : Fin 4 → ℕ :=
  ladderPrefixMaxAux band k ones C0 B0 g0 C1 B1 g1 j.1

private lemma ladderPrefixMax_zero (band : TailBand) (k : ℕ) (ones : Fin 9 → BankRow) (C0 : Cap3) (B0 g0 : ℕ)
    (C1 : Cap3) (B1 g1 : ℕ) (h0 : 0 < 9) (i : Fin 4) :
    ladderPrefixMax band k ones C0 B0 g0 C1 B1 g1 ⟨0, h0⟩ i =
      max (ladderRawRate band k ones C0 B0 g0 C1 B1 g1 ⟨0, by decide⟩ i)
          (ladderRawRate band k ones C0 B0 g0 C1 B1 g1 ⟨1, by decide⟩ i) := rfl

private lemma ladderPrefixMax_succ (band : TailBand) (k : ℕ) (ones : Fin 9 → BankRow) (C0 : Cap3) (B0 g0 : ℕ)
    (C1 : Cap3) (B1 g1 : ℕ) (j : ℕ) (hj : j + 1 < 9) (i : Fin 4) :
    ladderPrefixMax band k ones C0 B0 g0 C1 B1 g1 ⟨j + 1, hj⟩ i =
      max (ladderPrefixMax band k ones C0 B0 g0 C1 B1 g1 ⟨j, by omega⟩ i)
          (ladderRawRate band k ones C0 B0 g0 C1 B1 g1 ⟨j + 2, by omega⟩ i) := by
  simp only [ladderPrefixMax, ladderPrefixMaxAux, dite_eq_left (by omega : j + 2 < 10)]

/-- Fixed cost of stripping static content of `H0, H1` (or `H1` alone in self-cascade) + `P1 0` lower/moving-value. -/
def ladderFixedNat (k : ℕ) (ones : Fin 9 → BankRow) (C0_stat C1_stat : Cap3) (selfCascade : Bool) : ℕ :=
  let p0 : Cap3 := ((ones 0).D, (ones 0).t, (ones 0).u)
  let a0 : ℕ := (ones 0).A
  let cs := csConst k
  let cp := cpConst k
  if selfCascade then
    cs * (J3 C1_stat).toNat + cp * (p0.1 * p0.1 + C1_stat.1 * C1_stat.1) + 2 * a0 + p7000 * p0.1
  else
    cs * ((J3 C0_stat).toNat + (J3 C1_stat).toNat) +
      cp * (p0.1 * p0.1 + C0_stat.1 * C0_stat.1 + C1_stat.1 * C1_stat.1) + 2 * a0 + p7000 * p0.1

/-- Total pure-`Nat` ladder upper bound (`Fixed + Abel sum over 4 coordinates`). -/
def bandCharge (band : TailBand) (k : ℕ) (ones : Fin 9 → BankRow) (C0 C1 C0_stat C1_stat : Cap3)
    (B0 g0 B1 g1 : ℕ) (selfCascade : Bool) : ℕ :=
  let paid := billedCoord band ones
  let M := ladderPrefixMax band k ones C0 B0 g0 C1 B1 g1
  let abelCoord (i : Fin 4) : ℕ :=
    (∑ j : Fin 8, M ⟨j.1, by omega⟩ i *
      (paid ⟨j.1, by omega⟩ i - paid ⟨j.1 + 1, by omega⟩ i)) +
    M ⟨8, by decide⟩ i * paid ⟨8, by decide⟩ i
  ladderFixedNat k ones C0_stat C1_stat selfCascade +
    (abelCoord 0 + abelCoord 1 + abelCoord 2 + abelCoord 3)


def ladderBoundNat (k : ℕ) (ones : Fin 9 → BankRow) (C0 C1 C0_stat C1_stat : Cap3)
    (B0 g0 B1 g1 : ℕ) (selfCascade : Bool) : ℕ :=
  bandMax (fun band => bandCharge band k ones C0 C1 C0_stat C1_stat B0 g0 B1 g1 selfCascade) (tailBands k)

/-- Exact computable guard check for the entire 10-stage ladder (stages 1..9 + `Anchor25Q` ceiling + row g-checks). -/
def rungOrder (j : ℕ) : ℕ := if j = 8 then 12 else j

def ladderGuardsBool (hi : ℕ) (ones : Fin 9 → BankRow) (C0 C1 C0_stat C1_stat : Cap3)
    (B0 g0 B1 g1 : ℕ) : Bool :=
  let k := b7000 + hi
  let cur := ladderCur ones
  let r8 := ones ⟨8, by decide⟩
  let W8 := r8.S * T7000 + hi * (r8.D + r8.w)
  decide (C0.2.2 ≤ C0.2.1 ∧ C0.2.1 ≤ C0.1 ∧ C0.1 < p7000) &&
  decide (C1.2.2 ≤ C1.2.1 ∧ C1.2.1 ≤ C1.1 ∧ C1.1 < p7000) &&
  decide (C0_stat.2.2 ≤ C0_stat.2.1 ∧ C0_stat.2.1 ≤ C0_stat.1 ∧ C0_stat.1 < p7000) &&
  decide (C1_stat.2.2 ≤ C1_stat.2.1 ∧ C1_stat.2.1 ≤ C1_stat.1 ∧ C1_stat.1 < p7000) &&
  decide (∀ j : Fin 9, (ones j).g = rungOrder j.1 ∧ (ones j).u ≤ (ones j).t ∧ (ones j).t ≤ (ones j).D ∧ (ones j).D < p7000) &&
  decide ((ones 0).A < p7000) &&
  decide (r8.D / 13 ≤ 24 ∧ r8.w / 13 ≤ 7 ∧ r8.u / 13 ≤ 3 ∧ r8.A / 13 ≤ 3650 ∧ (W8 - 1) / 13 ≤ 3400000) &&
  decide (r8.t / 13 ≤ 78 + r8.w / 13) &&
  ((tailBands k).all fun band =>
    let r := rateCap band ones 0
    decide (r.1.2.2 ≤ r.1.2.1 ∧ r.1.2.1 ≤ r.1.1) &&
    remGuards band k r (((ones 1).D, (ones 1).t, (ones 1).u), (ones 1).A) 1 C0 B0 g0 C1 B1 g1) &&
  ((tailBands k).all fun band =>
    let r := rateCap band ones 1
    decide (r.1.2.2 ≤ r.1.2.1 ∧ r.1.2.1 ≤ r.1.1) &&
    remGuards band k r (((ones 2).D, (ones 2).t, (ones 2).u), (ones 2).A) 2 C0 B0 g0 C1 B1 g1) &&
  pairGuardsBool k (cur ⟨2, by decide⟩) (((ones 3).D, (ones 3).t, (ones 3).u), (ones 3).A) C0 B0 g0 C1 B1 g1 &&
  pairGuardsBool k (cur ⟨3, by decide⟩) (((ones 4).D, (ones 4).t, (ones 4).u), (ones 4).A) C0 B0 g0 C1 B1 g1 &&
  pairGuardsBool k (cur ⟨4, by decide⟩) (((ones 5).D, (ones 5).t, (ones 5).u), (ones 5).A) C0 B0 g0 C1 B1 g1 &&
  pairGuardsBool k (cur ⟨5, by decide⟩) (((ones 6).D, (ones 6).t, (ones 6).u), (ones 6).A) C0 B0 g0 C1 B1 g1 &&
  pairGuardsBool k (cur ⟨6, by decide⟩) (((ones 7).D, (ones 7).t, (ones 7).u), (ones 7).A) C0 B0 g0 C1 B1 g1 &&
  pairGuardsBool k (cur ⟨7, by decide⟩) (((ones 8).D, (ones 8).t, (ones 8).u), (ones 8).A) C0 B0 g0 C1 B1 g1 &&
  ((pairGuardsBool k narrowInputCap regularCap C0 B0 g0 C1 B1 g1 &&
    pairGuardsBool k narrowInputCap narrowInputCap C0 B0 g0 C1 B1 g1) &&
   (pairGuardsBool k (cur ⟨8, by decide⟩) smallRegularCap C0 B0 g0 C1 B1 g1 &&
    pairGuardsBool k (cur ⟨8, by decide⟩) exceptionCap C0 B0 g0 C1 B1 g1))

private def stageOf9 (k : ℕ → Prop) [DecidablePred k] : ℕ :=
  if k 1 then 1 else if k 2 then 2 else if k 3 then 3 else if k 4 then 4
  else if k 5 then 5 else if k 6 then 6 else if k 7 then 7 else if k 8 then 8 else 9

private lemma stageOf9_bounds (k : ℕ → Prop) [DecidablePred k] :
    1 ≤ stageOf9 k ∧ stageOf9 k ≤ 9 := by
  unfold stageOf9; split_ifs <;> decide

private lemma stageOf9_not_killed {k : ℕ → Prop} [DecidablePred k] {m : ℕ}
    (hm1 : 1 ≤ m) (hm8 : m ≤ 8) (hlt : m < stageOf9 k) : ¬ k m := by
  unfold stageOf9 at hlt
  have h : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (split_ifs at hlt <;> first | omega | assumption)

private lemma stageOf9_killed {k : ℕ → Prop} [DecidablePred k] {s : ℕ}
    (hs1 : 1 ≤ s) (hs8 : s ≤ 8) (heq : stageOf9 k = s) : k s := by
  unfold stageOf9 at heq
  have h : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (split_ifs at heq <;> first | omega | assumption)

/-- **10-Stage Cascade Ladder Theorem (`cascade_ladder_bound`):**
Given `MiddleBanksData M F`, `IsolatedJet22JSpec`, and static-stripped two-pole donors `(H0', H1')`
(either distinct from `banks.H0, banks.H1` when `selfCascade = false`, or both equal to `H1'` from
`banks.H1` when `selfCascade = true`), proves `Γ.card ≤ ladderBoundNat ...`. -/
theorem cascade_ladder_bound {u del} (M : P1.ModelAt 34571 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 1609 ≤ M.overhead) (hhi : M.overhead ≤ 3375)
    (h22J : IsolatedJet22JSpec)
    (banks : MiddleBanksData M F)
    {C0 C1 C0_stat C1_stat : Cap3} {B0 g0 B1 g1 : ℕ} {selfCascade : Bool}
    {S0_stat S1_stat : Poly4} {H0' H1' : Poly5}
    (hS0_ne : S0_stat ≠ 0) (hS0_Z : IsZFree S0_stat) (hS0_cap : HasCap3 (C0_stat, 0) S0_stat)
    (hS0_wt : TrueWeightLT S0_stat (b7000 + M.overhead.toNat) p7000)
    (hS1_ne : S1_stat ≠ 0) (hS1_Z : IsZFree S1_stat) (hS1_cap : HasCap3 (C1_stat, 0) S1_stat)
    (hS1_wt : TrueWeightLT S1_stat (b7000 + M.overhead.toNat) p7000)
    (hH0'_ne : H0' ≠ 0) (hH1'_ne : H1' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH1'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H1'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ B0) (hH0'_cap : ∀ j, HasCap3 (C0, B0) (H0'.coeff j))
    (hH1'_deg : H1'.natDegree ≤ B1) (hH1'_cap : ∀ j, HasCap3 (C1, B1) (H1'.coeff j))
    (hH0_van : ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) S0_stat ≠ 0 →
      ∀ r0 ≤ g0, ∀ r1 ≤ g0, MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (hH1_van : ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) S1_stat ≠ 0 →
      ∀ r0 ≤ g1, ∀ r1 ≤ g1, MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H1'))) = 0)
    (hself : selfCascade = true → S0_stat = S1_stat)
    (hguards : ladderGuardsBool (win banks.wIdx).hi (win banks.wIdx).ones C0 C1 C0_stat C1_stat B0 g0 B1 g1 = true) :
    Γ.card ≤ ladderBoundNat (b7000 + (win banks.wIdx).hi) (win banks.wIdx).ones C0 C1 C0_stat C1_stat B0 g0 B1 g1 selfCascade := by
  classical
  set W := win banks.wIdx
  set ones := W.ones
  set hi := W.hi
  set kW := b7000 + hi
  set kM := b7000 + M.overhead.toNat
  have hk_le : kM ≤ kW := Nat.add_le_add_left banks.hhi b7000
  -- Unpack `ladderGuardsBool`:
  unfold ladderGuardsBool at hguards
  simp only [Bool.and_eq_true, decide_eq_true_eq, rateM3_eq, rateI3_eq] at hguards
  rcases hguards with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hC0_ok, hC1_ok⟩, hC0s_ok⟩, hC1s_ok⟩, hones_ok⟩, hA0_lt⟩, h8_ok⟩, ht8_le⟩,
    hg1⟩, hg2⟩, hg3⟩, hg4⟩, hg5⟩, hg6⟩, hg7⟩, hg8⟩, hg9⟩
  have hC0_ch : Chamber3 C0 := ⟨hC0_ok.1, hC0_ok.2.1⟩
  have hC1_ch : Chamber3 C1 := ⟨hC1_ok.1, hC1_ok.2.1⟩
  have hC0s_ch : Chamber3 C0_stat := ⟨hC0s_ok.1, hC0s_ok.2.1⟩
  have hC1s_ch : Chamber3 C1_stat := ⟨hC1s_ok.1, hC1s_ok.2.1⟩
  have hcs_mono : csConst kM ≤ csConst kW :=
    Nat.mul_le_mul (Nat.add_le_add_right hk_le 1)
      (Cstat_mono_mid (by dsimp only [kM, b7000]; omega) (by dsimp only [kM, b7000]; omega) hk_le)
  have hcp_mono : cpConst kM ≤ cpConst kW :=
    cpConst_mono_mid (by dsimp only [kM, b7000]; omega)
  -- Step 1: Strip shifts annihilating `S0_stat` or `S1_stat`!
  let Γ_s0 := Γ.filter fun γ => MvPolynomial.eval (jetPoint M F γ) S0_stat = 0
  let Γ_s1 := Γ.filter fun γ => MvPolynomial.eval (jetPoint M F γ) S1_stat = 0
  let Γ_clean := Γ \ (Γ_s0 ∪ Γ_s1)
  have hJ3_nn : ∀ c : Cap3, Chamber3 c → 0 ≤ J3 c := fun c hc => by
    have h0 := J3_mono (x := (0, 0, 0)) (y := c) ⟨le_rfl, le_rfl⟩ hc ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    have h0z : J3 (0, 0, 0) = 0 := by decide
    linarith
  have hs0_cnt : (Γ_s0.card : ℚ) ≤ (cpConst kW : ℚ) * (C0_stat.1 : ℚ) ^ 2 + (csConst kW : ℚ) * ((J3 C0_stat).toNat : ℚ) := by
    have h1 := static_surface_product_count M F hlo hhi hC0s_ch hC0s_ok.2.2 hS0_ne hS0_cap hS0_wt
      (Finset.filter_subset _ _) (fun γ hγ => by rw [eval_staticJetPoint_eq_jetPoint M F γ hS0_Z]; exact (Finset.mem_filter.mp hγ).2)
    have hJeq : ((J3 C0_stat).toNat : ℚ) = (J3 C0_stat : ℚ) := by
      have : ((J3 C0_stat).toNat : ℤ) = J3 C0_stat := Int.toNat_of_nonneg (hJ3_nn C0_stat hC0s_ch)
      exact_mod_cast this
    rw [hJeq]
    have hcpQ : (cpConst kM : ℚ) ≤ (cpConst kW : ℚ) := by exact_mod_cast hcp_mono
    have hcsQ : (csConst kM : ℚ) ≤ (csConst kW : ℚ) := by exact_mod_cast hcs_mono
    have hJnnQ : (0 : ℚ) ≤ (J3 C0_stat : ℚ) := by exact_mod_cast hJ3_nn C0_stat hC0s_ch
    nlinarith [sq_nonneg (C0_stat.1 : ℚ)]
  have hs1_cnt : (Γ_s1.card : ℚ) ≤ (cpConst kW : ℚ) * (C1_stat.1 : ℚ) ^ 2 + (csConst kW : ℚ) * ((J3 C1_stat).toNat : ℚ) := by
    have h1 := static_surface_product_count M F hlo hhi hC1s_ch hC1s_ok.2.2 hS1_ne hS1_cap hS1_wt
      (Finset.filter_subset _ _) (fun γ hγ => by rw [eval_staticJetPoint_eq_jetPoint M F γ hS1_Z]; exact (Finset.mem_filter.mp hγ).2)
    have hJeq : ((J3 C1_stat).toNat : ℚ) = (J3 C1_stat : ℚ) := by
      have : ((J3 C1_stat).toNat : ℤ) = J3 C1_stat := Int.toNat_of_nonneg (hJ3_nn C1_stat hC1s_ch)
      exact_mod_cast this
    rw [hJeq]
    have hcpQ : (cpConst kM : ℚ) ≤ (cpConst kW : ℚ) := by exact_mod_cast hcp_mono
    have hcsQ : (csConst kM : ℚ) ≤ (csConst kW : ℚ) := by exact_mod_cast hcs_mono
    have hJnnQ : (0 : ℚ) ≤ (J3 C1_stat : ℚ) := by exact_mod_cast hJ3_nn C1_stat hC1s_ch
    nlinarith [sq_nonneg (C1_stat.1 : ℚ)]
  have hstat_union : ((Γ_s0 ∪ Γ_s1).card : ℚ) ≤
      if selfCascade then
        (cpConst kW : ℚ) * (C1_stat.1 : ℚ) ^ 2 + (csConst kW : ℚ) * ((J3 C1_stat).toNat : ℚ)
      else
        (cpConst kW : ℚ) * ((C0_stat.1 : ℚ) ^ 2 + (C1_stat.1 : ℚ) ^ 2) +
          (csConst kW : ℚ) * (((J3 C0_stat).toNat : ℚ) + ((J3 C1_stat).toNat : ℚ)) := by
    cases hsc : selfCascade
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hu : ((Γ_s0 ∪ Γ_s1).card : ℚ) ≤ (Γ_s0.card : ℚ) + (Γ_s1.card : ℚ) := by
        exact_mod_cast Finset.card_union_le Γ_s0 Γ_s1
      linarith [hu, hs0_cnt, hs1_cnt]
    · simp only [↓reduceIte]
      have heqS : Γ_s0 = Γ_s1 := by dsimp only [Γ_s0, Γ_s1]; rw [hself hsc]
      rw [heqS, Finset.union_idempotent]; exact hs1_cnt
  -- On `Γ_clean`, ALL mixed Hasse tests of `H0'` and `H1'` vanish!
  have hclean_H0 : ∀ γ ∈ Γ_clean, ∀ r0 ≤ g0, ∀ r1 ≤ g0,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0 := fun γ hγ => by
    have hns := (Finset.mem_sdiff.mp hγ).2
    have hγG := (Finset.mem_sdiff.mp hγ).1
    refine hH0_van γ hγG fun h0 => hns (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγG, h0⟩))
  have hclean_H1 : ∀ γ ∈ Γ_clean, ∀ r0 ≤ g1, ∀ r1 ≤ g1,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H1'))) = 0 := fun γ hγ => by
    have hns := (Finset.mem_sdiff.mp hγ).2
    have hγG := (Finset.mem_sdiff.mp hγ).1
    refine hH1_van γ hγG fun h0 => hns (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγG, h0⟩))
  -- Step 2: Factor `F0 := sourceToPoly4 (banks.P1 0)` into pairwise non-associate irreducible factors!
  let F_one (j : Fin 9) : Poly4 := sourceToPoly4 (banks.P1 j)
  have h1p_one : ∀ j : Fin 9, Koala7000.Anchor25Q.IsOnePole (banks.P1 j) := fun j =>
    Koala7000.Anchor25Q.isOnePole_of_rect (Koala7000.Plucker.triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ (banks.P1_amb j))
  have hcap_one : ∀ j : Fin 9, HasCap3 (((ones j).D, (ones j).t, (ones j).u), (ones j).A) (F_one j) := fun j =>
    sourceToPoly4_hasCap3 (Koala7000.Plucker.triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ (banks.P1_amb j))
  have hne_one : ∀ j : Fin 9, F_one j ≠ 0 := fun j h0 => banks.P1_ne j <| by
    have h4 : Koala7000.Anchor25Q.toPoly4 (banks.P1 j) = 0 :=
      MvPolynomial.map_injective (algebraMap (Polynomial L) BaseField)
        (IsFractionRing.injective (Polynomial L) BaseField) (by simpa [F_one, sourceToPoly4] using h0)
    rw [← Koala7000.Anchor25Q.ofPoly4_toPoly4 (h1p_one j), h4, map_zero]
  have hvan_one : ∀ (j : Fin 9) (r : ℕ), r ≤ rungOrder j.1 → ∀ γ ∈ Γ,
      MvPolynomial.eval (jetPoint M F γ) (hasseZ4 r (F_one j)) = 0 := fun j r hr γ hγ => by
    rw [← sourceToPoly4_sourceHasse2_zero (h1p_one j) r]
    change MvPolynomial.aeval (jetPoint M F γ) _ = 0
    rw [aeval_jetPoint_sourceToPoly4 M F γ (Koala7000.Anchor25Q.isOnePole_sourceHasse2_zero r (h1p_one j))]
    have hg_eq : ((win banks.wIdx).ones j).g = rungOrder j.1 := (hones_ok j).1
    rw [banks.P1_zero j γ hγ r (by omega), map_zero]
  -- Extract a `Finset Poly4` of pairwise non-associate irreducible factors of `F_one 0`!
  obtain ⟨facs, hfacs_irr, hfacs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors (F_one 0) (hne_one 0)
  -- Deduplicate `facs` up to `Associated`: pick one canonical representative per equivalence class!
  let normFac (p : Poly4) : Poly4 :=
    if h : ∃ q ∈ facs, Associated p q then Classical.choose h else p
  let Primes : Finset Poly4 := facs.toFinset.image normFac
  have hP_irr : ∀ θ ∈ Primes, Irreducible θ := fun θ hθ => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hθ
    have hex : ∃ q ∈ facs, Associated p q := ⟨p, Multiset.mem_toFinset.mp hp, Associated.refl p⟩
    dsimp only [normFac]; rw [dif_pos hex]
    exact (hfacs_irr _ (Classical.choose_spec hex).1).irreducible
  have hP_nonassoc : ∀ θ1 ∈ Primes, ∀ θ2 ∈ Primes, Associated θ1 θ2 → θ1 = θ2 := by
    intro θ1 h1 θ2 h2 hass
    obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp h2
    have hex1 : ∃ q ∈ facs, Associated p1 q := ⟨p1, Multiset.mem_toFinset.mp hp1, Associated.refl p1⟩
    have hex2 : ∃ q ∈ facs, Associated p2 q := ⟨p2, Multiset.mem_toFinset.mp hp2, Associated.refl p2⟩
    have ha1 : Associated p1 (normFac p1) := by dsimp only [normFac]; rw [dif_pos hex1]; exact (Classical.choose_spec hex1).2
    have ha2 : Associated p2 (normFac p2) := by dsimp only [normFac]; rw [dif_pos hex2]; exact (Classical.choose_spec hex2).2
    have h12 : Associated p1 p2 := ha1.trans (hass.trans ha2.symm)
    have hpred : (fun q => q ∈ facs ∧ Associated p1 q) = (fun q => q ∈ facs ∧ Associated p2 q) := by
      ext q; exact ⟨fun ⟨hq, ha⟩ => ⟨hq, h12.symm.trans ha⟩, fun ⟨hq, ha⟩ => ⟨hq, h12.trans ha⟩⟩
    dsimp only [normFac]; rw [dif_pos hex1, dif_pos hex2]
    have hch : ∀ (P Q : Poly4 → Prop) (hP : ∃ q, P q) (hQ : ∃ q, Q q), P = Q →
        Classical.choose hP = Classical.choose hQ := by rintro P _ hP hQ rfl; rfl
    exact hch _ _ hex1 hex2 hpred
  have hP_dvd0 : ∀ θ ∈ Primes, θ ∣ F_one 0 := fun θ hθ => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hθ
    have hex : ∃ q ∈ facs, Associated p q := ⟨p, Multiset.mem_toFinset.mp hp, Associated.refl p⟩
    have hq_in : normFac p ∈ facs := by dsimp only [normFac]; rw [dif_pos hex]; exact (Classical.choose_spec hex).1
    exact (Multiset.dvd_prod hq_in).trans hfacs_assoc.dvd
  have hP_prod_dvd : ∀ (Sub : Finset Poly4) (m : ℕ) (G : Poly4), Sub ⊆ Primes →
      (∀ θ ∈ Sub, θ ^ m ∣ G) → (∏ θ ∈ Sub, θ ^ m) ∣ G := fun Sub m G hSub hd => by
    induction Sub using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have h1 : a ^ m ∣ G := hd a (Finset.mem_insert_self _ _)
      have h2 : (∏ θ ∈ s, θ ^ m) ∣ G := ih (fun x hx => hSub (Finset.mem_insert_of_mem hx))
        (fun x hx => hd x (Finset.mem_insert_of_mem hx))
      have ha_prime : Prime a := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hP_irr a (hSub (Finset.mem_insert_self _ _)))
      -- Pairwise non-associate primes are coprime in UFD `Poly4`, so `a^m` and `∏_{s} θ^m` have `lcm ∣ G`!
      rw [Finset.prod_insert ha]
      have hcop : ∀ θ ∈ s, ¬ (a ∣ θ) := fun θ hθ hdvd => by
        have hθ_irr := hP_irr θ (hSub (Finset.mem_insert_of_mem hθ))
        have hass : Associated a θ := by
          obtain ⟨u, hu⟩ := hdvd
          have hu_u : IsUnit u := (hθ_irr.isUnit_or_isUnit hu).resolve_left ha_prime.not_unit
          exact ⟨hu_u.unit, hu.symm⟩
        exact ha (hP_nonassoc a (hSub (Finset.mem_insert_self _ _)) θ (hSub (Finset.mem_insert_of_mem hθ)) hass ▸ hθ)
      -- By induction on `m` (peeling off factors of `a`):
      have hmul_dvd : ∀ k : ℕ, a ^ k ∣ G → (∏ θ ∈ s, θ ^ m) ∣ G → a ^ k * (∏ θ ∈ s, θ ^ m) ∣ G := by
        intro k; induction k with
        | zero => intro _ h2'; simpa using h2'
        | succ k ihk =>
          intro hak1 hs_dvd
          obtain ⟨Q, hQ⟩ := ihk ((pow_dvd_pow a (Nat.le_succ k)).trans hak1) hs_dvd
          have ha_dvd_prodQ : a ^ (k + 1) ∣ a ^ k * (∏ θ ∈ s, θ ^ m) * Q := by rwa [← hQ]
          have ha_dvd_sQ : a ∣ (∏ θ ∈ s, θ ^ m) * Q := by
            obtain ⟨R, hR⟩ := ha_dvd_prodQ
            refine ⟨R, mul_left_cancel₀ (pow_ne_zero k ha_prime.ne_zero) ?_⟩
            rw [pow_succ] at hR; linear_combination hR
          have ha_ndvd_s : ¬ (a ∣ ∏ θ ∈ s, θ ^ m) := fun hd_s => by
            have hprod_prime : ∀ t : Finset Poly4, a ∣ ∏ θ ∈ t, θ ^ m → ∃ θ ∈ t, a ∣ θ ^ m := by
              intro t; induction t using Finset.induction_on with
              | empty => intro h1'; rw [Finset.prod_empty] at h1'; exact (ha_prime.not_isUnit (isUnit_of_dvd_one h1')).elim
              | insert b t hb iht =>
                intro h1'; rw [Finset.prod_insert hb] at h1'
                rcases ha_prime.dvd_or_dvd h1' with hL | hR
                · exact ⟨b, Finset.mem_insert_self _ _, hL⟩
                · obtain ⟨θ, hθt, hθd⟩ := iht hR; exact ⟨θ, Finset.mem_insert_of_mem hθt, hθd⟩
            obtain ⟨θ, hθs, hθd⟩ := hprod_prime s hd_s
            exact hcop θ hθs (ha_prime.dvd_of_dvd_pow hθd)
          have ha_Q : a ∣ Q := (ha_prime.dvd_or_dvd ha_dvd_sQ).resolve_left ha_ndvd_s
          obtain ⟨Q', rfl⟩ := ha_Q
          exact ⟨Q', by rw [hQ, pow_succ]; ring⟩
      exact hmul_dvd m h1 h2
  have hP_cov : ∀ γ ∈ Γ_clean, ∃ θ ∈ Primes, MvPolynomial.eval (jetPoint M F γ) θ = 0 := fun γ hγ => by
    have h0 : MvPolynomial.eval (jetPoint M F γ) (F_one 0) = 0 := by
      simpa [hasseZ4_zero] using hvan_one 0 0 le_rfl γ (Finset.mem_sdiff.mp hγ).1
    obtain ⟨u, hu⟩ := hfacs_assoc
    have hprod0 : MvPolynomial.eval (jetPoint M F γ) facs.prod = 0 := by
      have h1 : MvPolynomial.eval (jetPoint M F γ) (facs.prod * (u : Poly4)) = 0 := by rwa [hu]
      rw [map_mul] at h1
      have hu_ne : MvPolynomial.eval (jetPoint M F γ) (u : Poly4) ≠ 0 := by
        intro h0u
        have h1u := congrArg (MvPolynomial.eval (jetPoint M F γ)) u.mul_inv
        rw [map_mul, map_one, h0u, zero_mul] at h1u; exact zero_ne_one h1u
      exact (mul_eq_zero.mp h1).resolve_right hu_ne
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod0
    obtain ⟨p, hp_in, hp0⟩ := Multiset.mem_map.mp hprod0
    have hθ_in : normFac p ∈ Primes := Finset.mem_image.mpr ⟨p, Multiset.mem_toFinset.mpr hp_in, rfl⟩
    have hex : ∃ q ∈ facs, Associated p q := ⟨p, hp_in, Associated.refl p⟩
    have hass : Associated p (normFac p) := by dsimp only [normFac]; rw [dif_pos hex]; exact (Classical.choose_spec hex).2
    obtain ⟨v, hv⟩ := hass
    refine ⟨normFac p, hθ_in, ?_⟩
    rw [← hv, map_mul, hp0, zero_mul]
  -- Step 3: Partition `Primes` into fixed-fee groups (`z`-only, static-lower, moving-value) and 10 Abel stages (`0..9`)!
  let Γ_θ (θ : Poly4) : Finset K := Γ_clean.filter fun γ => MvPolynomial.eval (jetPoint M F γ) θ = 0
  let P_zonly := Primes.filter fun θ => (exactClass3 θ).1.1 = 0
  let P_statLo := Primes.filter fun θ => 1 ≤ (exactClass3 θ).1.1 ∧ (exactClass3 θ).2 = 0 ∧ (exactClass3 θ).1.2.2 = 0
  let P_movVal := Primes.filter fun θ => 1 ≤ (exactClass3 θ).1.1 ∧ 1 ≤ (exactClass3 θ).2 ∧ (exactClass3 θ).1.2.1 = 0
  let P_st0 := Primes.filter fun θ => (exactClass3 θ).2 = 0 ∧ 1 ≤ (exactClass3 θ).1.2.2
  let P_movHi := Primes.filter fun θ => 1 ≤ (exactClass3 θ).2 ∧ 1 ≤ (exactClass3 θ).1.2.1
  -- For each `θ ∈ P_movHi`, assign its exact killing stage `stageOf θ ∈ {1..9}`:
  -- `θ` is killed at stage `j ∈ {1..8}` iff `j` is the least index with `∃ r ≤ rungOrder j, ¬ (θ ∣ hasseZ4 r (F_one j))`;
  -- otherwise `stageOf θ = 9` (and `θ^13 ∣ F_one 8`!).
  let killedAt (θ : Poly4) (j : ℕ) : Prop :=
    if h : j < 9 then ∃ r ≤ rungOrder j, ¬ (θ ∣ hasseZ4 r (F_one ⟨j, h⟩)) else True
  let stageOf (θ : Poly4) : ℕ := stageOf9 (killedAt θ)
  let P_stage (s : ℕ) : Finset Poly4 :=
    if s = 0 then P_st0 else P_movHi.filter fun θ => stageOf θ = s
  let later := P_movHi.filter fun φ => 3 ≤ stageOf φ
  let common : Poly4 := ∏ φ ∈ later, φ
  have hlater : later ⊆ Primes := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  let assigned (s : ℕ) (θ : Poly4) : Finset K :=
    if 1 ≤ s ∧ s ≤ 2 then
      (Γ_θ θ).filter fun γ => MvPolynomial.eval (jetPoint M F γ) common ≠ 0
    else Γ_θ θ
  have hassigned (s : ℕ) (θ : Poly4) : assigned s θ ⊆ Γ_θ θ := by
    dsimp only [assigned]; split
    · exact Finset.filter_subset _ _
    · exact fun _ h => h
  -- Bounds on fixed-fee groups:
  have hcap0_le : leClass3 (exactClass3 (F_one 0)) (((ones 0).D, (ones 0).t, (ones 0).u), (ones 0).A) :=
    leClass3_exactClass3_of_hasCap3 (hcap_one 0)
  have hsum_sub_le : ∀ (Sub : Finset Poly4), Sub ⊆ Primes →
      (∑ θ ∈ Sub, (exactClass3 θ).1.1) ≤ (ones 0).D ∧
      (∑ θ ∈ Sub, (exactClass3 θ).1.2.1) ≤ (ones 0).t ∧
      (∑ θ ∈ Sub, (exactClass3 θ).1.2.2) ≤ (ones 0).u ∧
      (∑ θ ∈ Sub, (exactClass3 θ).2) ≤ (ones 0).A := fun Sub hSub => by
    have hdvd := hP_prod_dvd Sub 1 (F_one 0) hSub (fun θ hθ => by simpa using hP_dvd0 θ (hSub hθ))
    simp only [pow_one] at hdvd
    have hle := exactClass3_le_of_dvd (hne_one 0) hdvd
    rw [exactClass3_prod Sub (fun θ => θ) (fun θ hθ => (hP_irr θ (hSub hθ)).ne_zero)] at hle
    exact ⟨hle.1.1.trans hcap0_le.1.1, hle.1.2.1.trans hcap0_le.1.2.1,
      hle.1.2.2.trans hcap0_le.1.2.2, hle.2.trans hcap0_le.2⟩
  -- 3a. `z`-only primes (`d = 0`): each has `a ≥ 1` (since non-unit!) and `≤ 1` shift -> total `≤ a_0`!
  have hzonly_cnt : ((P_zonly.biUnion Γ_θ).card : ℚ) ≤ ((ones 0).A : ℚ) := by
    have hbi : ((P_zonly.biUnion Γ_θ).card : ℚ) ≤ ∑ θ ∈ P_zonly, ((Γ_θ θ).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsumQ : (∑ θ ∈ P_zonly, ((exactClass3 θ).2 : ℚ)) ≤ ((ones 0).A : ℚ) := by
      exact_mod_cast (hsum_sub_le P_zonly (Finset.filter_subset _ _)).2.2.2
    refine hbi.trans ((Finset.sum_le_sum fun θ hθ => ?_).trans hsumQ)
    obtain ⟨hθP, hd0⟩ := Finset.mem_filter.mp hθ
    have hθ_irr := hP_irr θ hθP
    have ha1 : 1 ≤ (exactClass3 θ).2 := by
      by_contra ha0; have haz : (exactClass3 θ).2 = 0 := by omega
      have htd : θ.totalDegree = 0 := by
        rw [MvPolynomial.totalDegree]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
        obtain ⟨h1, _, _, h4⟩ := hasCap3_exactClass3 θ m hm
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]; omega
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
      have hc0 : θ.coeff 0 ≠ 0 := fun h0 => hθ_irr.ne_zero (by rw [hC, h0, map_zero])
      exact hθ_irr.not_isUnit (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
    -- `θ` depends ONLY on `X 3`, so `θ = aeval (X 3) q` for a nonzero univariate `q` -> `vertical_prime_count`!
    have hθ_vert : ∃ f : Polynomial BaseField, f ≠ 0 ∧ Polynomial.aeval (MvPolynomial.X 3) f ∈ Ideal.span {θ} := by
      let q : Polynomial BaseField := ∑ m ∈ θ.support, Polynomial.monomial (m 3) (θ.coeff m)
      have hq_eq : Polynomial.aeval (MvPolynomial.X (3 : Fin 4) : Poly4) q = θ := by
        dsimp only [q]; rw [map_sum]
        conv_rhs => rw [← θ.support_sum_monomial_coeff]
        refine Finset.sum_congr rfl fun m hm => ?_
        have h012 := (hasCap3_exactClass3 θ m hm).1
        rw [hd0] at h012
        have hm_eq : m = Finsupp.single 3 (m 3) := by ext j; fin_cases j <;> simp <;> omega
        rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial, mul_one, ← hm_eq]
      exact ⟨q, fun h0 => hθ_irr.ne_zero (by rw [← hq_eq, h0, map_zero]), by rw [hq_eq]; exact Ideal.subset_span rfl⟩
    have hprime : (Ideal.span {θ}).IsPrime :=
      (Ideal.span_singleton_prime hθ_irr.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hθ_irr)
    have hcard1 : (Γ_θ θ).card ≤ 1 := vertical_prime_count M F hprime hθ_vert fun γ hγ =>
      (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (Finset.mem_filter.mp hγ).2)
    exact_mod_cast hcard1.trans ha1
  -- 3b. Static lower (`a = 0, u = 0`): product `G_lo := ∏_{P_statLo} θ` -> `static_lower_count` (`cpConst kW * D_0^2`)!
  have hstatLo_cnt : ((P_statLo.biUnion Γ_θ).card : ℚ) ≤ (cpConst kW : ℚ) * ((ones 0).D : ℚ) ^ 2 := by
    let G_lo : Poly4 := ∏ θ ∈ P_statLo, θ
    have hG_ne : G_lo ≠ 0 := Finset.prod_ne_zero_iff.mpr fun θ hθ => (hP_irr θ (Finset.mem_filter.mp hθ).1).ne_zero
    have hG_ex := exactClass3_prod P_statLo (fun θ => θ) (fun θ hθ => (hP_irr θ (Finset.mem_filter.mp hθ).1).ne_zero)
    have hG_cap : HasCap3 (((ones 0).D, (ones 0).D, 0), 0) G_lo := by
      have h0 := hsum_sub_le P_statLo (Finset.filter_subset _ _)
      have hu0 : ∑ θ ∈ P_statLo, (exactClass3 θ).1.2.2 = 0 :=
        Finset.sum_eq_zero fun θ hθ => (Finset.mem_filter.mp hθ).2.2.2
      have ha0 : ∑ θ ∈ P_statLo, (exactClass3 θ).2 = 0 :=
        Finset.sum_eq_zero fun θ hθ => (Finset.mem_filter.mp hθ).2.2.1
      have hle : leClass3 (exactClass3 G_lo) (((ones 0).D, (ones 0).D, 0), 0) := by
        dsimp only [G_lo]; rw [hG_ex]; simp only [leClass3, leCap3, hu0, ha0]
        refine ⟨⟨h0.1, ?_, le_rfl⟩, le_rfl⟩
        exact (Finset.sum_le_sum fun θ _ => (chamber3_exactClass3 θ).2).trans h0.1
      exact hasCap3_mono (hasCap3_exactClass3 G_lo) hle
    have hG_Z : IsZFree G_lo := isZFree_of_hasCap3 hG_cap
    have hsub_lo : P_statLo.biUnion Γ_θ ⊆ Γ := fun γ hγ => by
      obtain ⟨_, _, hγθ⟩ := Finset.mem_biUnion.mp hγ
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγθ).1).1
    have hon_lo : ∀ γ ∈ P_statLo.biUnion Γ_θ, MvPolynomial.eval (staticJetPoint M F γ) G_lo = 0 := fun γ hγ => by
      rw [eval_staticJetPoint_eq_jetPoint M F γ hG_Z]
      obtain ⟨θ, hθ, hγθ⟩ := Finset.mem_biUnion.mp hγ
      dsimp only [G_lo]; rw [map_prod]
      exact Finset.prod_eq_zero hθ (Finset.mem_filter.mp hγθ).2
    have h1 := static_lower_count M F hlo hhi (hones_ok 0).2.2.2 hG_ne hG_cap hsub_lo hon_lo
    have hcpQ : (cpConst kM : ℚ) ≤ (cpConst kW : ℚ) := by exact_mod_cast hcp_mono
    nlinarith [sq_nonneg ((ones 0).D : ℚ)]
  -- 3c. Moving value (`a ≥ 1, t = 0, d ≥ 1`): each paid `≤ a_θ + p7000 * d_θ` -> total `≤ A_0 + p7000 * D_0`!
  have hmovVal_cnt : ((P_movVal.biUnion Γ_θ).card : ℚ) ≤ ((ones 0).A : ℚ) + (p7000 : ℚ) * ((ones 0).D : ℚ) := by
    have hbi : ((P_movVal.biUnion Γ_θ).card : ℚ) ≤ ∑ θ ∈ P_movVal, ((Γ_θ θ).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hper : ∀ θ ∈ P_movVal, ((Γ_θ θ).card : ℚ) ≤ ((exactClass3 θ).2 : ℚ) + (p7000 : ℚ) * ((exactClass3 θ).1.1 : ℚ) := fun θ hθ => by
      obtain ⟨hθP, _, _, ht0⟩ := Finset.mem_filter.mp hθ
      have hθ_irr := hP_irr θ hθP
      have hu0 : (exactClass3 θ).1.2.2 = 0 := Nat.eq_zero_of_le_zero ((chamber3_exactClass3 θ).1.trans (le_of_eq ht0))
      have hcap_v : HasCap3 (((exactClass3 θ).1.1, 0, 0), (exactClass3 θ).2) θ :=
        hasCap3_mono (hasCap3_exactClass3 θ) (leClass3_mk le_rfl (le_of_eq ht0) (le_of_eq hu0) le_rfl)
      have ha_lt : (exactClass3 θ).2 < p7000 :=
        lt_of_le_of_lt ((exactClass3_le_of_dvd (hne_one 0) (hP_dvd0 θ hθP)).2.trans hcap0_le.2) hA0_lt
      have hmv := moving_value_count M F (by omega) banks.Dpole banks.hres ha_lt hθ_irr.ne_zero hcap_v
        (Γ_R := Γ_θ θ)
        (fun γ hγ => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1)
        (fun γ hγ => (Finset.mem_filter.mp hγ).2)
      exact_mod_cast hmv
    have hsums := hsum_sub_le P_movVal (Finset.filter_subset _ _)
    calc ((P_movVal.biUnion Γ_θ).card : ℚ) ≤ ∑ θ ∈ P_movVal, (((exactClass3 θ).2 : ℚ) + (p7000 : ℚ) * ((exactClass3 θ).1.1 : ℚ)) :=
          hbi.trans (Finset.sum_le_sum hper)
      _ = (∑ θ ∈ P_movVal, ((exactClass3 θ).2 : ℚ)) + (p7000 : ℚ) * ∑ θ ∈ P_movVal, ((exactClass3 θ).1.1 : ℚ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ((ones 0).A : ℚ) + (p7000 : ℚ) * ((ones 0).D : ℚ) :=
          add_le_add (by exact_mod_cast hsums.2.2.2) (mul_le_mul_of_nonneg_left (by exact_mod_cast hsums.1) (Nat.cast_nonneg _))
  -- Measure the surviving prime factors before fixing rates for the first stage.
  let xStage (s : ℕ) (i : Fin 4) : ℕ :=
    if s = 0 then (∑ θ ∈ P_stage 0, coord4 (exactClass3 θ) i) + (∑ θ ∈ P_stage 1, coord4 (exactClass3 θ) i)
    else ∑ θ ∈ P_stage (s + 1), coord4 (exactClass3 θ) i
  have hcur_mono : ∀ (i : Fin 4) (k : ℕ) (hk : k ≤ 7),
      coord4 (ladderCur ones ⟨k + 1, by omega⟩) i ≤ coord4 (ladderCur ones ⟨k, by omega⟩) i := by
    intro i k hk
    rw [ladderCur_succ]
    fin_cases i <;> simp [coord4]
  have htail_le : ∀ (i : Fin 4) (k : ℕ) (hk : k ≤ 8),
      ∑ j ∈ Finset.Icc k 8, xStage j i ≤ coord4 (ladderCur ones ⟨k, by omega⟩) i := by
    intro i k hk
    -- Let `Sub_k` be the union of primes in stages `≥ k + 1` (plus stage 0 when `k = 0`)!
    by_cases hk0 : k = 0
    · subst hk0
      let U0 : Finset Poly4 := P_st0 ∪ P_movHi
      have hU0_sub : U0 ⊆ Primes := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hdisj_0 : Disjoint P_st0 P_movHi := by
        rw [Finset.disjoint_left]; intro θ h1 h2
        have a1 := (Finset.mem_filter.mp h1).2.1; have a2 := (Finset.mem_filter.mp h2).2.1; omega
      have hsum_eq : ∑ j ∈ Finset.Icc 0 8, xStage j i = ∑ θ ∈ U0, coord4 (exactClass3 θ) i := by
        have hI0 : Finset.Icc 0 8 = insert 0 (Finset.Icc 1 8) := by decide
        rw [hI0, Finset.sum_insert (by decide)]
        have hx0 : xStage 0 i = (∑ θ ∈ P_stage 0, coord4 (exactClass3 θ) i) +
            (∑ θ ∈ P_stage 1, coord4 (exactClass3 θ) i) := rfl
        have htail_mov : (∑ θ ∈ P_stage 1, coord4 (exactClass3 θ) i) +
            ∑ j ∈ Finset.Icc 1 8, xStage j i =
            ∑ θ ∈ P_movHi, coord4 (exactClass3 θ) i := by
          have h19 : (∑ θ ∈ P_stage 1, coord4 (exactClass3 θ) i) +
              ∑ j ∈ Finset.Icc 1 8, xStage j i =
              ∑ s ∈ Finset.Icc 1 9, ∑ θ ∈ P_movHi.filter (fun θ => stageOf θ = s), coord4 (exactClass3 θ) i := by
            have hI19 : Finset.Icc 1 9 = insert 1 (Finset.Icc 2 9) := by decide
            rw [hI19, Finset.sum_insert (by decide)]
            refine congrArg₂ (· + ·) (by simp [P_stage]) ?_
            refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
            · intro a _ b _ h; omega
            · intro s hs; simp only [Finset.mem_Icc] at hs; exact ⟨s - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j hj; simp only [Finset.mem_Icc] at hj
              dsimp only [xStage]; rw [ite_eq_right (by omega : j ≠ 0)]; simp [P_stage]
          rw [h19, ← Finset.sum_fiberwise_of_maps_to (g := stageOf) (t := Finset.Icc 1 9)]
          intro θ _; simp only [Finset.mem_Icc]; exact stageOf9_bounds (killedAt θ)
        rw [hx0, Finset.sum_union hdisj_0, add_assoc, htail_mov]; simp [P_stage]
      rw [hsum_eq, ladderCur_zero]
      have h0 := hsum_sub_le U0 hU0_sub
      fin_cases i <;> simp [coord4, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
    · -- `1 ≤ k ≤ 8`: every prime `θ ∈ P_stage (j + 1)` for `j ≥ k` has `stageOf θ ≥ k + 1`, so `θ^(m+1) ∣ F_one m` for all `0 ≤ m ≤ k`!
      let Uk : Finset Poly4 := P_movHi.filter fun θ => k + 1 ≤ stageOf θ
      have hsum_eq : ∑ j ∈ Finset.Icc k 8, xStage j i = ∑ θ ∈ Uk, coord4 (exactClass3 θ) i := by
        have hbij : ∑ j ∈ Finset.Icc k 8, xStage j i =
            ∑ s ∈ Finset.Icc (k + 1) 9, ∑ θ ∈ Uk.filter (fun θ => stageOf θ = s), coord4 (exactClass3 θ) i := by
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro a _ b _ h; omega
          · intro s hs; simp only [Finset.mem_Icc] at hs; exact ⟨s - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj; simp only [Finset.mem_Icc] at hj
            dsimp only [xStage]; rw [ite_eq_right (by omega : j ≠ 0)]
            congr 1; ext θ; simp only [P_stage, Uk, Finset.mem_filter, show j + 1 ≠ 0 by omega, ↓reduceIte]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
            · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        rw [hbij, ← Finset.sum_fiberwise_of_maps_to (g := stageOf) (t := Finset.Icc (k + 1) 9)]
        intro θ hθ; simp only [Finset.mem_Icc]
        exact ⟨(Finset.mem_filter.mp hθ).2, (stageOf9_bounds (killedAt θ)).2⟩
      rw [hsum_eq]
      -- Prove `∑_{θ ∈ Uk} coord4 (exactClass3 θ) i ≤ coord4 (ladderCur ones ⟨m, _⟩) i` for ALL `m ≤ k` by induction on `m`!
      have hUk_sub : Uk ⊆ Primes := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hUk_le : ∀ (m : ℕ) (hm9 : m < 9), m ≤ k →
          ∑ θ ∈ Uk, coord4 (exactClass3 θ) i ≤ coord4 (ladderCur ones ⟨m, hm9⟩) i := fun m => by
        induction m with
        | zero =>
          intro _ _
          rw [ladderCur_zero]
          have h0 := hsum_sub_le Uk hUk_sub
          fin_cases i <;> simp [coord4, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
        | succ m ihm =>
          intro hm9 hmk
          have hprev := ihm (by omega) (by omega)
          -- Every `θ ∈ Uk` has `stageOf θ ≥ k + 1 ≥ m + 2`, so `θ^(rungOrder (m+1)+1) ∣ F_one (m+1)`!
          have hdvd_all : ∀ θ ∈ Uk, θ ^ (rungOrder (m + 1) + 1) ∣ F_one ⟨m + 1, hm9⟩ := fun θ hθ => by
            obtain ⟨hθM, hst_ge⟩ := Finset.mem_filter.mp hθ
            obtain ⟨hθP, ha1, _⟩ := Finset.mem_filter.mp hθM
            have hθ_irr := hP_irr θ hθP
            have ha_lt : θ.degreeOf 3 < p7000 :=
              lt_of_le_of_lt ((exactClass3_le_of_dvd (hne_one 0) (hP_dvd0 θ hθP)).2.trans hcap0_le.2) hA0_lt
            have hnk : ¬ killedAt θ (m + 1) :=
              stageOf9_not_killed (by omega) (by omega)
                (show m + 1 < stageOf9 (killedAt θ) by dsimp only [stageOf] at hst_ge; omega)
            have hall : ∀ r ≤ rungOrder (m + 1), θ ∣ hasseZ4 r (F_one ⟨m + 1, hm9⟩) := fun r hr => by
              by_contra hnd; exact hnk (by simp only [killedAt, dif_pos hm9]; exact ⟨r, hr, hnd⟩)
            exact pow_dvd_of_forall_hasseZ4_dvd hθ_irr ha1 ha_lt (rungOrder (m + 1)) (F_one ⟨m + 1, hm9⟩) hall
          have hprod_dvd := hP_prod_dvd Uk (rungOrder (m + 1) + 1) (F_one ⟨m + 1, hm9⟩) hUk_sub hdvd_all
          have hle_prod := leClass3_trans (exactClass3_le_of_dvd (hne_one ⟨m + 1, hm9⟩) hprod_dvd)
            (leClass3_exactClass3_of_hasCap3 (hcap_one ⟨m + 1, hm9⟩))
          rw [exactClass3_prod Uk (fun θ => θ ^ (rungOrder (m + 1) + 1)) (fun θ hθ => pow_ne_zero _ (hP_irr θ (hUk_sub hθ)).ne_zero)] at hle_prod
          have hsum_sc : ∀ j : Fin 4, ∑ θ ∈ Uk, coord4 (exactClass3 (θ ^ (rungOrder (m + 1) + 1))) j =
              (rungOrder (m + 1) + 1) * ∑ θ ∈ Uk, coord4 (exactClass3 θ) j := fun j => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun θ hθ => ?_
            rw [exactClass3_pow (hP_irr θ (hUk_sub hθ)).ne_zero (rungOrder (m + 1) + 1)]
            fin_cases j <;> rfl
          have hdiv_row : ∑ θ ∈ Uk, coord4 (exactClass3 θ) i ≤
              coord4 (((ones ⟨m + 1, hm9⟩).D, (ones ⟨m + 1, hm9⟩).t, (ones ⟨m + 1, hm9⟩).u), (ones ⟨m + 1, hm9⟩).A) i / (rungOrder (m + 1) + 1) := by
            rw [Nat.le_div_iff_mul_le (by omega), mul_comm, ← hsum_sc i]
            fin_cases i
            · exact hle_prod.1.1
            · exact hle_prod.1.2.1
            · exact hle_prod.1.2.2
            · exact hle_prod.2
          have hg_eq : (ones ⟨m + 1, hm9⟩).g = rungOrder (m + 1) := (hones_ok ⟨m + 1, hm9⟩).1
          rw [ladderCur_succ, hg_eq]
          fin_cases i <;> simp only [coord4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hprev hdiv_row ⊢ <;>
            exact le_min hprev hdiv_row
      exact hUk_le k (by omega) le_rfl

  have htail_ch : Chamber3 (∑ j ∈ Finset.Icc 2 8, xStage j 0,
      ∑ j ∈ Finset.Icc 2 8, xStage j 1, ∑ j ∈ Finset.Icc 2 8, xStage j 2) := by
    unfold Chamber3
    dsimp only
    constructor
    · refine Finset.sum_le_sum fun j hj => ?_
      have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
      simp only [xStage, if_neg hj0]
      exact Finset.sum_le_sum fun θ _ => (chamber3_exactClass3 θ).1
    · refine Finset.sum_le_sum fun j hj => ?_
      have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
      simp only [xStage, if_neg hj0]
      exact Finset.sum_le_sum fun θ _ => (chamber3_exactClass3 θ).2
  obtain ⟨band, hband, hretained, hdischarged, hbill_mono, hbill_tail⟩ :=
    bill_region kW ones xStage (hones_ok 0).2.2.2 hA0_lt htail_ch hcur_mono htail_le
  have hretained_le : leCap3 band.1 (exactClass3 common).1 := by
    have hsum (i : Fin 4) : coord4 (band.1,0) i ≤ ∑ φ ∈ later, coord4 (exactClass3 φ) i := by
      let k : ℕ := 2
      have hk : k ≤ 8 := by decide
      have hk0 : k ≠ 0 := by decide
      let Uk := P_movHi.filter fun φ => k + 1 ≤ stageOf φ
      have hsum_eq : ∑ j ∈ Finset.Icc k 8, xStage j i = ∑ θ ∈ Uk, coord4 (exactClass3 θ) i := by
        have hbij : ∑ j ∈ Finset.Icc k 8, xStage j i =
            ∑ s ∈ Finset.Icc (k + 1) 9, ∑ θ ∈ Uk.filter (fun θ => stageOf θ = s), coord4 (exactClass3 θ) i := by
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro a _ b _ h; omega
          · intro s hs; simp only [Finset.mem_Icc] at hs; exact ⟨s - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj; simp only [Finset.mem_Icc] at hj
            dsimp only [xStage]; rw [ite_eq_right (by omega : j ≠ 0)]
            congr 1; ext θ; simp only [P_stage, Uk, Finset.mem_filter, show j + 1 ≠ 0 by omega, ↓reduceIte]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
            · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        rw [hbij, ← Finset.sum_fiberwise_of_maps_to (g := stageOf) (t := Finset.Icc (k + 1) 9)]
        intro θ hθ; simp only [Finset.mem_Icc]
        exact ⟨(Finset.mem_filter.mp hθ).2, (stageOf9_bounds (killedAt θ)).2⟩
      exact (hretained i).trans hsum_eq.le
    dsimp only [common]
    rw [exactClass3_prod later (fun φ => φ) (fun φ hφ => (hP_irr φ (hlater hφ)).ne_zero)]
    exact ⟨hsum 0, hsum 1, hsum 2⟩
  have hsecond := List.all_eq_true.mp hg2 band hband
  have hfirst := List.all_eq_true.mp hg1 band hband
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfirst hsecond
  -- Step 4: Per-prime linear rate bound for ALL 10 Abel stages `s ∈ {0..9}`!
  have hstage_per : ∀ (s : ℕ) (hs : s < 10) (θ : Poly4), θ ∈ P_stage s →
      ((assigned s θ).card : ℚ) ≤ ∑ i : Fin 4, (ladderRawRate band kW ones C0 B0 g0 C1 B1 g1 ⟨s, hs⟩ i : ℚ) * (coord4 (exactClass3 θ) i : ℚ) := by
    intro s hs θ hθ
    by_cases hs0 : s = 0
    · -- Stage 0: static positive-`E` prime -> `static_surface_irred_count` (`csConst kM * J3 s_θ ≤ csConst kW * M3(s_θ, p0, p0)`)!
      subst hs0
      rw [show assigned 0 θ = Γ_θ θ from rfl]
      have hθ0' : θ ∈ P_st0 := by simpa [P_stage] using hθ
      obtain ⟨hθP, ha0, hu1⟩ := Finset.mem_filter.mp hθ0'
      have hθ_irr := hP_irr θ hθP
      have hθ_le0 := leCap3_trans (exactClass3_le_of_dvd (hne_one 0) (hP_dvd0 θ hθP)).1 hcap0_le.1
      have hθ_Z : IsZFree θ := isZFree_of_hasCap3 (hasCap3_mono (hasCap3_exactClass3 θ) (leClass3_mk le_rfl le_rfl le_rfl (le_of_eq ha0)))
      have hθ_wt : TrueWeightLT θ kM p7000 := by
        -- `θ ∣ F_one 0` and `θ` is `z`-free, so `θ ∣ zCoeff i (F_one 0) = embedL4 (zvCoeff4 (P1 0) i 0)`!
        have hF0_ne : F_one 0 ≠ 0 := hne_one 0
        obtain ⟨i0, hi0⟩ := Koala7000.StaticDiff.exists_zCoeff_ne_zero hF0_ne
        have hcoeff_eq : zCoeff i0 (F_one 0) = embedL4 (zvCoeff4 (banks.P1 0) i0 0) := by
          change zCoeff i0 (sourceToPoly4 (banks.P1 0)) = _
          rw [← sourceToPoly5_coeff_zero (banks.P1 0), zCoeff_coeff_sourceToPoly5]
        have hzv_ne : zvCoeff4 (banks.P1 0) i0 0 ≠ 0 := fun h0 => hi0 (by rw [hcoeff_eq, h0, map_zero])
        have hdvd_i0 : θ ∣ embedL4 (zvCoeff4 (banks.P1 0) i0 0) := by
          rw [← hcoeff_eq]
          obtain ⟨q, hq⟩ := hP_dvd0 θ hθP
          refine ⟨zCoeff i0 q, ?_⟩
          rw [hq]
          apply MvPolynomial.ext; intro m
          rw [Koala7000.FloorBeforeFrob.coeff_zCoeff]
          by_cases hm3 : m 3 = 0
          · rw [ite_eq_left hm3, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
            let s3 : Fin 4 →₀ ℕ := Finsupp.single (3 : Fin 4) i0
            let m1 : Fin 4 →₀ ℕ := m + s3
            have hfl1 : ∑ ab ∈ Finset.antidiagonal m1, θ.coeff ab.1 * q.coeff ab.2 =
                ∑ ab ∈ (Finset.antidiagonal m1).filter (fun ab => ab.1 3 = 0), θ.coeff ab.1 * q.coeff ab.2 := by
              symm; exact Finset.sum_filter_of_ne fun ab _ hne => hθ_Z _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
            have hfl2 : ∑ ab ∈ Finset.antidiagonal m, θ.coeff ab.1 * (zCoeff i0 q).coeff ab.2 =
                ∑ ab ∈ (Finset.antidiagonal m).filter (fun ab => ab.1 3 = 0), θ.coeff ab.1 * (zCoeff i0 q).coeff ab.2 := by
              symm; exact Finset.sum_filter_of_ne fun ab _ hne => hθ_Z _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
            change ∑ ab ∈ Finset.antidiagonal m1, θ.coeff ab.1 * q.coeff ab.2 = _
            rw [hfl1, hfl2]; symm
            refine Finset.sum_bij (fun ab _ => (ab.1, ab.2 + s3)) ?_ ?_ ?_ ?_
            · intro ab hab; obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hab
              exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by dsimp only [m1]; rw [← add_assoc, Finset.mem_antidiagonal.mp hs]), ha⟩
            · intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (add_right_cancel h.2)
            · intro ab hab; obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hab
              have hs' : ab.1 + ab.2 = m + s3 := Finset.mem_antidiagonal.mp hs
              have hb3 : ab.2 3 = i0 := by
                have h3 := congrArg (fun u : Fin 4 →₀ ℕ => u 3) hs'
                simp only [Finsupp.add_apply, s3, Finsupp.single_eq_same, ha, hm3, zero_add] at h3
                exact h3
              refine ⟨(ab.1, ab.2 - s3), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, ha⟩, Prod.ext rfl ?_⟩
              · ext j; by_cases hj : j = 3
                · subst hj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, s3, Finsupp.single_eq_same, ha, hb3, hm3, Nat.sub_self]
                · have hsj : s3 j = 0 := Finsupp.single_eq_of_ne hj
                  have h3 := congrArg (fun u : Fin 4 →₀ ℕ => u j) hs'
                  simp only [Finsupp.add_apply, Finsupp.tsub_apply, hsj, Nat.sub_zero, add_zero] at h3 ⊢
                  exact h3
              · ext j; by_cases hj : j = 3
                · subst hj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, s3, Finsupp.single_eq_same, hb3, Nat.sub_self, zero_add]
                · have hsj : s3 j = 0 := Finsupp.single_eq_of_ne hj
                  simp only [Finsupp.add_apply, Finsupp.tsub_apply, hsj, Nat.sub_zero, add_zero]
            · intro ab hab; obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hab
              have hb3 : ab.2 3 = 0 := by have := congrArg (fun u : Fin 4 →₀ ℕ => u 3) (Finset.mem_antidiagonal.mp hs); simp [ha, hm3] at this; exact this
              rw [Koala7000.FloorBeforeFrob.coeff_zCoeff, ite_eq_left hb3]
          · rw [ite_eq_right hm3]; symm; rw [MvPolynomial.coeff_mul]
            refine Finset.sum_eq_zero fun ab hab => ?_
            rw [Koala7000.FloorBeforeFrob.coeff_zCoeff]
            by_cases hb3 : ab.2 3 = 0
            · have ha3 : ab.1 3 ≠ 0 := fun h0 => hm3 (by have := congrArg (fun u : Fin 4 →₀ ℕ => u 3) (Finset.mem_antidiagonal.mp hab); simp [h0, hb3] at this; exact this.symm)
              rw [show θ.coeff ab.1 = 0 from by by_contra hne; exact ha3 (hθ_Z _ (MvPolynomial.mem_support_iff.mpr hne)), zero_mul]
            · rw [ite_eq_right hb3, mul_zero]
        have hW0_lt : (ones 0).S * T7000 + M.overhead.toNat * ((ones 0).D + (ones 0).w) < p7000 := by
          have hok := Koala7000.MiddleBanks.win_ok banks.wIdx
          -- Directly from `ones 0` bounds in `MiddleBanks7000`: `S * T7000 + hi * (D + w) < p7000`!
          have hW0_hi : (ones 0).S * T7000 + hi * ((ones 0).D + (ones 0).w) < p7000 := by
            have := hok
            unfold Koala7000.MiddleBanks.windowCheck at this
            simp only [Bool.and_eq_true] at this
            have hr0 := this.1.1.1.1.1.1.1.1.1.1.2
            unfold Koala7000.MiddleBanks.rowCheck at hr0
            simp only [Bool.and_eq_true, Nat.ble_eq] at hr0
            have h1 := hr0.1.1.2
            change (ones 0).S * T7000 + 1 * hi * ((ones 0).D + (ones 0).w) + 1 ≤ p7000 at h1
            rw [one_mul] at h1; omega
          have hmul : M.overhead.toNat * ((ones 0).D + (ones 0).w) ≤ hi * ((ones 0).D + (ones 0).w) :=
            Nat.mul_le_mul_right _ banks.hhi
          omega
        have hwtW0 := trueWeightLT_of_dvd_zvCoeff4 (by change 2 ≤ 131071 + M.overhead.toNat; omega) (banks.P1_amb 0) hzv_ne hθ_Z hθ_irr.ne_zero hdvd_i0
        -- Lift `TrueWeightLT θ kM W0` to `TrueWeightLT θ kM p7000`!
        obtain ⟨Q_L, c_L, hc_L, hQ_eq, hQ_bd⟩ := hwtW0
        exact ⟨Q_L, c_L, hc_L, hQ_eq, fun m hm => (hQ_bd m hm).trans hW0_lt⟩
      have hRE : 1 ≤ θ.degreeOf 2 := by
        have hne_s : θ.support.Nonempty := MvPolynomial.support_nonempty.mpr hθ_irr.ne_zero
        obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun s : Fin 4 →₀ ℕ => s 2)
        have h1 : m 2 = (exactClass3 θ).1.2.2 := by
          change m 2 = θ.support.sup (fun s : Fin 4 →₀ ℕ => s 2)
          rw [← Finset.sup'_eq_sup hne_s]; exact hmax.symm
        rw [MvPolynomial.degreeOf_eq_sup]; have := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm; omega
      have hcnt := static_surface_irred_count M F hlo hhi (chamber3_exactClass3 θ) hu1
        (lt_of_le_of_lt hθ_le0.1 (hones_ok 0).2.2.2) hθ_irr
        (hasCap3_mono (hasCap3_exactClass3 θ) (leClass3_mk le_rfl le_rfl le_rfl (le_of_eq ha0))) hRE hθ_wt
        (Γ_R := Γ_θ θ)
        (fun γ hγ => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1)
        (fun γ hγ => by rw [eval_staticJetPoint_eq_jetPoint M F γ hθ_Z]; exact (Finset.mem_filter.mp hγ).2)
      let p0 : Cap3 := ((ones 0).D, (ones 0).t, (ones 0).u)
      have hp0_ch : Chamber3 p0 := ⟨(hones_ok 0).2.1, (hones_ok 0).2.2.1⟩
      have hJ_le_M : J3 (exactClass3 θ).1 ≤ M3 (exactClass3 θ).1 p0 p0 := by
        have hθc := chamber3_exactClass3 θ
        rw [← M3_diag]
        calc M3 (exactClass3 θ).1 (exactClass3 θ).1 (exactClass3 θ).1
            ≤ M3 (exactClass3 θ).1 (exactClass3 θ).1 p0 := M3_mono_right hθc hθc hθ_le0
          _ = M3 (exactClass3 θ).1 p0 (exactClass3 θ).1 := M3_symm23 _ _ _
          _ ≤ M3 (exactClass3 θ).1 p0 p0 := M3_mono_right hθc hp0_ch hθ_le0
      have hM_decomp : (M3 (exactClass3 θ).1 p0 p0 : ℚ) =
          ∑ i : Fin 4, ((M3 (eAxis i).1 p0 p0).toNat : ℚ) * (coord4 (exactClass3 θ) i : ℚ) := by
        have h0 := M3Z_axis_nonneg hp0_ch hp0_ch
        have hsym : ∀ a b c : ℤ × ℤ × ℤ, M3Z c a b = M3Z a b c := fun a b c => by unfold M3Z; ring
        have hnn0 : 0 ≤ M3 (eAxis 0).1 p0 p0 := by
          change 0 ≤ M3Z (1, 0, 0) (cap3Z p0) (cap3Z p0); rw [hsym]; exact h0.1
        have hnn1 : 0 ≤ M3 (eAxis 1).1 p0 p0 := by
          change 0 ≤ M3Z (0, 1, 0) (cap3Z p0) (cap3Z p0); rw [hsym]; exact h0.2.1
        have hnn2 : 0 ≤ M3 (eAxis 2).1 p0 p0 := by
          change 0 ≤ M3Z (0, 0, 1) (cap3Z p0) (cap3Z p0); rw [hsym]; exact h0.2.2
        have hz3 : M3 (eAxis 3).1 p0 p0 = 0 := by unfold M3 M3Z cap3Z eAxis; dsimp; ring
        rw [Fin.sum_univ_four]
        simp only [coord4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hz3, Int.toNat_zero, Nat.cast_zero, zero_mul, add_zero]
        have hc0 : ((M3 (eAxis 0).1 p0 p0).toNat : ℚ) = (M3 (eAxis 0).1 p0 p0 : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnn0
        have hc1 : ((M3 (eAxis 1).1 p0 p0).toNat : ℚ) = (M3 (eAxis 1).1 p0 p0 : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnn1
        have hc2 : ((M3 (eAxis 2).1 p0 p0).toNat : ℚ) = (M3 (eAxis 2).1 p0 p0 : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnn2
        rw [hc0, hc1, hc2]
        have hlin : M3 (exactClass3 θ).1 p0 p0 =
            ((exactClass3 θ).1.1 : ℤ) * M3 (eAxis 0).1 p0 p0 +
            ((exactClass3 θ).1.2.1 : ℤ) * M3 (eAxis 1).1 p0 p0 +
            ((exactClass3 θ).1.2.2 : ℤ) * M3 (eAxis 2).1 p0 p0 := by
          unfold M3 M3Z cap3Z eAxis; dsimp; ring
        rw [hlin]; push_cast; ring
      have hcsQ : (csConst kM : ℚ) ≤ (csConst kW : ℚ) := by exact_mod_cast hcs_mono
      have hJnn : (0 : ℚ) ≤ (J3 (exactClass3 θ).1 : ℚ) := by exact_mod_cast hJ3_nn _ (chamber3_exactClass3 θ)
      have hJ_le_MQ : (J3 (exactClass3 θ).1 : ℚ) ≤ (M3 (exactClass3 θ).1 p0 p0 : ℚ) := by exact_mod_cast hJ_le_M
      have hRHS_eq : ∑ i : Fin 4, (ladderRawRate band kW ones C0 B0 g0 C1 B1 g1 ⟨0, hs⟩ i : ℚ) * (coord4 (exactClass3 θ) i : ℚ) =
          (csConst kW : ℚ) * (M3 (exactClass3 θ).1 p0 p0 : ℚ) := by
        rw [hM_decomp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold ladderRawRate; dsimp only [p0]; push_cast; ring
      rw [hRHS_eq]
      exact hcnt.trans (mul_le_mul hcsQ hJ_le_MQ hJnn (Nat.cast_nonneg _))
    · -- Stage `s ∈ {1..9}`: `θ ∈ P_movHi`, `stageOf θ = s`!
      have hθ' : θ ∈ P_movHi.filter (fun θ => stageOf θ = s) := by simpa [P_stage, hs0] using hθ
      have hθf := Finset.mem_filter.mp hθ'
      obtain ⟨hθP, ha1, ht1⟩ := Finset.mem_filter.mp hθf.1
      have hst_eq : stageOf θ = s := hθf.2
      have hθ_irr := hP_irr θ hθP
      have ha_lt : θ.degreeOf 3 < p7000 :=
        lt_of_le_of_lt ((exactClass3_le_of_dvd (hne_one 0) (hP_dvd0 θ hθP)).2.trans hcap0_le.2) hA0_lt
      -- For every `m < s` (`1 ≤ m ≤ 8`), `¬ killedAt θ m`, hence `θ ^ (rungOrder m + 1) ∣ F_one m`!
      have hdvd_prev : ∀ (m : ℕ) (hm9 : m < 9), m < s → θ ^ (rungOrder m + 1) ∣ F_one ⟨m, hm9⟩ := fun m hm9 hms => by
        by_cases hm0 : m = 0
        · subst hm0; simpa [rungOrder] using hP_dvd0 θ hθP
        · have hnk : ¬ killedAt θ m :=
            stageOf9_not_killed (by omega) (by omega) (by rw [← hst_eq] at hms; exact hms)
          have hall : ∀ r ≤ rungOrder m, θ ∣ hasseZ4 r (F_one ⟨m, hm9⟩) := by
            intro r hr; by_contra hnd; exact hnk (by simp only [killedAt, dif_pos hm9]; exact ⟨r, hr, hnd⟩)
          exact pow_dvd_of_forall_hasseZ4_dvd hθ_irr ha1 ha_lt (rungOrder m) (F_one ⟨m, hm9⟩) hall
      -- Therefore `leClass3 (exactClass3 θ) (ladderCur ones ⟨s - 1, _⟩)`!
      have hle_cur : ∀ (m : ℕ) (hm9 : m < 9), m < s →
          leClass3 (exactClass3 θ) (ladderCur ones ⟨m, hm9⟩) := fun m => by
        induction m with
        | zero =>
          intro hm9 _; rw [ladderCur_zero]
          exact leClass3_trans (exactClass3_le_of_dvd (hne_one 0) (hP_dvd0 θ hθP)) hcap0_le
        | succ m ihm =>
          intro hm9 hms
          have hprev := ihm (by omega) (by omega)
          have hd := hdvd_prev (m + 1) hm9 hms
          have hpow := exactClass3_le_of_dvd (hne_one ⟨m + 1, hm9⟩) hd
          rw [exactClass3_pow hθ_irr.ne_zero (rungOrder (m + 1) + 1)] at hpow
          have hle_row := leClass3_trans hpow (leClass3_exactClass3_of_hasCap3 (hcap_one ⟨m + 1, hm9⟩))
          have hg_eq : (ones ⟨m + 1, hm9⟩).g = rungOrder (m + 1) := (hones_ok ⟨m + 1, hm9⟩).1
          rw [ladderCur_succ, hg_eq]
          simp only [leClass3, leCap3, scaleClass3, scaleCap3] at hprev hle_row ⊢
          refine ⟨⟨le_min hprev.1.1 (Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; exact hle_row.1.1)),
            le_min hprev.1.2.1 (Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; exact hle_row.1.2.1)),
            le_min hprev.1.2.2 (Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; exact hle_row.1.2.2))⟩,
            le_min hprev.2 (Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; exact hle_row.2))⟩
      have hcur_ch : ∀ j : Fin 9, Chamber3 (ladderCur ones j).1 := fun j => by
        rcases j with ⟨j, hj⟩
        induction j with
        | zero =>
          rw [ladderCur_zero]; exact ⟨(hones_ok 0).2.1, (hones_ok 0).2.2.1⟩
        | succ j ihj =>
          have hp := ihj (by omega)
          have hr := hones_ok ⟨j + 1, hj⟩
          rw [ladderCur_succ]
          exact ⟨min_le_min hp.1 (Nat.div_le_div_right (c := (ones ⟨j + 1, hj⟩).g + 1) hr.2.1),
            min_le_min hp.2 (Nat.div_le_div_right (c := (ones ⟨j + 1, hj⟩).g + 1) hr.2.2.1)⟩
      by_cases hs9 : s < 9
      · -- Stages `s ∈ {1..8}`: `killedAt θ s` holds -> partner is `hasseZ4 r (F_one s)`!
        have hkill : killedAt θ s := stageOf9_killed (by omega) (by omega) hst_eq
        simp only [killedAt, dif_pos hs9] at hkill
        have hrate_ch : Chamber3 (rateCap band ones ⟨s - 1, by omega⟩).1 := by
          by_cases hs1 : s = 1
          · subst hs1; exact hfirst.1
          by_cases hs2 : s = 2
          · subst hs2; exact hsecond.1
          · simp only [rateCap, if_neg (show ¬ s - 1 < 2 by omega)]
            exact hcur_ch _
        have hle_rate : leClass3 (exactClass3 θ) (rateCap band ones ⟨s - 1, by omega⟩) := by
          by_cases hs1 : s = 1
          · subst hs1
            have hsingle (i : Fin 4) : coord4 (exactClass3 θ) i ≤ coord4 (rateCap band ones 0) i := by
              refine le_trans ?_ (hdischarged i).1
              simp only [xStage, if_pos rfl]
              exact (Finset.single_le_sum (f := fun v => coord4 (exactClass3 v) i)
                (fun _ _ => Nat.zero_le _) hθ).trans (Nat.le_add_left _ _)
            exact leClass3_mk (hsingle 0) (hsingle 1) (hsingle 2) (hsingle 3)
          by_cases hs2 : s = 2
          · subst hs2
            have hsingle (i : Fin 4) : coord4 (exactClass3 θ) i ≤ coord4 (rateCap band ones 1) i := by
              refine le_trans ?_ (hdischarged i).2
              exact Finset.single_le_sum (f := fun v => coord4 (exactClass3 v) i)
                (fun _ _ => Nat.zero_le _) hθ
            exact leClass3_mk (hsingle 0) (hsingle 1) (hsingle 2) (hsingle 3)
          · simp only [rateCap, if_neg (show ¬ s - 1 < 2 by omega)]
            exact hle_cur (s - 1) (by omega) (by omega)
        let y : Class3 := (((ones ⟨s,hs9⟩).D,(ones ⟨s,hs9⟩).t,(ones ⟨s,hs9⟩).u),(ones ⟨s,hs9⟩).A)
        let x := rateCap band ones ⟨s - 1, by omega⟩
        have finish (a b : Class3) (Q : Poly4) (hca : Chamber3 a.1) (hcb : Chamber3 b.1)
            (he : leClass3 (exactClass3 θ) a) (hnQ : ¬ θ ∣ Q) (hcQ : HasCap3 b Q)
            (hgs : pairGuardsBool kW a b C0 B0 g0 C1 B1 g1 = true)
            (hvQ : ∀ γ ∈ assigned s θ, MvPolynomial.eval (jetPoint M F γ) Q = 0)
            (hrate : ∀ i, pairRatesNat kW a b C0 B0 g0 C1 B1 g1 i ≤
              ladderRawRate band kW ones C0 B0 g0 C1 B1 g1 ⟨s, hs⟩ i) :
            ((assigned s θ).card : ℚ) ≤ ∑ i : Fin 4,
              (ladderRawRate band kW ones C0 B0 g0 C1 B1 g1 ⟨s, hs⟩ i : ℚ) * (coord4 (exactClass3 θ) i : ℚ) := by
          refine le_trans (cascade_pair_bound M F hlo hhi banks.Dpole banks.hres h22J hk_le
            (chamber3_exactClass3 θ) hca hcb he hθ_irr hnQ (hasCap3_exactClass3 θ) hcQ
            hC0_ch hC1_ch hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg hH0'_cap hH1'_deg hH1'_cap hgs
            (fun γ hγ => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hassigned s θ hγ)).1).1)
            (fun γ hγ => (Finset.mem_filter.mp (hassigned s θ hγ)).2)
            hvQ
            (fun γ hγ => hclean_H0 γ (Finset.mem_filter.mp (hassigned s θ hγ)).1)
            (fun γ hγ => hclean_H1 γ (Finset.mem_filter.mp (hassigned s θ hγ)).1)) ?_
          exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (hrate i)) (Nat.cast_nonneg _)
        by_cases hearly : s ≤ 2
        · have hsord : rungOrder s = s := if_neg (by omega)
          have hall : ∀ φ ∈ later, φ ^ (s + 1) ∣ F_one ⟨s,hs9⟩ := by
            intro φ hφ
            obtain ⟨hm,hst⟩ := Finset.mem_filter.mp hφ
            obtain ⟨hp,ha,_⟩ := Finset.mem_filter.mp hm
            have hlt : φ.degreeOf 3 < p7000 :=
              lt_of_le_of_lt ((exactClass3_le_of_dvd (hne_one 0) (hP_dvd0 φ hp)).2.trans hcap0_le.2) hA0_lt
            have hk : ¬ killedAt φ s := stageOf9_not_killed (by omega) (by omega)
              (show s < stageOf9 (killedAt φ) by dsimp only [stageOf] at hst;omega)
            apply pow_dvd_of_forall_hasseZ4_dvd (hP_irr φ hp) ha hlt
            intro r hr
            by_contra hnd
            apply hk
            simp only [killedAt,dif_pos hs9,hsord]
            exact ⟨r,hr,hnd⟩
          have hd : common ^ (s+1) ∣ F_one ⟨s,hs9⟩ := by
            dsimp only [common]
            rw [← Finset.prod_pow]
            exact hP_prod_dvd later (s+1) _ hlater hall
          rw [hsord] at hkill
          obtain ⟨Q,hnQ,hcQ,hvQ⟩ := choose_remnant (s := s)
            (hne_one ⟨s,hs9⟩) hd hretained_le (hcap_one ⟨s,hs9⟩) hkill
          have hgr : remGuards band kW x y s C0 B0 g0 C1 B1 g1 = true := by
            rcases (show s = 1 ∨ s = 2 by omega) with rfl | rfl
            · exact hfirst.2
            · exact hsecond.2
          refine finish x (remPartner band y s) Q hrate_ch ?_ hle_rate hnQ hcQ hgr ?_ ?_
          · exact ⟨le_max_right _ _,le_max_right _ _⟩
          · intro γ hγ
            have hv (r : ℕ) (hr : r ≤ s) : MvPolynomial.eval (jetPoint M F γ) (hasseZ4 r (F_one ⟨s,hs9⟩)) = 0 :=
              hvan_one ⟨s,hs9⟩ r (hsord.symm ▸ hr) γ
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hassigned s θ hγ)).1).1
            simp only [assigned,if_pos (show 1 ≤ s ∧ s ≤ 2 by omega)] at hγ
            exact hvQ _ (Finset.mem_filter.mp hγ).2 hv
          · rcases (show s = 1 ∨ s = 2 by omega) with rfl | rfl
            · exact fun _ => le_rfl
            · exact fun _ => le_rfl
        · obtain ⟨r,hr,hndvd⟩ := hkill
          have hgs : pairGuardsBool kW x y C0 B0 g0 C1 B1 g1 = true := by
            have hc : s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by omega
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hg3
            · exact hg4
            · exact hg5
            · exact hg6
            · exact hg7
            · exact hg8
          refine finish x y (hasseZ4 r (F_one ⟨s,hs9⟩)) hrate_ch
            ⟨(hones_ok ⟨s,hs9⟩).2.1,(hones_ok ⟨s,hs9⟩).2.2.1⟩ hle_rate hndvd ?_ hgs ?_ ?_
          · exact hasCap3_mono (Koala7000.FloorBeforeFrob.hasCap3_hasseZ4 r (hcap_one ⟨s, hs9⟩))
              (leClass3_mk le_rfl le_rfl le_rfl (Nat.sub_le _ _))
          · intro γ hγ
            exact hvan_one ⟨s, hs9⟩ r hr γ (Finset.mem_sdiff.mp
              (Finset.mem_filter.mp (hassigned s θ hγ)).1).1
          · cases s with
            | zero => omega
            | succ s' =>
              dsimp only [x,y]
              simp only [ladderRawRate, dite_eq_left hs9, Nat.add_sub_cancel, rateCap,
                if_neg (show ¬ s' < 2 by omega), le_refl, forall_const]
      · -- Stage `s = 9`: `θ^13 ∣ F_one 8` -> partner via `D2 θ` (if `u = 0`) or `Anchor25Q` (if `u ≥ 1`)!
        have hs_eq9 : s = 9 := by omega
        subst hs_eq9
        rw [show assigned 9 θ = Γ_θ θ from rfl]
        have hdvd13 : θ ^ 13 ∣ F_one ⟨8, by decide⟩ := hdvd_prev 8 (by decide) (by decide)
        have hle8 := hle_cur 8 (by decide) (by decide)
        let c8 := ladderCur ones ⟨8, by decide⟩
        let price (x y : Class3) := pairRatesNat kW x y C0 B0 g0 C1 B1 g1
        let r8 := ones ⟨8, by decide⟩
        let p8 := price (ladderCur ones 7) ((r8.D, r8.t, r8.u), r8.A)
        let n := fun i => price narrowInputCap regularCap i + price narrowInputCap narrowInputCap i
        let b := fun i => price c8 smallRegularCap i + price c8 exceptionCap i
        have hraw_eq : ladderRawRate band kW ones C0 B0 g0 C1 B1 g1 ⟨9, hs⟩ =
            sharedRates n b p8 := by
          simp [ladderRawRate, price, c8, r8, p8, n, b]
        have hpair : ∃ G E : Poly4, ¬ (θ ∣ G) ∧ ¬ (θ ∣ E) ∧ HasCap3 regularCap G ∧ HasCap3 exceptionCap E ∧
            ((leClass3 (exactClass3 θ) narrowInputCap ∧ HasCap3 narrowInputCap E ∧ 1 ≤ (exactClass3 θ).1.2.2) ∨ HasCap3 smallRegularCap G) ∧
            ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) θ = 0 →
              MvPolynomial.eval (jetPoint M F γ) G = 0 ∨ MvPolynomial.eval (jetPoint M F γ) E = 0 := by
          by_cases hu0 : (exactClass3 θ).1.2.2 = 0
          · have hd24 : (exactClass3 θ).1.1 ≤ 24 := by
              refine hle8.1.1.trans ?_
              rw [ladderCur_succ ones 7 (by decide), (hones_ok ⟨8, by decide⟩).1]
              exact (min_le_right _ _).trans h8_ok.1
            have ha3650 : (exactClass3 θ).2 ≤ 3650 := by
              refine hle8.2.trans ?_
              rw [ladderCur_succ ones 7 (by decide), (hones_ok ⟨8, by decide⟩).1]
              exact (min_le_right _ _).trans h8_ok.2.2.2.1
            have ht24 := (chamber3_exactClass3 θ).2.trans hd24
            obtain ⟨hcapD2, hndD2, hvanD2⟩ := D2_partner_of_slope_prime M F hθ_irr ht1
              (ht24.trans_lt (by decide)) hu0
            have hunit : HasCap3 exceptionCap (1 : Poly4) := by simpa using hasCap3_C exceptionCap 1
            refine ⟨D2 θ, 1, hndD2, fun h => hθ_irr.not_isUnit (isUnit_of_dvd_one h),
              hasCap3_mono hcapD2 ?_, hunit, Or.inr (hasCap3_mono hcapD2 ?_),
              fun γ hγ hθ => Or.inl (hvanD2 γ hγ hθ)⟩
            all_goals dsimp only [smallRegularCap, regularCap, leClass3, leCap3] <;> omega
          · have hu_pos : 1 ≤ (exactClass3 θ).1.2.2 := by omega
            have hW8_le : ((ones ⟨8, by decide⟩).S * T7000 + M.overhead.toNat * ((ones ⟨8, by decide⟩).D + (ones ⟨8, by decide⟩).w) - 1) / 13 ≤ 3400000 := by
              have hmul : M.overhead.toNat * ((ones ⟨8, by decide⟩).D + (ones ⟨8, by decide⟩).w) ≤
                  hi * ((ones ⟨8, by decide⟩).D + (ones ⟨8, by decide⟩).w) :=
                Nat.mul_le_mul_right _ banks.hhi
              exact (Nat.div_le_div_right (by omega)).trans h8_ok.2.2.2.2
            obtain ⟨G,E,hndG,hndE,hg,he,hc,hv⟩ := anchor25q_partner_of_posE_prime M F hlo hhi
              (banks.P1_ne ⟨8, by decide⟩) (banks.P1_amb ⟨8, by decide⟩)
              h8_ok.1 h8_ok.2.1 h8_ok.2.2.1 h8_ok.2.2.2.1 hW8_le hθ_irr hu_pos ha1 hdvd13
            exact ⟨G,E,hndG,hndE,hg,he,hc.imp (fun h => ⟨h.1,h.2,hu_pos⟩) id,hv⟩
        obtain ⟨G, E, hndG, hndE, hcapG, hcapE, hsplit, hvanGE⟩ := hpair
        let hits (P : Poly4) := (Γ_θ θ).filter fun γ => MvPolynomial.eval (jetPoint M F γ) P = 0
        have hinc : Γ_θ θ ⊆ hits G ∪ hits E := by
          intro γ hγ
          obtain ⟨hclean, hv⟩ := Finset.mem_filter.mp hγ
          rcases hvanGE γ (Finset.mem_sdiff.mp hclean).1 hv with hG | hE
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hγ, hG⟩))
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hγ, hE⟩))
        have hbudget : ∀ (P : Poly4) (x y : Class3), Chamber3 x.1 → Chamber3 y.1 →
            leClass3 (exactClass3 θ) x → ¬ (θ ∣ P) → HasCap3 y P →
            pairGuardsBool kW x y C0 B0 g0 C1 B1 g1 = true →
            ((hits P).card : ℚ) ≤ ∑ i : Fin 4, (price x y i : ℚ) * (coord4 (exactClass3 θ) i : ℚ) := by
          intro P x y hx hy hle hnd hcap hg
          exact cascade_pair_bound M F hlo hhi banks.Dpole banks.hres h22J hk_le
            (chamber3_exactClass3 θ) hx hy hle
            hθ_irr hnd (hasCap3_exactClass3 θ) hcap
            hC0_ch hC1_ch hH0'_ne hH1'_ne hH0'_prim hH1'_prim hH0'_deg hH0'_cap hH1'_deg hH1'_cap hg
            (fun γ hγ => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1).1)
            (fun γ hγ => (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2)
            (fun γ hγ => (Finset.mem_filter.mp hγ).2)
            (fun γ hγ => hclean_H0 γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
            (fun γ hγ => hclean_H1 γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
        have hcard : ((Γ_θ θ).card : ℚ) ≤ ((hits G).card : ℚ) + ((hits E).card : ℚ) := by
          exact_mod_cast (Finset.card_le_card hinc).trans (Finset.card_union_le _ _)
        rw [hraw_eq]
        have hn : Chamber3 narrowInputCap.1 := ⟨by decide, by decide⟩
        rcases hsplit with ⟨hle, he, hpos⟩ | hsmall
        · refine hcard.trans ((add_le_add
            (hbudget G narrowInputCap regularCap hn ⟨by decide, by decide⟩ hle hndG hcapG hg9.1.1)
            (hbudget E narrowInputCap narrowInputCap hn hn hle hndE he hg9.1.2)).trans ?_)
          rw [← Finset.sum_add_distrib]
          have hd : (exactClass3 θ).1.1 ≤ 5 * (exactClass3 θ).1.2.2 := by
            have h : (exactClass3 θ).1.1 ≤ 5 := hle.1.1
            omega
          have ht : (exactClass3 θ).1.2.1 ≤ 2 * (exactClass3 θ).1.2.2 := by
            have h : (exactClass3 θ).1.2.1 ≤ 2 := hle.1.2.1
            omega
          refine le_trans ?_ (sharedRates_tiny n b p8 (coord4 (exactClass3 θ)) hd ht)
          apply Finset.sum_le_sum
          intro i _
          rw [← add_mul, ← Nat.cast_add]
        · refine hcard.trans ((add_le_add
            (hbudget G c8 smallRegularCap (hcur_ch _) ⟨by decide, by decide⟩ hle8 hndG hsmall hg9.2.1)
            (hbudget E c8 exceptionCap (hcur_ch _) ⟨by decide, by decide⟩ hle8 hndE hcapE hg9.2.2)).trans ?_)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← add_mul, ← Nat.cast_add]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (sharedRates_big n b p8 i)) (Nat.cast_nonneg _)
  -- Apply `abel_tail_sum_le` on each coordinate `i : Fin 4`!
  let model_init := M
  let M := ladderPrefixMax band kW ones C0 B0 g0 C1 B1 g1
  have habel_all : ∑ s ∈ Finset.range 10, (if hs : s < 10 then
        ∑ θ ∈ P_stage s, ∑ i : Fin 4, (ladderRawRate band kW ones C0 B0 g0 C1 B1 g1 ⟨s, hs⟩ i : ℚ) * (coord4 (exactClass3 θ) i : ℚ)
      else 0) ≤
      ∑ i : Fin 4, ((((∑ j : Fin 8, M ⟨j.1, by omega⟩ i *
        (billedCoord band ones ⟨j.1, by omega⟩ i - billedCoord band ones ⟨j.1 + 1, by omega⟩ i)) +
        M ⟨8, by decide⟩ i * billedCoord band ones ⟨8, by decide⟩ i : ℕ)) : ℚ) := by
    -- Swap sums over `s` and `i`, merge `s = 0, 1` into `M 0`, then apply `abel_tail_sum_le` on `n = 7`!
    have hper_i : ∀ i : Fin 4,
        (∑ s ∈ Finset.range 10, if hs : s < 10 then
          (ladderRawRate band kW ones C0 B0 g0 C1 B1 g1 ⟨s, hs⟩ i) * (∑ θ ∈ P_stage s, coord4 (exactClass3 θ) i) else 0) ≤
        (∑ j : Fin 8, M ⟨j.1, by omega⟩ i *
          (billedCoord band ones ⟨j.1, by omega⟩ i - billedCoord band ones ⟨j.1 + 1, by omega⟩ i)) +
        M ⟨8, by decide⟩ i * billedCoord band ones ⟨8, by decide⟩ i := fun i => by
      let r9 (k : ℕ) : ℕ := if hk : k < 9 then M ⟨k, hk⟩ i else 0
      let c9 (k : ℕ) : ℕ := if hk : k < 9 then billedCoord band ones ⟨k, hk⟩ i else 0
      have hM_mono : ∀ k ≤ 7, r9 k ≤ r9 (k + 1) := fun k hk => by
        simp only [r9, dite_eq_left (by omega : k < 9), dite_eq_left (by omega : k + 1 < 9), M]
        rw [ladderPrefixMax_succ]
        exact le_max_left _ _
      have hcur_m : ∀ k ≤ 7, c9 (k + 1) ≤ c9 k := fun k hk => by
        simp only [c9, dite_eq_left (by omega : k < 9), dite_eq_left (by omega : k + 1 < 9)]
        exact hbill_mono i k hk
      have htail9 : ∀ k ≤ 8, ∑ j ∈ Finset.Icc k 8, xStage j i ≤ c9 k := fun k hk => by
        simp only [c9, dite_eq_left (by omega : k < 9)]; exact hbill_tail i k hk
      have hab := abel_tail_sum_le 7 r9 (fun k => xStage k i) r9 c9 hM_mono (fun _ _ => le_rfl) hcur_m htail9
      -- Compare LHS (`∑_{s=0..9} raw_s * sum_s`) ≤ `∑_{k=0..8} r9 k * xStage k i`:
      have hlhs_le : (∑ s ∈ Finset.range 10, if hs : s < 10 then
            ladderRawRate band kW ones C0 B0 g0 C1 B1 g1 ⟨s, hs⟩ i * ∑ θ ∈ P_stage s, coord4 (exactClass3 θ) i else 0) ≤
          ∑ k ∈ Finset.range 9, r9 k * xStage k i := by
        have h10 : Finset.range 10 = insert 0 (insert 1 ((Finset.Icc 1 8).image (· + 1))) := by decide
        have h9 : Finset.range 9 = insert 0 (Finset.Icc 1 8) := by decide
        rw [h10, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_image (fun a _ b _ h => by omega), h9, Finset.sum_insert (by decide)]
        simp only [dite_eq_left (by decide : 0 < 10), dite_eq_left (by decide : 1 < 10)]
        have h01 : ladderRawRate band kW ones C0 B0 g0 C1 B1 g1 ⟨0, by decide⟩ i * ∑ θ ∈ P_stage 0, coord4 (exactClass3 θ) i +
            ladderRawRate band kW ones C0 B0 g0 C1 B1 g1 ⟨1, by decide⟩ i * ∑ θ ∈ P_stage 1, coord4 (exactClass3 θ) i ≤
            r9 0 * xStage 0 i := by
          dsimp only [r9, xStage, M]
          rw [dite_eq_left (by decide : 0 < 9), ite_eq_left rfl, ladderPrefixMax_zero, mul_add]
          exact add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _)) (Nat.mul_le_mul_right _ (le_max_right _ _))
        have hrest : ∑ j ∈ Finset.Icc 1 8,
              (if hs : j + 1 < 10 then ladderRawRate band kW ones C0 B0 g0 C1 B1 g1 ⟨j + 1, hs⟩ i * ∑ θ ∈ P_stage (j + 1), coord4 (exactClass3 θ) i else 0) ≤
            ∑ j ∈ Finset.Icc 1 8, r9 j * xStage j i := by
          refine Finset.sum_le_sum fun j hj => ?_
          simp only [Finset.mem_Icc] at hj
          simp only [dite_eq_left (by omega : j + 1 < 10), r9, dite_eq_left (by omega : j < 9), xStage, ite_eq_right (by omega : j ≠ 0)]
          refine Nat.mul_le_mul_right _ ?_
          have hM_ge : ladderRawRate band kW ones C0 B0 g0 C1 B1 g1 ⟨j + 1, by omega⟩ i ≤ M ⟨j, by omega⟩ i := by
            cases j with
            | zero => omega
            | succ j' => dsimp only [M]; rw [ladderPrefixMax_succ]; exact le_max_right _ _
          exact hM_ge
        rw [← add_assoc]
        exact Nat.add_le_add h01 hrest
      have hrhs_eq : (∑ k ∈ Finset.range 8, r9 k * (c9 k - c9 (k + 1))) + r9 8 * c9 8 =
          (∑ j : Fin 8, M ⟨j.1, by omega⟩ i *
            (billedCoord band ones ⟨j.1, by omega⟩ i - billedCoord band ones ⟨j.1 + 1, by omega⟩ i)) +
          M ⟨8, by decide⟩ i * billedCoord band ones ⟨8, by decide⟩ i := by
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [← Fin.sum_univ_eq_sum_range (fun k => r9 k * (c9 k - c9 (k + 1))) 8]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [r9, c9, dite_eq_left (by omega : j.1 < 9), dite_eq_left (by omega : j.1 + 1 < 9)]
        · simp only [r9, c9, dite_eq_left (by decide : 8 < 9)]
      exact hlhs_le.trans (hab.trans_eq hrhs_eq)
    have hswap : (∑ s ∈ Finset.range 10, if hs : s < 10 then
          ∑ θ ∈ P_stage s, ∑ i : Fin 4, (ladderRawRate band kW ones C0 B0 g0 C1 B1 g1 ⟨s, hs⟩ i : ℚ) * (coord4 (exactClass3 θ) i : ℚ) else 0) =
        ∑ i : Fin 4, ((∑ s ∈ Finset.range 10, if hs : s < 10 then
          ladderRawRate band kW ones C0 B0 g0 C1 B1 g1 ⟨s, hs⟩ i * ∑ θ ∈ P_stage s, coord4 (exactClass3 θ) i else 0 : ℕ) : ℚ) := by
      have h1 : ∀ s ∈ Finset.range 10,
          (if hs : s < 10 then ∑ θ ∈ P_stage s, ∑ i : Fin 4, (ladderRawRate band kW ones C0 B0 g0 C1 B1 g1 ⟨s, hs⟩ i : ℚ) * (coord4 (exactClass3 θ) i : ℚ) else 0) =
          ∑ i : Fin 4, (if hs : s < 10 then ((ladderRawRate band kW ones C0 B0 g0 C1 B1 g1 ⟨s, hs⟩ i * ∑ θ ∈ P_stage s, coord4 (exactClass3 θ) i : ℕ) : ℚ) else 0) := fun s hs => by
        have hs10 := Finset.mem_range.mp hs
        simp only [dite_eq_left hs10]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]; push_cast; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      simp only [dite_eq_left (Finset.mem_range.mp hs)]
    rw [hswap]
    exact Finset.sum_le_sum fun i _ => by exact_mod_cast hper_i i
  -- Step 6: Combine all pieces (`Γ_s0 ∪ Γ_s1` + `P_zonly` + `P_statLo` + `P_movVal` + `P_stage 0..9`)!
  have hclean_cov : Γ_clean ⊆ P_zonly.biUnion Γ_θ ∪ P_statLo.biUnion Γ_θ ∪ P_movVal.biUnion Γ_θ ∪
      (Finset.range 10).biUnion (fun s => (P_stage s).biUnion (assigned s)) := fun γ hγ => by
    by_cases hz : MvPolynomial.eval (jetPoint model_init F γ) common = 0
    · dsimp only [common] at hz
      rw [map_prod, Finset.prod_eq_zero_iff] at hz
      obtain ⟨φ,hφ,hzero⟩ := hz
      obtain ⟨hM, hge⟩ := Finset.mem_filter.mp hφ
      have hle : stageOf φ ≤ 9 := (stageOf9_bounds (killedAt φ)).2
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨stageOf φ, Finset.mem_range.mpr (by omega),
        Finset.mem_biUnion.mpr ⟨φ,?_,?_⟩⟩)
      · simp only [P_stage, if_neg (show stageOf φ ≠ 0 by omega)]
        exact Finset.mem_filter.mpr ⟨hM,rfl⟩
      · simp only [assigned, if_neg (show ¬ (1 ≤ stageOf φ ∧ stageOf φ ≤ 2) by omega)]
        exact Finset.mem_filter.mpr ⟨hγ,hzero⟩
    obtain ⟨θ, hθP, hθ0⟩ := hP_cov γ hγ
    have hγθ : γ ∈ Γ_θ θ := Finset.mem_filter.mpr ⟨hγ, hθ0⟩
    by_cases hd0 : (exactClass3 θ).1.1 = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨θ, Finset.mem_filter.mpr ⟨hθP, hd0⟩, hγθ⟩)))
    · by_cases ha0 : (exactClass3 θ).2 = 0
      · by_cases hu0 : (exactClass3 θ).1.2.2 = 0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨θ, Finset.mem_filter.mpr ⟨hθP, by omega, ha0, hu0⟩, hγθ⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, by decide,
            Finset.mem_biUnion.mpr ⟨θ, by simp [P_stage, P_st0, hθP, ha0, show 1 ≤ (exactClass3 θ).1.2.2 by omega], hγθ⟩⟩)
      · by_cases ht0 : (exactClass3 θ).1.2.1 = 0
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨θ, Finset.mem_filter.mpr ⟨hθP, by omega, by omega, ht0⟩, hγθ⟩))
        · have hst_bd : 1 ≤ stageOf θ ∧ stageOf θ ≤ 9 := stageOf9_bounds (killedAt θ)
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨stageOf θ, Finset.mem_range.mpr (by omega),
            Finset.mem_biUnion.mpr ⟨θ, by
              simp only [P_stage, ite_eq_right (by omega : stageOf θ ≠ 0), Finset.mem_filter, P_movHi]
              exact ⟨⟨hθP, by omega, by omega⟩, trivial⟩, by
                dsimp only [assigned]; split
                · exact Finset.mem_filter.mpr ⟨hγθ,hz⟩
                · exact hγθ⟩⟩)
  have hstages_cnt : (((Finset.range 10).biUnion fun s => (P_stage s).biUnion (assigned s)).card : ℚ) ≤
      ∑ i : Fin 4, ((((∑ j : Fin 8, M ⟨j.1, by omega⟩ i *
        (billedCoord band ones ⟨j.1, by omega⟩ i - billedCoord band ones ⟨j.1 + 1, by omega⟩ i)) +
        M ⟨8, by decide⟩ i * billedCoord band ones ⟨8, by decide⟩ i : ℕ)) : ℚ) := by
    have h1 : (((Finset.range 10).biUnion fun s => (P_stage s).biUnion (assigned s)).card : ℚ) ≤
        ∑ s ∈ Finset.range 10, (((P_stage s).biUnion (assigned s)).card : ℚ) := by exact_mod_cast Finset.card_biUnion_le
    refine h1.trans ((Finset.sum_le_sum fun s hs => ?_).trans habel_all)
    have hs10 := Finset.mem_range.mp hs
    simp only [dif_pos hs10]
    have h2 : (((P_stage s).biUnion (assigned s)).card : ℚ) ≤ ∑ θ ∈ P_stage s, ((assigned s θ).card : ℚ) := by
      exact_mod_cast Finset.card_biUnion_le
    exact h2.trans (Finset.sum_le_sum fun θ hθ => hstage_per s hs10 θ hθ)
  have hΓ_split : (Γ.card : ℚ) ≤ ((Γ_s0 ∪ Γ_s1).card : ℚ) + (Γ_clean.card : ℚ) := by
    have hsub : Γ ⊆ (Γ_s0 ∪ Γ_s1) ∪ Γ_clean := fun γ hγ => by
      by_cases h : γ ∈ Γ_s0 ∪ Γ_s1
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hγ, h⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hclean_card : (Γ_clean.card : ℚ) ≤
      ((P_zonly.biUnion Γ_θ).card : ℚ) + ((P_statLo.biUnion Γ_θ).card : ℚ) +
      ((P_movVal.biUnion Γ_θ).card : ℚ) + (((Finset.range 10).biUnion fun s => (P_stage s).biUnion (assigned s)).card : ℚ) := by
    have h1 := (Finset.card_le_card hclean_cov).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (P_zonly.biUnion Γ_θ ∪ P_statLo.biUnion Γ_θ) (P_movVal.biUnion Γ_θ)
    have h3 := Finset.card_union_le (P_zonly.biUnion Γ_θ) (P_statLo.biUnion Γ_θ)
    have hnat : Γ_clean.card ≤ (P_zonly.biUnion Γ_θ).card + (P_statLo.biUnion Γ_θ).card +
        (P_movVal.biUnion Γ_θ).card + ((Finset.range 10).biUnion fun s => (P_stage s).biUnion (assigned s)).card := by omega
    exact_mod_cast hnat
  have hfinalQ : (Γ.card : ℚ) ≤ (bandCharge band kW ones C0 C1 C0_stat C1_stat B0 g0 B1 g1 selfCascade : ℚ) := by
    have hbound_eq : (bandCharge band kW ones C0 C1 C0_stat C1_stat B0 g0 B1 g1 selfCascade : ℚ) =
        (ladderFixedNat kW ones C0_stat C1_stat selfCascade : ℚ) +
        ∑ i : Fin 4, ((((∑ j : Fin 8, M ⟨j.1, by omega⟩ i *
          (billedCoord band ones ⟨j.1, by omega⟩ i - billedCoord band ones ⟨j.1 + 1, by omega⟩ i)) +
          M ⟨8, by decide⟩ i * billedCoord band ones ⟨8, by decide⟩ i : ℕ)) : ℚ) := by
      unfold bandCharge; dsimp only [M]
      rw [Fin.sum_univ_four]; simp only [Nat.cast_add]
    have hfixed_le : ((Γ_s0 ∪ Γ_s1).card : ℚ) + ((P_zonly.biUnion Γ_θ).card : ℚ) +
        ((P_statLo.biUnion Γ_θ).card : ℚ) + ((P_movVal.biUnion Γ_θ).card : ℚ) ≤
        (ladderFixedNat kW ones C0_stat C1_stat selfCascade : ℚ) := by
      unfold ladderFixedNat; dsimp only
      simp only [sq] at hstatLo_cnt hstat_union
      cases hsc : selfCascade <;> simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hstat_union ⊢ <;>
        (simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, p7000] at hstat_union hstatLo_cnt hmovVal_cnt ⊢;
         linarith [hstat_union, hzonly_cnt, hstatLo_cnt, hmovVal_cnt])
    rw [hbound_eq]
    linarith [hΓ_split, hclean_card, hfixed_le, hstages_cnt]
  have hfinal : Γ.card ≤ bandCharge band kW ones C0 C1 C0_stat C1_stat B0 g0 B1 g1 selfCascade :=
    by exact_mod_cast hfinalQ
  exact hfinal.trans (bandMax_le_from_mem
    (fun b => bandCharge b kW ones C0 C1 C0_stat C1_stat B0 g0 B1 g1 selfCascade) hband)

end
end Koala7000.Cascade26A
