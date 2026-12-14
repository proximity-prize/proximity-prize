import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Band2429_ExactRank

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

/-!
# Sound Rectangle & Shifted-Box Convexity Core for Near-Band Root Cuts (`Band78_SuperstrikeCore`)

Provides exact rational constants for `A = 179,613`, `d = 133,582` (`Band.near`) and
machine-checkable soundness theorems for rectangular maximization of
`rank lamNear muNear x y + b1 * min r1Hi (Xq - x) + b2 * min r2Hi (Yq - y)`
over `0 <= x <= Xq - r1Lo`, `0 <= y <= Yq - r2Lo` without requiring `x <= y`,
together with shifted 4-corner convexity over `[a0, b0] x [a2, b2]`.
-/

namespace Koala6978.SuperstrikeCore

open Koala6978.Band2429.ExactRank (rank)

/-! ## Section 1: Exact Near-Band Constants (`A = 179,613`, `d = 133,582`) -/

def P4 : ℤ := 6447602641928192
def P2 : ℤ := 3223801320964096
def Qn : ℤ := 23091406506
def Dn : ℤ := 8267766003
def K0n : ℤ := 1559708

def lamNear : ℚ := (35017719808 : ℚ) / 179613
def muNear : ℚ := (128562 : ℚ) / 46031

theorem lamNear_eq_near : ((262144 : ℚ) / 179613) * (131071 + 2511 : ℕ) = lamNear := by
  unfold lamNear
  norm_num

theorem muNear_eq_near :
    ((262144 - (131071 + 2511) : ℕ) : ℚ) / ((179613 - (131071 + 2511) : ℕ) : ℚ) = muNear := by
  unfold muNear
  norm_num

theorem lamNear_pos : (0 : ℚ) < lamNear := by
  unfold lamNear; norm_num

theorem Dn_pos : (0 : ℤ) < Dn := by decide
theorem P4_pos : (0 : ℤ) < P4 := by decide
theorem P4_eq_two_P2 : P4 = 2 * P2 := by decide

theorem four_lam_eq : 4 * lamNear = (P4 : ℚ) / (Dn : ℚ) := by
  unfold lamNear P4 Dn; norm_num

theorem two_lam_eq : 2 * lamNear = (P2 : ℚ) / (Dn : ℚ) := by
  unfold lamNear P2 Dn; norm_num

theorem mu_eq : muNear = (Qn : ℚ) / (Dn : ℚ) := by
  unfold muNear Qn Dn; norm_num

theorem rank_zero_le_near (x : ℚ) : rank lamNear muNear x 0 ≤ (K0n : ℚ) := by
  unfold rank lamNear muNear K0n
  have hsq : (0 : ℚ) ≤ (x + 1 - 12895228375262890 / 6447602641928192) ^ 2 := sq_nonneg _
  nlinarith

/-! ## Section 2: Integer Ceiling Division and Segment Convexity -/

def ceilDivInt (a b : ℤ) : ℤ := (a + b - 1) / b

theorem le_ceilDivInt_mul {a b : ℤ} (hb : 0 < b) : a ≤ ceilDivInt a b * b := by
  unfold ceilDivInt
  have hdiv := Int.mul_ediv_add_emod (a + b - 1) b
  have hmod : (a + b - 1) % b < b := Int.emod_lt_of_pos (a + b - 1) hb
  nlinarith

theorem div_le_ceilDivInt {a b : ℤ} (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) ≤ (ceilDivInt a b : ℚ) := by
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbQ]
  exact_mod_cast le_ceilDivInt_mul hb

theorem quad_le_seg {f : ℚ → ℚ} {A : ℚ} (hA : 0 ≤ A)
    (hf : ∀ t, f t = A * t ^ 2 + (f 1 - f 0 - A) * t + f 0) {a b t L : ℚ}
    (h1 : a ≤ t) (h2 : t ≤ b) (ha : f a ≤ L) (hb : f b ≤ L) : f t ≤ L := by
  have ea := hf a
  have eb := hf b
  have et := hf t
  generalize f 1 - f 0 - A = B at ea eb et
  generalize f 0 = C at ea eb et
  rw [ea] at ha
  rw [eb] at hb
  rw [et]
  rcases eq_or_lt_of_le (h1.trans h2) with hab | hab
  · have : t = a := le_antisymm (hab ▸ h2) h1
    rw [this]; exact ha
  · have key : (b - a) * (L - (A * t ^ 2 + B * t + C)) =
        (b - t) * (L - (A * a ^ 2 + B * a + C)) +
        (t - a) * (L - (A * b ^ 2 + B * b + C)) +
        A * ((t - a) * (b - t) * (b - a)) := by ring
    have nn : 0 ≤ (b - a) * (L - (A * t ^ 2 + B * t + C)) := by
      rw [key]
      exact add_nonneg
        (add_nonneg (mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 ha))
          (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hb)))
        (mul_nonneg hA (mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))
          (sub_nonneg.2 hab.le)))
    by_contra h
    push Not at h
    have := mul_neg_of_pos_of_neg (sub_pos.2 hab) (sub_neg.2 h)
    linarith

/-! ## Section 3: Exact Concave Quadratic Max over `[xA, xB]` -/

def maxQuadX (y xA xB slopeX constAdd : ℤ) : ℤ :=
  let y2 := y + 2
  let PyQ := P4 * y2 + Qn
  let Cnum := PyQ - slopeX * Dn
  let base := y2 * y2 + 1 + constAdd
  if Cnum ≤ P4 * (xA + 1) then
    ceilDivInt (PyQ * (xA + 1) - P2 * (xA + 1) * (xA + 1)) Dn - slopeX * xA + base
  else if P4 * (xB + 1) ≤ Cnum then
    ceilDivInt (PyQ * (xB + 1) - P2 * (xB + 1) * (xB + 1)) Dn - slopeX * xB + base
  else
    ceilDivInt (Cnum * Cnum) (2 * P4 * Dn) + slopeX + base

private theorem rank_sub_slope_eq (x y slopeX constAdd : ℚ) :
    rank lamNear muNear x y - slopeX * x + constAdd =
      (((P4 : ℚ) * (y + 2) + (Qn : ℚ)) * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2) / (Dn : ℚ) -
        slopeX * x + ((y + 2) ^ 2 + 1 + constAdd) := by
  unfold rank
  rw [four_lam_eq, two_lam_eq, mu_eq]
  have hDn : (Dn : ℚ) ≠ 0 := by exact_mod_cast Dn_pos.ne'
  field_simp [hDn]
  ring

theorem maxQuadX_sound {y xA xB slopeX constAdd : ℤ} {x : ℚ}
    (hlo : (xA : ℚ) ≤ x) (hhi : x ≤ (xB : ℚ)) :
    rank lamNear muNear x (y : ℚ) - (slopeX : ℚ) * x + (constAdd : ℚ) ≤
      (maxQuadX y xA xB slopeX constAdd : ℚ) := by
  rw [rank_sub_slope_eq]
  unfold maxQuadX
  dsimp only
  set y2 : ℤ := y + 2
  set PyQ : ℤ := P4 * y2 + Qn
  set Cnum : ℤ := PyQ - slopeX * Dn
  set base : ℤ := y2 * y2 + 1 + constAdd
  have hDnQ : (0 : ℚ) < (Dn : ℚ) := by exact_mod_cast Dn_pos
  have hP4Q : (0 : ℚ) < (P4 : ℚ) := by exact_mod_cast P4_pos
  have hP42 : (P4 : ℚ) = 2 * (P2 : ℚ) := by exact_mod_cast P4_eq_two_P2
  have hP2Q : (0 : ℚ) < (P2 : ℚ) := by linarith
  have hBaseEq : ((y : ℚ) + 2) ^ 2 + 1 + (constAdd : ℚ) = (base : ℚ) := by
    simp only [base, y2]; push_cast; ring
  have hPyQEq : (P4 : ℚ) * ((y : ℚ) + 2) + (Qn : ℚ) = (PyQ : ℚ) := by
    simp only [PyQ, y2]; push_cast; ring
  have hCnumEq : (Cnum : ℚ) = (PyQ : ℚ) - (slopeX : ℚ) * (Dn : ℚ) := by
    simp only [Cnum]; push_cast; ring
  rw [hBaseEq, hPyQEq]
  have hRew : ∀ t : ℚ,
      ((PyQ : ℚ) * (t + 1) - (P2 : ℚ) * (t + 1) ^ 2) / (Dn : ℚ) - (slopeX : ℚ) * t =
      ((Cnum : ℚ) * (t + 1) - (P2 : ℚ) * (t + 1) ^ 2) / (Dn : ℚ) + (slopeX : ℚ) := by
    intro t
    rw [hCnumEq]
    field_simp [hDnQ.ne']
    ring
  split_ifs with h1 h2
  · have h1Q : (Cnum : ℚ) ≤ (P4 : ℚ) * ((xA : ℚ) + 1) := by exact_mod_cast h1
    have hstep : ((Cnum : ℚ) * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2) ≤
        ((Cnum : ℚ) * ((xA : ℚ) + 1) - (P2 : ℚ) * ((xA : ℚ) + 1) ^ 2) := by
      have hfac : ((Cnum : ℚ) * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2) -
          ((Cnum : ℚ) * ((xA : ℚ) + 1) - (P2 : ℚ) * ((xA : ℚ) + 1) ^ 2) =
          (x - (xA : ℚ)) * ((Cnum : ℚ) - (P2 : ℚ) * (x + (xA : ℚ) + 2)) := by ring
      have h1' : (Cnum : ℚ) ≤ (P2 : ℚ) * (x + (xA : ℚ) + 2) := by
        have hm := mul_le_mul_of_nonneg_left (show 2 * ((xA : ℚ) + 1) ≤ x + (xA : ℚ) + 2 by linarith) hP2Q.le
        rw [hP42] at h1Q
        linarith
      have hnonpos : (x - (xA : ℚ)) * ((Cnum : ℚ) - (P2 : ℚ) * (x + (xA : ℚ) + 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) (sub_nonpos.mpr h1')
      linarith
    have hdiv : ((PyQ : ℚ) * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2) / (Dn : ℚ) - (slopeX : ℚ) * x ≤
        ((PyQ : ℚ) * ((xA : ℚ) + 1) - (P2 : ℚ) * ((xA : ℚ) + 1) ^ 2) / (Dn : ℚ) -
          (slopeX : ℚ) * (xA : ℚ) := by
      rw [hRew x, hRew (xA : ℚ)]
      linarith [div_le_div_of_nonneg_right hstep hDnQ.le]
    have hceil := div_le_ceilDivInt (a := PyQ * (xA + 1) - P2 * (xA + 1) * (xA + 1)) Dn_pos
    have hnum : ((PyQ * (xA + 1) - P2 * (xA + 1) * (xA + 1) : ℤ) : ℚ) =
        (PyQ : ℚ) * ((xA : ℚ) + 1) - (P2 : ℚ) * ((xA : ℚ) + 1) ^ 2 := by push_cast; ring
    rw [hnum] at hceil
    push_cast
    linarith
  · have h2Q : (P4 : ℚ) * ((xB : ℚ) + 1) ≤ (Cnum : ℚ) := by exact_mod_cast h2
    have hstep : ((Cnum : ℚ) * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2) ≤
        ((Cnum : ℚ) * ((xB : ℚ) + 1) - (P2 : ℚ) * ((xB : ℚ) + 1) ^ 2) := by
      have hfac : ((Cnum : ℚ) * ((xB : ℚ) + 1) - (P2 : ℚ) * ((xB : ℚ) + 1) ^ 2) -
          ((Cnum : ℚ) * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2) =
          ((xB : ℚ) - x) * ((Cnum : ℚ) - (P2 : ℚ) * ((xB : ℚ) + x + 2)) := by ring
      have h2' : (P2 : ℚ) * ((xB : ℚ) + x + 2) ≤ (Cnum : ℚ) := by
        have hm := mul_le_mul_of_nonneg_left (show (xB : ℚ) + x + 2 ≤ 2 * ((xB : ℚ) + 1) by linarith) hP2Q.le
        rw [hP42] at h2Q
        linarith
      have hnonneg : 0 ≤ ((xB : ℚ) - x) * ((Cnum : ℚ) - (P2 : ℚ) * ((xB : ℚ) + x + 2)) :=
        mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr h2')
      linarith
    have hdiv : ((PyQ : ℚ) * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2) / (Dn : ℚ) - (slopeX : ℚ) * x ≤
        ((PyQ : ℚ) * ((xB : ℚ) + 1) - (P2 : ℚ) * ((xB : ℚ) + 1) ^ 2) / (Dn : ℚ) -
          (slopeX : ℚ) * (xB : ℚ) := by
      rw [hRew x, hRew (xB : ℚ)]
      linarith [div_le_div_of_nonneg_right hstep hDnQ.le]
    have hceil := div_le_ceilDivInt (a := PyQ * (xB + 1) - P2 * (xB + 1) * (xB + 1)) Dn_pos
    have hnum : ((PyQ * (xB + 1) - P2 * (xB + 1) * (xB + 1) : ℤ) : ℚ) =
        (PyQ : ℚ) * ((xB : ℚ) + 1) - (P2 : ℚ) * ((xB : ℚ) + 1) ^ 2 := by push_cast; ring
    rw [hnum] at hceil
    push_cast
    linarith
  · rw [hRew x]
    have hpeak : ((Cnum : ℚ) * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2) / (Dn : ℚ) ≤
        ((Cnum : ℚ) * (Cnum : ℚ)) / (2 * (P4 : ℚ) * (Dn : ℚ)) := by
      have hden : (0 : ℚ) < 2 * (P4 : ℚ) * (Dn : ℚ) := by positivity
      rw [div_le_div_iff₀ hDnQ hden]
      have hsq : (0 : ℚ) ≤ ((P4 : ℚ) * (x + 1) - (Cnum : ℚ)) ^ 2 := sq_nonneg _
      have hkey : 2 * (P4 : ℚ) * ((Cnum : ℚ) * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2) =
          (Cnum : ℚ) * (Cnum : ℚ) - ((P4 : ℚ) * (x + 1) - (Cnum : ℚ)) ^ 2 := by
        rw [hP42]; ring
      nlinarith [mul_le_mul_of_nonneg_right (show 2 * (P4 : ℚ) * ((Cnum : ℚ) * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2) ≤ (Cnum : ℚ) * (Cnum : ℚ) by linarith) hDnQ.le]
    have hpos2 : (0 : ℤ) < 2 * P4 * Dn := by decide
    have hceil := div_le_ceilDivInt (a := Cnum * Cnum) hpos2
    push_cast at hceil ⊢
    linarith

/-! ## Section 4: Full Rectangle Bound (`maxRankRect`, NO `x <= y` Required!) -/

def evalAtY (b1 Xq r1Lo r1Hi y payY : ℤ) : ℤ :=
  let x2Lo := max 0 (Xq - r1Hi)
  let x2Hi := Xq - r1Lo
  let v2 := maxQuadX y x2Lo x2Hi b1 (b1 * Xq + payY)
  if Xq > r1Hi then
    max v2 (maxQuadX y 0 (Xq - r1Hi) 0 (b1 * r1Hi + payY))
  else
    v2

theorem evalAtY_sound {b1 Xq r1Lo r1Hi y payY : ℤ} {x : ℚ}
    (_hb1 : 0 ≤ b1) (_hr1 : r1Lo ≤ r1Hi) (hx0 : 0 ≤ x) (hxHi : x ≤ (Xq - r1Lo : ℤ)) :
    rank lamNear muNear x (y : ℚ) + (b1 : ℚ) * min (r1Hi : ℚ) ((Xq : ℚ) - x) + (payY : ℚ) ≤
      (evalAtY b1 Xq r1Lo r1Hi y payY : ℚ) := by
  unfold evalAtY
  dsimp only
  by_cases hsplit : (Xq : ℚ) - (r1Hi : ℚ) ≤ x
  · have hmin : min (r1Hi : ℚ) ((Xq : ℚ) - x) = (Xq : ℚ) - x := min_eq_right (by linarith)
    rw [hmin]
    have hlo : ((max 0 (Xq - r1Hi) : ℤ) : ℚ) ≤ x := by
      push_cast
      exact max_le hx0 hsplit
    have hv2 := maxQuadX_sound (y := y) (xA := max 0 (Xq - r1Hi)) (xB := Xq - r1Lo)
      (slopeX := b1) (constAdd := b1 * Xq + payY) hlo hxHi
    have hrew : rank lamNear muNear x (y : ℚ) + (b1 : ℚ) * ((Xq : ℚ) - x) + (payY : ℚ) =
        rank lamNear muNear x (y : ℚ) - (b1 : ℚ) * x + ((b1 * Xq + payY : ℤ) : ℚ) := by
      push_cast; ring
    rw [hrew]
    split_ifs
    · exact hv2.trans (by exact_mod_cast le_max_left _ _)
    · exact hv2
  · push Not at hsplit
    have hgt : Xq > r1Hi := by
      have : (0 : ℚ) < (Xq : ℚ) - (r1Hi : ℚ) := by linarith
      have : (r1Hi : ℚ) < (Xq : ℚ) := by linarith
      exact_mod_cast this
    rw [ite_eq_left hgt]
    have hmin : min (r1Hi : ℚ) ((Xq : ℚ) - x) = (r1Hi : ℚ) := min_eq_left (by linarith)
    rw [hmin]
    have hv1 := maxQuadX_sound (y := y) (xA := 0) (xB := Xq - r1Hi)
      (slopeX := 0) (constAdd := b1 * r1Hi + payY) (by exact_mod_cast hx0) (by push_cast; linarith)
    have hrew : rank lamNear muNear x (y : ℚ) + (b1 : ℚ) * (r1Hi : ℚ) + (payY : ℚ) =
        rank lamNear muNear x (y : ℚ) - ((0 : ℤ) : ℚ) * x + ((b1 * r1Hi + payY : ℤ) : ℚ) := by
      push_cast; ring
    rw [hrew]
    exact hv1.trans (by exact_mod_cast le_max_right _ _)

def maxRankRect (b1 b2 Xq Yq r1Lo r1Hi r2Lo r2Hi : ℤ) : ℤ :=
  let vHigh := evalAtY b1 Xq r1Lo r1Hi (Yq - r2Lo) (b2 * r2Lo)
  let vLow :=
    if Yq ≤ r2Hi then
      K0n + b1 * min r1Hi Xq + b2 * Yq
    else
      evalAtY b1 Xq r1Lo r1Hi (Yq - r2Hi) (b2 * r2Hi)
  max vHigh vLow

theorem rank_mono_y {x y1 y2 : ℚ} (hx : 0 ≤ x) (hy1 : 0 ≤ y1) (h12 : y1 ≤ y2) :
    rank lamNear muNear x y1 ≤ rank lamNear muNear x y2 := by
  unfold rank
  have hlam : (0 : ℚ) < lamNear := lamNear_pos
  have h1 : 0 ≤ 4 * lamNear * (x + 1) * (y2 - y1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlam.le) (by linarith)) (sub_nonneg.mpr h12)
  have h2 : 0 ≤ (y2 - y1) * (y2 + y1 + 4) :=
    mul_nonneg (sub_nonneg.mpr h12) (by linarith)
  nlinarith

theorem maxRankRect_sound {b1 b2 Xq Yq r1Lo r1Hi r2Lo r2Hi : ℤ} {x y : ℚ}
    (hb1 : 0 ≤ b1) (_hb2 : 0 ≤ b2)
    (hr1 : r1Lo ≤ r1Hi) (_hr2 : r2Lo ≤ r2Hi)
    (hx0 : 0 ≤ x) (hxHi : x ≤ (Xq - r1Lo : ℤ))
    (hy0 : 0 ≤ y) (hyHi : y ≤ (Yq - r2Lo : ℤ)) :
    rank lamNear muNear x y + (b1 : ℚ) * min (r1Hi : ℚ) ((Xq : ℚ) - x) +
        (b2 : ℚ) * min (r2Hi : ℚ) ((Yq : ℚ) - y) ≤
      (maxRankRect b1 b2 Xq Yq r1Lo r1Hi r2Lo r2Hi : ℚ) := by
  unfold maxRankRect
  dsimp only
  have hHigh : rank lamNear muNear x ((Yq - r2Lo : ℤ) : ℚ) +
      (b1 : ℚ) * min (r1Hi : ℚ) ((Xq : ℚ) - x) + (b2 : ℚ) * (r2Lo : ℚ) ≤
      (evalAtY b1 Xq r1Lo r1Hi (Yq - r2Lo) (b2 * r2Lo) : ℚ) := by
    simpa [Int.cast_mul] using evalAtY_sound hb1 hr1 hx0 hxHi (y := Yq - r2Lo) (payY := b2 * r2Lo)
  by_cases hYle : Yq ≤ r2Hi
  · rw [ite_eq_left hYle]
    have hminY : min (r2Hi : ℚ) ((Yq : ℚ) - y) = (Yq : ℚ) - y := by
      apply min_eq_right
      have : (Yq : ℚ) ≤ (r2Hi : ℚ) := by exact_mod_cast hYle
      linarith
    rw [hminY]
    have hLow : rank lamNear muNear x 0 + (b1 : ℚ) * min (r1Hi : ℚ) ((Xq : ℚ) - x) +
        (b2 : ℚ) * (Yq : ℚ) ≤ ((K0n + b1 * min r1Hi Xq + b2 * Yq : ℤ) : ℚ) := by
      have hk := rank_zero_le_near x
      have hminx : min (r1Hi : ℚ) ((Xq : ℚ) - x) ≤ ((min r1Hi Xq : ℤ) : ℚ) := by
        push_cast
        exact min_le_min le_rfl (by linarith)
      have hmul : (b1 : ℚ) * min (r1Hi : ℚ) ((Xq : ℚ) - x) ≤ (b1 : ℚ) * ((min r1Hi Xq : ℤ) : ℚ) :=
        mul_le_mul_of_nonneg_left hminx (by exact_mod_cast hb1)
      push_cast at hmul ⊢
      linarith
    exact quad_le_seg
      (f := fun t => rank lamNear muNear x t + (b1 : ℚ) * min (r1Hi : ℚ) ((Xq : ℚ) - x) +
        (b2 : ℚ) * ((Yq : ℚ) - t))
      (A := 1) zero_le_one (by intro t; unfold rank; ring)
      hy0 hyHi
      (by
        have : (Yq : ℚ) - 0 = (Yq : ℚ) := sub_zero _
        rw [this]
        exact hLow.trans (by exact_mod_cast le_max_right _ _))
      (by
        have : (Yq : ℚ) - ((Yq - r2Lo : ℤ) : ℚ) = (r2Lo : ℚ) := by push_cast; ring
        rw [this]
        exact hHigh.trans (by exact_mod_cast le_max_left _ _))
  · rw [ite_eq_right hYle]
    have hYgt : r2Hi < Yq := lt_of_not_ge hYle
    have hLowAt : rank lamNear muNear x ((Yq - r2Hi : ℤ) : ℚ) +
        (b1 : ℚ) * min (r1Hi : ℚ) ((Xq : ℚ) - x) + (b2 : ℚ) * (r2Hi : ℚ) ≤
        (evalAtY b1 Xq r1Lo r1Hi (Yq - r2Hi) (b2 * r2Hi) : ℚ) := by
      simpa [Int.cast_mul] using evalAtY_sound hb1 hr1 hx0 hxHi (y := Yq - r2Hi) (payY := b2 * r2Hi)
    by_cases hyMid : ((Yq - r2Hi : ℤ) : ℚ) ≤ y
    · have hminY : min (r2Hi : ℚ) ((Yq : ℚ) - y) = (Yq : ℚ) - y := by
        apply min_eq_right
        push_cast at hyMid
        linarith
      rw [hminY]
      exact quad_le_seg
        (f := fun t => rank lamNear muNear x t + (b1 : ℚ) * min (r1Hi : ℚ) ((Xq : ℚ) - x) +
          (b2 : ℚ) * ((Yq : ℚ) - t))
        (A := 1) zero_le_one (by intro t; unfold rank; ring)
        hyMid hyHi
        (by
          have : (Yq : ℚ) - ((Yq - r2Hi : ℤ) : ℚ) = (r2Hi : ℚ) := by push_cast; ring
          rw [this]
          exact hLowAt.trans (by exact_mod_cast le_max_right _ _))
        (by
          have : (Yq : ℚ) - ((Yq - r2Lo : ℤ) : ℚ) = (r2Lo : ℚ) := by push_cast; ring
          rw [this]
          exact hHigh.trans (by exact_mod_cast le_max_left _ _))
    · push Not at hyMid
      have hminY : min (r2Hi : ℚ) ((Yq : ℚ) - y) = (r2Hi : ℚ) := by
        apply min_eq_left
        push_cast at hyMid
        linarith
      rw [hminY]
      have hmono := rank_mono_y hx0 hy0 hyMid.le
      exact (by linarith : _ ≤ rank lamNear muNear x ((Yq - r2Hi : ℤ) : ℚ) +
        (b1 : ℚ) * min (r1Hi : ℚ) ((Xq : ℚ) - x) + (b2 : ℚ) * (r2Hi : ℚ)).trans
        (hLowAt.trans (by exact_mod_cast le_max_right _ _))

end Koala6978.SuperstrikeCore
