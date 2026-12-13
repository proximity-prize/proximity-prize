import Mathlib.Tactic
import ProximityPrize.SubmissionLower.Band78_SuperstrikeCore

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

/-!
# Sound Convex-Tail and Shifted 4-Corner Rectangle Grid Core (`Band78_SuperstrikeRect`)

Proves:
1. `exactMaxExcess_sound`: exact integer upper bound for `rank lamNear muNear x y - c1 * x - c2 * y`
   over the triangle `0 <= x <= Xb`, `x <= y <= Yb`.
2. `rectCellAtN_sound`: 4-corner convexity over `[a0, b0] x [a2, b2]` for
   `rank lamNear muNear x y + b1 * min r1Hi (Xq - x) + b2 * min r2Hi (Yq - y) + base(e0, n, e2)`
   using `Band78_SuperstrikeCore.maxRankRect_sound` and `quad_le_seg`.
3. `rectGrid_sound`: full integer sweep over `[a0, b0] x [a1, b1] x [a2, b2]`.
-/

namespace Koala6978.SuperstrikeRect

open Koala6978.Band2429.ExactRank (rank)
open Koala6978.SuperstrikeCore
  (P4 P2 Qn Dn K0n lamNear muNear lamNear_pos Dn_pos P4_pos P4_eq_two_P2
   four_lam_eq two_lam_eq mu_eq rank_zero_le_near ceilDivInt div_le_ceilDivInt
   quad_le_seg maxQuadX maxQuadX_sound evalAtY evalAtY_sound maxRankRect maxRankRect_sound rank_mono_y)

/-! ## Section 1: Exact Convex-Tail Excess Bound -/

def exactMaxExcess (Xb Yb c1 c2 : ℤ) : ℤ :=
  let xm := min Xb Yb
  let v00 := ceilDivInt (2 * P4 - P2 + Qn) Dn + 5
  let vmm := ceilDivInt ((P4 * (xm + 2) + Qn) * (xm + 1) - P2 * (xm + 1) * (xm + 1)) Dn +
    (xm + 2) * (xm + 2) + 1 - (c1 + c2) * xm
  let vTop := maxQuadX Yb 0 xm c1 (-(c2 * Yb))
  max (max v00 vmm) vTop

private theorem rank_eq_div (x y : ℚ) :
    rank lamNear muNear x y =
      (((P4 : ℚ) * (y + 2) + (Qn : ℚ)) * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2) / (Dn : ℚ) +
        ((y + 2) ^ 2 + 1) := by
  unfold rank
  rw [four_lam_eq, two_lam_eq, mu_eq]
  have hDn : (Dn : ℚ) ≠ 0 := by exact_mod_cast Dn_pos.ne'
  field_simp [hDn]
  ring

theorem exactMaxExcess_sound {Xb Yb c1 c2 : ℤ} {x y : ℚ}
    (hx0 : 0 ≤ x) (hxX : x ≤ (Xb : ℚ)) (hxy : x ≤ y) (hyY : y ≤ (Yb : ℚ)) :
    rank lamNear muNear x y - (c1 : ℚ) * x - (c2 : ℚ) * y ≤ (exactMaxExcess Xb Yb c1 c2 : ℚ) := by
  unfold exactMaxExcess
  dsimp only
  set xm : ℤ := min Xb Yb
  set v00 : ℤ := ceilDivInt (2 * P4 - P2 + Qn) Dn + 5
  set vmm : ℤ := ceilDivInt ((P4 * (xm + 2) + Qn) * (xm + 1) - P2 * (xm + 1) * (xm + 1)) Dn +
    (xm + 2) * (xm + 2) + 1 - (c1 + c2) * xm
  set vTop : ℤ := maxQuadX Yb 0 xm c1 (-(c2 * Yb))
  have hxm : x ≤ (xm : ℚ) := by
    have : x ≤ (Yb : ℚ) := hxy.trans hyY
    simp only [xm, Int.cast_min]
    exact le_min hxX this
  have hTop : rank lamNear muNear x (Yb : ℚ) - (c1 : ℚ) * x - (c2 : ℚ) * (Yb : ℚ) ≤ (vTop : ℚ) := by
    have hq := maxQuadX_sound (y := Yb) (xA := 0) (xB := xm) (slopeX := c1) (constAdd := -(c2 * Yb))
      (by exact_mod_cast hx0) hxm
    have hrew : rank lamNear muNear x (Yb : ℚ) - (c1 : ℚ) * x - (c2 : ℚ) * (Yb : ℚ) =
        rank lamNear muNear x (Yb : ℚ) - (c1 : ℚ) * x + ((-(c2 * Yb) : ℤ) : ℚ) := by
      push_cast; ring
    rw [hrew]
    exact hq
  have h00 : rank lamNear muNear 0 0 - (c1 : ℚ) * 0 - (c2 : ℚ) * 0 ≤ (v00 : ℚ) := by
    rw [rank_eq_div]
    have hceil := div_le_ceilDivInt (a := 2 * P4 - P2 + Qn) Dn_pos
    have hnum : ((2 * P4 - P2 + Qn : ℤ) : ℚ) =
        ((P4 : ℚ) * (0 + 2) + (Qn : ℚ)) * (0 + 1) - (P2 : ℚ) * (0 + 1) ^ 2 := by
      push_cast; ring
    rw [hnum] at hceil
    simp only [v00]; push_cast
    linarith
  have hmm : rank lamNear muNear (xm : ℚ) (xm : ℚ) - (c1 : ℚ) * (xm : ℚ) - (c2 : ℚ) * (xm : ℚ) ≤ (vmm : ℚ) := by
    rw [rank_eq_div]
    have hceil := div_le_ceilDivInt
      (a := (P4 * (xm + 2) + Qn) * (xm + 1) - P2 * (xm + 1) * (xm + 1)) Dn_pos
    have hnum : (((P4 * (xm + 2) + Qn) * (xm + 1) - P2 * (xm + 1) * (xm + 1) : ℤ) : ℚ) =
        ((P4 : ℚ) * ((xm : ℚ) + 2) + (Qn : ℚ)) * ((xm : ℚ) + 1) - (P2 : ℚ) * ((xm : ℚ) + 1) ^ 2 := by
      push_cast; ring
    rw [hnum] at hceil
    simp only [vmm]; push_cast
    linarith
  have hdiag : rank lamNear muNear x x - (c1 : ℚ) * x - (c2 : ℚ) * x ≤ ((max (max v00 vmm) vTop : ℤ) : ℚ) := by
    have hA : (0 : ℚ) ≤ 2 * lamNear + 1 := by linarith [lamNear_pos]
    exact quad_le_seg
      (f := fun t => rank lamNear muNear t t - (c1 : ℚ) * t - (c2 : ℚ) * t)
      (A := 2 * lamNear + 1) hA (by intro t; unfold rank; ring)
      hx0 hxm
      (h00.trans (by exact_mod_cast (le_max_left v00 vmm).trans (le_max_left _ vTop)))
      (hmm.trans (by exact_mod_cast (le_max_right v00 vmm).trans (le_max_left _ vTop)))
  exact quad_le_seg
    (f := fun t => rank lamNear muNear x t - (c1 : ℚ) * x - (c2 : ℚ) * t)
    (A := 1) zero_le_one (by intro t; unfold rank; ring)
    hxy hyY
    hdiag
    (hTop.trans (by exact_mod_cast le_max_right (max v00 vmm) vTop))

/-! ## Section 2: Shifted 4-Corner Rectangle Grid Soundness -/

structure RectGD where
  gU : ℤ
  gJ : ℤ
  gB : ℤ
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  b0 : ℤ
  b1 : ℤ
  b2 : ℤ
  b3 : ℤ
  r1Lo : ℤ
  r1Hi : ℤ
  r2Lo : ℤ
  r2Hi : ℤ
  L : ℤ

def XqI (g : RectGD) (n e2 : ℤ) : ℤ := g.gU * (g.c1 - n) + g.gJ * (g.c2 - e2)
def YqI (g : RectGD) (e0 e2 : ℤ) : ℤ := g.gU * (g.c0 - e0) + g.gB * (g.c2 - e2)

def baseI (g : RectGD) (s0 k0 s2 k2 l1 e0 n e2 : ℤ) : ℤ :=
  g.b0 * (g.gJ * (g.c0 - e0) + (g.gB - g.gJ) * (g.c1 - n)) +
  g.b3 * (g.gU * (g.c2 - e2)) +
  s0 * e0 + k0 + s2 * e2 + k2 + l1

def XqQ (g : RectGD) (n e2 : ℚ) : ℚ := (g.gU : ℚ) * ((g.c1 : ℚ) - n) + (g.gJ : ℚ) * ((g.c2 : ℚ) - e2)
def YqQ (g : RectGD) (e0 e2 : ℚ) : ℚ := (g.gU : ℚ) * ((g.c0 : ℚ) - e0) + (g.gB : ℚ) * ((g.c2 : ℚ) - e2)

def baseQ (g : RectGD) (s0 k0 s2 k2 l1 e0 n e2 : ℚ) : ℚ :=
  (g.b0 : ℚ) * ((g.gJ : ℚ) * ((g.c0 : ℚ) - e0) + ((g.gB : ℚ) - (g.gJ : ℚ)) * ((g.c1 : ℚ) - n)) +
  (g.b3 : ℚ) * ((g.gU : ℚ) * ((g.c2 : ℚ) - e2)) +
  s0 * e0 + k0 + s2 * e2 + k2 + l1

def objQ (g : RectGD) (s0 k0 s2 k2 l1 e0 n e2 x y : ℚ) : ℚ :=
  rank lamNear muNear x y +
  (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n e2 - x) +
  (g.b2 : ℚ) * min (g.r2Hi : ℚ) (YqQ g e0 e2 - y) +
  baseQ g s0 k0 s2 k2 l1 e0 n e2

structure RectGood (g : RectGD) : Prop where
  gU : 0 ≤ g.gU
  gJ : 0 < g.gJ
  gJB : g.gJ ≤ g.gB
  b1 : 0 ≤ g.b1
  b2 : 0 ≤ g.b2
  r1 : g.r1Lo ≤ g.r1Hi
  r2 : g.r2Lo ≤ g.r2Hi

def rectCornerOK (g : RectGD) (s0 k0 s2 k2 l1 e0 n e2 : ℤ) : Bool :=
  let Xq := XqI g n e2
  let Yq := YqI g e0 e2
  decide (Xq < g.r1Lo) || decide (Yq < g.r2Lo) ||
    decide (maxRankRect g.b1 g.b2 Xq Yq g.r1Lo g.r1Hi g.r2Lo g.r2Hi +
      baseI g s0 k0 s2 k2 l1 e0 n e2 ≤ g.L)

private theorem XqQ_int (g : RectGD) (n e2 : ℤ) : XqQ g (n : ℚ) (e2 : ℚ) = (XqI g n e2 : ℚ) := by
  simp only [XqQ, XqI]; push_cast; ring

private theorem YqQ_int (g : RectGD) (e0 e2 : ℤ) : YqQ g (e0 : ℚ) (e2 : ℚ) = (YqI g e0 e2 : ℚ) := by
  simp only [YqQ, YqI]; push_cast; ring

private theorem baseQ_int (g : RectGD) (s0 k0 s2 k2 l1 e0 n e2 : ℤ) :
    baseQ g s0 k0 s2 k2 l1 e0 n e2 = (baseI g s0 k0 s2 k2 l1 e0 n e2 : ℚ) := by
  simp only [baseQ, baseI]; push_cast; ring

theorem rectCorner_sound {g : RectGD} (hg : RectGood g) {s0 k0 s2 k2 l1 e0 n e2 : ℤ}
    (hc : rectCornerOK g s0 k0 s2 k2 l1 e0 n e2 = true)
    {x y : ℚ} (hx0 : 0 ≤ x) (hxHi : x ≤ (XqI g n e2 - g.r1Lo : ℤ))
    (hy0 : 0 ≤ y) (hyHi : y ≤ (YqI g e0 e2 - g.r2Lo : ℤ)) :
    objQ g s0 k0 s2 k2 l1 e0 n e2 x y ≤ (g.L : ℚ) := by
  unfold rectCornerOK at hc
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  have hXr : g.r1Lo ≤ XqI g n e2 := by
    have : (0 : ℚ) ≤ (XqI g n e2 - g.r1Lo : ℤ) := hx0.trans hxHi
    have : (0 : ℤ) ≤ XqI g n e2 - g.r1Lo := by exact_mod_cast this
    omega
  have hYr : g.r2Lo ≤ YqI g e0 e2 := by
    have : (0 : ℚ) ≤ (YqI g e0 e2 - g.r2Lo : ℤ) := hy0.trans hyHi
    have : (0 : ℤ) ≤ YqI g e0 e2 - g.r2Lo := by exact_mod_cast this
    omega
  rcases hc with (hbadX | hbadY) | hle
  · omega
  · omega
  · unfold objQ
    rw [XqQ_int, YqQ_int, baseQ_int]
    have hm := maxRankRect_sound hg.b1 hg.b2 hg.r1 hg.r2 hx0 hxHi hy0 hyHi
    have hleQ : (maxRankRect g.b1 g.b2 (XqI g n e2) (YqI g e0 e2) g.r1Lo g.r1Hi g.r2Lo g.r2Hi : ℚ) +
        (baseI g s0 k0 s2 k2 l1 e0 n e2 : ℚ) ≤ (g.L : ℚ) := by exact_mod_cast hle
    linarith

private theorem corner_evalAtY_le {g : RectGD} (hg : RectGood g) {s0 k0 s2 k2 l1 e0 n e2 s : ℤ}
    (hc : rectCornerOK g s0 k0 s2 k2 l1 e0 n e2 = true)
    (_hXr : g.r1Lo ≤ XqI g n e2) (hYr : g.r2Lo ≤ YqI g e0 e2)
    (hs : s = g.r2Lo ∨ (s = g.r2Hi ∧ g.r2Hi ≤ YqI g e0 e2))
    {x : ℚ} (hx0 : 0 ≤ x) (hxHi : x ≤ XqQ g n e2 - (g.r1Lo : ℚ)) :
    rank lamNear muNear x (YqQ g e0 e2 - (s : ℚ)) +
      (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n e2 - x) + (g.b2 : ℚ) * (s : ℚ) +
      baseQ g s0 k0 s2 k2 l1 e0 n e2 ≤ (g.L : ℚ) := by
  have hxHi' : x ≤ (XqI g n e2 - g.r1Lo : ℤ) := by
    rw [XqQ_int] at hxHi; push_cast; exact hxHi
  have hy0 : (0 : ℚ) ≤ YqQ g e0 e2 - (s : ℚ) := by
    rw [YqQ_int]
    rcases hs with rfl | ⟨rfl, hle⟩
    · have : (g.r2Lo : ℚ) ≤ (YqI g e0 e2 : ℚ) := by exact_mod_cast hYr
      linarith
    · have : (g.r2Hi : ℚ) ≤ (YqI g e0 e2 : ℚ) := by exact_mod_cast hle
      linarith
  have hyHi : YqQ g e0 e2 - (s : ℚ) ≤ (YqI g e0 e2 - g.r2Lo : ℤ) := by
    rw [YqQ_int]; push_cast
    rcases hs with rfl | ⟨rfl, _⟩
    · linarith
    · have : (g.r2Lo : ℚ) ≤ (g.r2Hi : ℚ) := by exact_mod_cast hg.r2
      linarith
  have hmin : min (g.r2Hi : ℚ) (YqQ g e0 e2 - (YqQ g e0 e2 - (s : ℚ))) = (s : ℚ) := by
    have hsub : YqQ g e0 e2 - (YqQ g e0 e2 - (s : ℚ)) = (s : ℚ) := by ring
    rw [hsub]
    rcases hs with rfl | ⟨rfl, _⟩
    · exact min_eq_right (by exact_mod_cast hg.r2)
    · exact min_self _
  have hobj := rectCorner_sound hg hc hx0 hxHi' hy0 hyHi
  unfold objQ at hobj
  rw [hmin] at hobj
  exact hobj

/-- Shifted edge convexity in `e2` on `[a2, b2]` with fixed `e0`, `n`, and `y = Yq(e0, t2) - s`. -/
private theorem shifted_edge_le {g : RectGD} (hg : RectGood g) {s0 k0 s2 k2 l1 e0 n s a2 b2 : ℚ}
    (hr1Lo_b2 : (g.r1Lo : ℚ) ≤ XqQ g n b2)
    (hnsX : XqQ g n a2 ≤ (g.r1Hi : ℚ) ∨ (g.r1Hi : ℚ) ≤ XqQ g n b2)
    (ha : ∀ x, 0 ≤ x → x ≤ XqQ g n a2 - (g.r1Lo : ℚ) →
      rank lamNear muNear x (YqQ g e0 a2 - s) +
        (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n a2 - x) + (g.b2 : ℚ) * s +
        baseQ g s0 k0 s2 k2 l1 e0 n a2 ≤ (g.L : ℚ))
    (hb : ∀ x, 0 ≤ x → x ≤ XqQ g n b2 - (g.r1Lo : ℚ) →
      rank lamNear muNear x (YqQ g e0 b2 - s) +
        (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n b2 - x) + (g.b2 : ℚ) * s +
        baseQ g s0 k0 s2 k2 l1 e0 n b2 ≤ (g.L : ℚ))
    {t2 x : ℚ} (l2 : a2 ≤ t2) (u2 : t2 ≤ b2)
    (hx0 : 0 ≤ x) (hxHi : x ≤ XqQ g n t2 - (g.r1Lo : ℚ)) :
    rank lamNear muNear x (YqQ g e0 t2 - s) +
      (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n t2 - x) + (g.b2 : ℚ) * s +
      baseQ g s0 k0 s2 k2 l1 e0 n t2 ≤ (g.L : ℚ) := by
  have hgJ : (0 : ℚ) < (g.gJ : ℚ) := by exact_mod_cast hg.gJ
  have hgJB : (g.gJ : ℚ) ≤ (g.gB : ℚ) := by exact_mod_cast hg.gJB
  have hXanti : ∀ {u v : ℚ}, u ≤ v → XqQ g n v ≤ XqQ g n u := by
    intro u v huv; simp only [XqQ]; nlinarith
  have hdiagA : (0 : ℚ) ≤ 2 * lamNear * (g.gJ : ℚ) * (2 * (g.gB : ℚ) - (g.gJ : ℚ)) + (g.gB : ℚ) ^ 2 := by
    have h1 : 0 ≤ 2 * lamNear * (g.gJ : ℚ) * (2 * (g.gB : ℚ) - (g.gJ : ℚ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) lamNear_pos.le) hgJ.le) (by linarith)
    nlinarith [sq_nonneg (g.gB : ℚ)]
  -- Helper: diagonal convexity for `x(u) = Xq(n, u) - c` whenever `c <= r1Hi` and `c <= Xq(n, b2)`
  have diag_bound : ∀ (c u : ℚ), (g.r1Lo : ℚ) ≤ c → c ≤ (g.r1Hi : ℚ) → c ≤ XqQ g n b2 →
      a2 ≤ u → u ≤ b2 →
      rank lamNear muNear (XqQ g n u - c) (YqQ g e0 u - s) +
        (g.b1 : ℚ) * c + (g.b2 : ℚ) * s + baseQ g s0 k0 s2 k2 l1 e0 n u ≤ (g.L : ℚ) := by
    intro c u hclo hchi hcb hau hub
    have hmin_c : ∀ w, min (g.r1Hi : ℚ) (XqQ g n w - (XqQ g n w - c)) = c := by
      intro w
      have : XqQ g n w - (XqQ g n w - c) = c := by ring
      rw [this]; exact min_eq_right hchi
    exact quad_le_seg
      (f := fun w => rank lamNear muNear (XqQ g n w - c) (YqQ g e0 w - s) +
        (g.b1 : ℚ) * c + (g.b2 : ℚ) * s + baseQ g s0 k0 s2 k2 l1 e0 n w)
      (A := 2 * lamNear * (g.gJ : ℚ) * (2 * (g.gB : ℚ) - (g.gJ : ℚ)) + (g.gB : ℚ) ^ 2)
      hdiagA (by intro w; simp only [rank, XqQ, YqQ, baseQ]; ring)
      hau hub
      (by
        have hxa := ha (XqQ g n a2 - c)
          (by have := hXanti (hau.trans hub); linarith)
          (by linarith)
        rw [hmin_c a2] at hxa; exact hxa)
      (by
        have hxb := hb (XqQ g n b2 - c) (by linarith) (by linarith)
        rw [hmin_c b2] at hxb; exact hxb)
  -- Helper: fixed-`x` linear-in-`Xq` convexity on `[u1, u2]`
  have lin_x_bound : ∀ {u1 u2 : ℚ}, u1 ≤ t2 → t2 ≤ u2 →
      rank lamNear muNear x (YqQ g e0 u1 - s) + (g.b1 : ℚ) * (XqQ g n u1 - x) +
        (g.b2 : ℚ) * s + baseQ g s0 k0 s2 k2 l1 e0 n u1 ≤ (g.L : ℚ) →
      rank lamNear muNear x (YqQ g e0 u2 - s) + (g.b1 : ℚ) * (XqQ g n u2 - x) +
        (g.b2 : ℚ) * s + baseQ g s0 k0 s2 k2 l1 e0 n u2 ≤ (g.L : ℚ) →
      rank lamNear muNear x (YqQ g e0 t2 - s) + (g.b1 : ℚ) * (XqQ g n t2 - x) +
        (g.b2 : ℚ) * s + baseQ g s0 k0 s2 k2 l1 e0 n t2 ≤ (g.L : ℚ) := by
    intro u1 u2 hu1 hu2 h1 h2
    exact quad_le_seg
      (f := fun w => rank lamNear muNear x (YqQ g e0 w - s) + (g.b1 : ℚ) * (XqQ g n w - x) +
        (g.b2 : ℚ) * s + baseQ g s0 k0 s2 k2 l1 e0 n w)
      (A := (g.gB : ℚ) ^ 2) (sq_nonneg _)
      (by intro w; simp only [rank, XqQ, YqQ, baseQ]; ring)
      hu1 hu2 h1 h2
  -- Helper: fixed-`x` constant-`r1Hi` convexity on `[u1, u2]`
  have const_x_bound : ∀ {u1 u2 : ℚ}, u1 ≤ t2 → t2 ≤ u2 →
      rank lamNear muNear x (YqQ g e0 u1 - s) + (g.b1 : ℚ) * (g.r1Hi : ℚ) +
        (g.b2 : ℚ) * s + baseQ g s0 k0 s2 k2 l1 e0 n u1 ≤ (g.L : ℚ) →
      rank lamNear muNear x (YqQ g e0 u2 - s) + (g.b1 : ℚ) * (g.r1Hi : ℚ) +
        (g.b2 : ℚ) * s + baseQ g s0 k0 s2 k2 l1 e0 n u2 ≤ (g.L : ℚ) →
      rank lamNear muNear x (YqQ g e0 t2 - s) + (g.b1 : ℚ) * (g.r1Hi : ℚ) +
        (g.b2 : ℚ) * s + baseQ g s0 k0 s2 k2 l1 e0 n t2 ≤ (g.L : ℚ) := by
    intro u1 u2 hu1 hu2 h1 h2
    exact quad_le_seg
      (f := fun w => rank lamNear muNear x (YqQ g e0 w - s) + (g.b1 : ℚ) * (g.r1Hi : ℚ) +
        (g.b2 : ℚ) * s + baseQ g s0 k0 s2 k2 l1 e0 n w)
      (A := (g.gB : ℚ) ^ 2) (sq_nonneg _)
      (by intro w; simp only [rank, YqQ, baseQ]; ring)
      hu1 hu2 h1 h2
  rcases hnsX with hXle | hXge
  · -- Subcase 1: `Xq(n, a2) <= r1Hi` => `Xq(n, w) - x <= r1Hi` everywhere!
    have hmin_t : min (g.r1Hi : ℚ) (XqQ g n t2 - x) = XqQ g n t2 - x :=
      min_eq_right (by have := hXanti l2; linarith)
    rw [hmin_t]
    have ha_lin : rank lamNear muNear x (YqQ g e0 a2 - s) + (g.b1 : ℚ) * (XqQ g n a2 - x) +
        (g.b2 : ℚ) * s + baseQ g s0 k0 s2 k2 l1 e0 n a2 ≤ (g.L : ℚ) := by
      have h := ha x hx0 (hxHi.trans (by have := hXanti l2; linarith))
      rw [min_eq_right (by linarith)] at h; exact h
    by_cases hxb : x ≤ XqQ g n b2 - (g.r1Lo : ℚ)
    · have hb_lin : rank lamNear muNear x (YqQ g e0 b2 - s) + (g.b1 : ℚ) * (XqQ g n b2 - x) +
          (g.b2 : ℚ) * s + baseQ g s0 k0 s2 k2 l1 e0 n b2 ≤ (g.L : ℚ) := by
        have h := hb x hx0 hxb
        rw [min_eq_right (by have := hXanti (l2.trans u2); linarith)] at h; exact h
      exact lin_x_bound l2 u2 ha_lin hb_lin
    · push Not at hxb
      let t' : ℚ := (g.c2 : ℚ) - (x + (g.r1Lo : ℚ) - (g.gU : ℚ) * ((g.c1 : ℚ) - n)) / (g.gJ : ℚ)
      have ht' : XqQ g n t' - (g.r1Lo : ℚ) = x := by
        simp only [XqQ, t']; field_simp [hgJ.ne']; ring
      have lt' : t2 ≤ t' := by
        have h : (g.gJ : ℚ) * (t' - t2) = (XqQ g n t2 - (g.r1Lo : ℚ)) - x := by
          rw [← ht']; simp only [XqQ]; ring
        have : 0 ≤ (g.gJ : ℚ) * (t' - t2) := by rw [h]; linarith
        linarith [nonneg_of_mul_nonneg_right this hgJ]
      have ut' : t' ≤ b2 := by
        have h : (g.gJ : ℚ) * (b2 - t') = x - (XqQ g n b2 - (g.r1Lo : ℚ)) := by
          rw [← ht']; simp only [XqQ]; ring
        have : 0 ≤ (g.gJ : ℚ) * (b2 - t') := by rw [h]; linarith
        linarith [nonneg_of_mul_nonneg_right this hgJ]
      have hd := diag_bound (g.r1Lo : ℚ) t' le_rfl (by exact_mod_cast hg.r1) hr1Lo_b2 (l2.trans lt') ut'
      rw [ht'] at hd
      have hxeq : XqQ g n t' - x = (g.r1Lo : ℚ) := by linarith
      exact lin_x_bound l2 lt' ha_lin (by rw [hxeq]; exact hd)
  · -- Subcase 2: `r1Hi <= Xq(n, b2)` => BOTH `r1Lo`-diag and `r1Hi`-diag are valid on `[a2, b2]`!
    by_cases hsplit : XqQ g n t2 - x ≤ (g.r1Hi : ℚ)
    · rw [min_eq_right hsplit]
      -- Left endpoint `tL` in `[a2, t2]` where `Xq(n, tL) - x <= r1Hi`
      have hLeft : ∃ tL, a2 ≤ tL ∧ tL ≤ t2 ∧
          rank lamNear muNear x (YqQ g e0 tL - s) + (g.b1 : ℚ) * (XqQ g n tL - x) +
            (g.b2 : ℚ) * s + baseQ g s0 k0 s2 k2 l1 e0 n tL ≤ (g.L : ℚ) := by
        by_cases hxa : XqQ g n a2 - x ≤ (g.r1Hi : ℚ)
        · refine ⟨a2, le_rfl, l2, ?_⟩
          have h := ha x hx0 (hxHi.trans (by have := hXanti l2; linarith))
          rw [min_eq_right hxa] at h; exact h
        · push Not at hxa
          let t' : ℚ := (g.c2 : ℚ) - (x + (g.r1Hi : ℚ) - (g.gU : ℚ) * ((g.c1 : ℚ) - n)) / (g.gJ : ℚ)
          have ht' : XqQ g n t' - (g.r1Hi : ℚ) = x := by
            simp only [XqQ, t']; field_simp [hgJ.ne']; ring
          have lat' : a2 ≤ t' := by
            have h : (g.gJ : ℚ) * (t' - a2) = (XqQ g n a2 - (g.r1Hi : ℚ)) - x := by
              rw [← ht']; simp only [XqQ]; ring
            have : 0 ≤ (g.gJ : ℚ) * (t' - a2) := by rw [h]; linarith
            linarith [nonneg_of_mul_nonneg_right this hgJ]
          have lt't : t' ≤ t2 := by
            have h : (g.gJ : ℚ) * (t2 - t') = x - (XqQ g n t2 - (g.r1Hi : ℚ)) := by
              rw [← ht']; simp only [XqQ]; ring
            have : 0 ≤ (g.gJ : ℚ) * (t2 - t') := by rw [h]; linarith
            linarith [nonneg_of_mul_nonneg_right this hgJ]
          have hd := diag_bound (g.r1Hi : ℚ) t' (by exact_mod_cast hg.r1) le_rfl hXge lat' (lt't.trans u2)
          rw [ht'] at hd
          have hxeq : XqQ g n t' - x = (g.r1Hi : ℚ) := by linarith
          exact ⟨t', lat', lt't, by rw [hxeq]; exact hd⟩
      -- Right endpoint `tR` in `[t2, b2]`
      have hRight : ∃ tR, t2 ≤ tR ∧ tR ≤ b2 ∧
          rank lamNear muNear x (YqQ g e0 tR - s) + (g.b1 : ℚ) * (XqQ g n tR - x) +
            (g.b2 : ℚ) * s + baseQ g s0 k0 s2 k2 l1 e0 n tR ≤ (g.L : ℚ) := by
        by_cases hxb : x ≤ XqQ g n b2 - (g.r1Lo : ℚ)
        · refine ⟨b2, u2, le_rfl, ?_⟩
          have h := hb x hx0 hxb
          have hcr : XqQ g n b2 - x ≤ (g.r1Hi : ℚ) := by have := hXanti u2; linarith
          rw [min_eq_right hcr] at h; exact h
        · push Not at hxb
          let t' : ℚ := (g.c2 : ℚ) - (x + (g.r1Lo : ℚ) - (g.gU : ℚ) * ((g.c1 : ℚ) - n)) / (g.gJ : ℚ)
          have ht' : XqQ g n t' - (g.r1Lo : ℚ) = x := by
            simp only [XqQ, t']; field_simp [hgJ.ne']; ring
          have lt' : t2 ≤ t' := by
            have h : (g.gJ : ℚ) * (t' - t2) = (XqQ g n t2 - (g.r1Lo : ℚ)) - x := by
              rw [← ht']; simp only [XqQ]; ring
            have : 0 ≤ (g.gJ : ℚ) * (t' - t2) := by rw [h]; linarith
            linarith [nonneg_of_mul_nonneg_right this hgJ]
          have ut' : t' ≤ b2 := by
            have h : (g.gJ : ℚ) * (b2 - t') = x - (XqQ g n b2 - (g.r1Lo : ℚ)) := by
              rw [← ht']; simp only [XqQ]; ring
            have : 0 ≤ (g.gJ : ℚ) * (b2 - t') := by rw [h]; linarith
            linarith [nonneg_of_mul_nonneg_right this hgJ]
          have hd := diag_bound (g.r1Lo : ℚ) t' le_rfl (by exact_mod_cast hg.r1) hr1Lo_b2 (l2.trans lt') ut'
          rw [ht'] at hd
          have hxeq : XqQ g n t' - x = (g.r1Lo : ℚ) := by linarith
          exact ⟨t', lt', ut', by rw [hxeq]; exact hd⟩
      obtain ⟨tL, _, hL2, hLv⟩ := hLeft
      obtain ⟨tR, h2R, _, hRv⟩ := hRight
      exact lin_x_bound hL2 h2R hLv hRv
    · push Not at hsplit
      rw [min_eq_left hsplit.le]
      have ha_c : rank lamNear muNear x (YqQ g e0 a2 - s) + (g.b1 : ℚ) * (g.r1Hi : ℚ) +
          (g.b2 : ℚ) * s + baseQ g s0 k0 s2 k2 l1 e0 n a2 ≤ (g.L : ℚ) := by
        have h := ha x hx0 (hxHi.trans (by have := hXanti l2; linarith))
        have hge : (g.r1Hi : ℚ) ≤ XqQ g n a2 - x := by have := hXanti l2; linarith
        rw [min_eq_left hge] at h; exact h
      by_cases hxb : (g.r1Hi : ℚ) ≤ XqQ g n b2 - x
      · have hb_c : rank lamNear muNear x (YqQ g e0 b2 - s) + (g.b1 : ℚ) * (g.r1Hi : ℚ) +
            (g.b2 : ℚ) * s + baseQ g s0 k0 s2 k2 l1 e0 n b2 ≤ (g.L : ℚ) := by
          have hr1 : (g.r1Lo : ℚ) ≤ (g.r1Hi : ℚ) := by exact_mod_cast hg.r1
          have h := hb x hx0 (by linarith)
          rw [min_eq_left hxb] at h; exact h
        exact const_x_bound l2 u2 ha_c hb_c
      · push Not at hxb
        let t' : ℚ := (g.c2 : ℚ) - (x + (g.r1Hi : ℚ) - (g.gU : ℚ) * ((g.c1 : ℚ) - n)) / (g.gJ : ℚ)
        have ht' : XqQ g n t' - (g.r1Hi : ℚ) = x := by
          simp only [XqQ, t']; field_simp [hgJ.ne']; ring
        have lt' : t2 ≤ t' := by
          have h : (g.gJ : ℚ) * (t' - t2) = (XqQ g n t2 - (g.r1Hi : ℚ)) - x := by
            rw [← ht']; simp only [XqQ]; ring
          have : 0 ≤ (g.gJ : ℚ) * (t' - t2) := by rw [h]; linarith
          linarith [nonneg_of_mul_nonneg_right this hgJ]
        have ut' : t' ≤ b2 := by
          have h : (g.gJ : ℚ) * (b2 - t') = x - (XqQ g n b2 - (g.r1Hi : ℚ)) := by
            rw [← ht']; simp only [XqQ]; ring
          have : 0 ≤ (g.gJ : ℚ) * (b2 - t') := by rw [h]; linarith
          linarith [nonneg_of_mul_nonneg_right this hgJ]
        have hd := diag_bound (g.r1Hi : ℚ) t' (by exact_mod_cast hg.r1) le_rfl hXge (l2.trans lt') ut'
        rw [ht'] at hd
        exact const_x_bound l2 lt' ha_c hd

/-- Eliminate `e0` then `e2` on a fixed-`s` sheet (`y = Yq(e0, e2) - s`). -/
private theorem sheet_cell_le {g : RectGD} (hg : RectGood g) {s0 k0 s2 k2 l1 n s a0 b0 a2 b2 : ℤ}
    (hXr : g.r1Lo ≤ XqI g n b2)
    (hnsX : XqI g n a2 ≤ g.r1Hi ∨ g.r1Hi ≤ XqI g n b2)
    (h00 : ∀ x, 0 ≤ x → x ≤ XqQ g n a2 - (g.r1Lo : ℚ) →
      rank lamNear muNear x (YqQ g a0 a2 - s) + (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n a2 - x) +
        (g.b2 : ℚ) * s + baseQ g s0 k0 s2 k2 l1 a0 n a2 ≤ (g.L : ℚ))
    (h02 : ∀ x, 0 ≤ x → x ≤ XqQ g n b2 - (g.r1Lo : ℚ) →
      rank lamNear muNear x (YqQ g a0 b2 - s) + (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n b2 - x) +
        (g.b2 : ℚ) * s + baseQ g s0 k0 s2 k2 l1 a0 n b2 ≤ (g.L : ℚ))
    (h20 : ∀ x, 0 ≤ x → x ≤ XqQ g n a2 - (g.r1Lo : ℚ) →
      rank lamNear muNear x (YqQ g b0 a2 - s) + (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n a2 - x) +
        (g.b2 : ℚ) * s + baseQ g s0 k0 s2 k2 l1 b0 n a2 ≤ (g.L : ℚ))
    (h22 : ∀ x, 0 ≤ x → x ≤ XqQ g n b2 - (g.r1Lo : ℚ) →
      rank lamNear muNear x (YqQ g b0 b2 - s) + (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n b2 - x) +
        (g.b2 : ℚ) * s + baseQ g s0 k0 s2 k2 l1 b0 n b2 ≤ (g.L : ℚ))
    {t0 t2 : ℤ} (l0 : a0 ≤ t0) (u0 : t0 ≤ b0) (l2 : a2 ≤ t2) (u2 : t2 ≤ b2)
    {x : ℚ} (hx0 : 0 ≤ x) (hxHi : x ≤ XqQ g n t2 - (g.r1Lo : ℚ)) :
    rank lamNear muNear x (YqQ g t0 t2 - s) +
      (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n t2 - x) + (g.b2 : ℚ) * s +
      baseQ g s0 k0 s2 k2 l1 t0 n t2 ≤ (g.L : ℚ) := by
  have hr1Q : (g.r1Lo : ℚ) ≤ XqQ g n b2 := by rw [XqQ_int]; exact_mod_cast hXr
  have hnsQ : XqQ g n a2 ≤ (g.r1Hi : ℚ) ∨ (g.r1Hi : ℚ) ≤ XqQ g n b2 := by
    rw [XqQ_int, XqQ_int]
    rcases hnsX with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have edge_a0 := shifted_edge_le hg hr1Q hnsQ h00 h02
    (by exact_mod_cast l2) (by exact_mod_cast u2) hx0 hxHi
  have edge_b0 := shifted_edge_le hg hr1Q hnsQ h20 h22
    (by exact_mod_cast l2) (by exact_mod_cast u2) hx0 hxHi
  exact quad_le_seg
    (f := fun w => rank lamNear muNear x (YqQ g w t2 - s) +
      (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n t2 - x) + (g.b2 : ℚ) * s +
      baseQ g s0 k0 s2 k2 l1 w n t2)
    (A := (g.gU : ℚ) ^ 2) (sq_nonneg _)
    (by intro w; simp only [rank, YqQ, baseQ]; ring)
    (by exact_mod_cast l0) (by exact_mod_cast u0) edge_a0 edge_b0

/-- Affine bound at `y = 0` over `[a0, b0] x [a2, b2]` when `Yq(a0, a2) <= r2Hi` and `Xq` does not straddle `r1Hi`. -/
private theorem low_y0_cell_le {g : RectGD} (hg : RectGood g) {s0 k0 s2 k2 l1 n a0 b0 a2 b2 : ℤ}
    (hXr : g.r1Lo ≤ XqI g n b2)
    (hnsX : XqI g n a2 ≤ g.r1Hi ∨ g.r1Hi ≤ XqI g n b2)
    (hYle : YqI g a0 a2 ≤ g.r2Hi)
    (h00 : rectCornerOK g s0 k0 s2 k2 l1 a0 n a2 = true)
    (h02 : rectCornerOK g s0 k0 s2 k2 l1 a0 n b2 = true)
    (h20 : rectCornerOK g s0 k0 s2 k2 l1 b0 n a2 = true)
    (h22 : rectCornerOK g s0 k0 s2 k2 l1 b0 n b2 = true)
    (hYr : g.r2Lo ≤ YqI g b0 b2)
    {t0 t2 : ℤ} (l0 : a0 ≤ t0) (u0 : t0 ≤ b0) (l2 : a2 ≤ t2) (u2 : t2 ≤ b2)
    {x : ℚ} (hx0 : 0 ≤ x) :
    rank lamNear muNear x 0 + (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n t2 - x) +
      (g.b2 : ℚ) * YqQ g t0 t2 + baseQ g s0 k0 s2 k2 l1 t0 n t2 ≤ (g.L : ℚ) := by
  have hXmono : ∀ {u v : ℤ}, u ≤ v → XqI g n v ≤ XqI g n u := by
    intro u v huv; simp only [XqI]; have := hg.gJ; nlinarith
  have hYmono : ∀ {u0 v0 u2 v2 : ℤ}, u0 ≤ v0 → u2 ≤ v2 → YqI g v0 v2 ≤ YqI g u0 u2 := by
    intro u0 v0 u2 v2 h0 h2; simp only [YqI]; have := hg.gU; have := hg.gJ; have := hg.gJB; nlinarith
  have corner_low : ∀ {e0 e2 : ℤ}, a0 ≤ e0 → e0 ≤ b0 → a2 ≤ e2 → e2 ≤ b2 →
      rectCornerOK g s0 k0 s2 k2 l1 e0 n e2 = true →
      (K0n : ℚ) + (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n e2) +
        (g.b2 : ℚ) * YqQ g e0 e2 + baseQ g s0 k0 s2 k2 l1 e0 n e2 ≤ (g.L : ℚ) := by
    intro e0 e2 he0l he0u he2l he2u hc
    have hX : g.r1Lo ≤ XqI g n e2 := hXr.trans (hXmono he2u)
    have hY : g.r2Lo ≤ YqI g e0 e2 := hYr.trans (hYmono he0u he2u)
    have hYl : YqI g e0 e2 ≤ g.r2Hi := (hYmono he0l he2l).trans hYle
    unfold rectCornerOK at hc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with (hbadX | hbadY) | hle
    · omega
    · omega
    · have hleQ : (maxRankRect g.b1 g.b2 (XqI g n e2) (YqI g e0 e2) g.r1Lo g.r1Hi g.r2Lo g.r2Hi : ℚ) +
          (baseI g s0 k0 s2 k2 l1 e0 n e2 : ℚ) ≤ (g.L : ℚ) := by exact_mod_cast hle
      have hvLow : (K0n + g.b1 * min g.r1Hi (XqI g n e2) + g.b2 * YqI g e0 e2 : ℤ) ≤
          maxRankRect g.b1 g.b2 (XqI g n e2) (YqI g e0 e2) g.r1Lo g.r1Hi g.r2Lo g.r2Hi := by
        unfold maxRankRect; dsimp only; rw [ite_eq_left hYl]; exact le_max_right _ _
      have hvLowQ : ((K0n + g.b1 * min g.r1Hi (XqI g n e2) + g.b2 * YqI g e0 e2 : ℤ) : ℚ) ≤
          (maxRankRect g.b1 g.b2 (XqI g n e2) (YqI g e0 e2) g.r1Lo g.r1Hi g.r2Lo g.r2Hi : ℚ) := by
        exact_mod_cast hvLow
      rw [XqQ_int, YqQ_int, baseQ_int]
      push_cast at hvLowQ
      linarith
  have c00 := corner_low le_rfl (l0.trans u0) le_rfl (l2.trans u2) h00
  have c02 := corner_low le_rfl (l0.trans u0) (l2.trans u2) le_rfl h02
  have c20 := corner_low (l0.trans u0) le_rfl le_rfl (l2.trans u2) h20
  have c22 := corner_low (l0.trans u0) le_rfl (l2.trans u2) le_rfl h22
  have hK : rank lamNear muNear x 0 ≤ (K0n : ℚ) := rank_zero_le_near x
  have hmx : min (g.r1Hi : ℚ) (XqQ g n t2 - x) ≤ min (g.r1Hi : ℚ) (XqQ g n t2) :=
    min_le_min le_rfl (by linarith)
  have hbm : (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n t2 - x) ≤
      (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n t2) :=
    mul_le_mul_of_nonneg_left hmx (by exact_mod_cast hg.b1)
  suffices haff : (K0n : ℚ) + (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n t2) +
      (g.b2 : ℚ) * YqQ g t0 t2 + baseQ g s0 k0 s2 k2 l1 t0 n t2 ≤ (g.L : ℚ) by
    linarith
  rcases hnsX with hXle | hXge
  · have hmin_w : ∀ {w : ℤ}, a2 ≤ w → min (g.r1Hi : ℚ) (XqQ g n w) = XqQ g n w := by
      intro w hw; apply min_eq_right; rw [XqQ_int]
      exact_mod_cast (hXmono hw).trans hXle
    rw [hmin_w le_rfl] at c00 c20
    rw [hmin_w (l2.trans u2)] at c02 c22
    rw [hmin_w l2]
    have side : ∀ e0 : ℚ,
        (K0n : ℚ) + (g.b1 : ℚ) * XqQ g n a2 + (g.b2 : ℚ) * YqQ g e0 a2 + baseQ g s0 k0 s2 k2 l1 e0 n a2 ≤ (g.L : ℚ) →
        (K0n : ℚ) + (g.b1 : ℚ) * XqQ g n b2 + (g.b2 : ℚ) * YqQ g e0 b2 + baseQ g s0 k0 s2 k2 l1 e0 n b2 ≤ (g.L : ℚ) →
        (K0n : ℚ) + (g.b1 : ℚ) * XqQ g n t2 + (g.b2 : ℚ) * YqQ g e0 t2 + baseQ g s0 k0 s2 k2 l1 e0 n t2 ≤ (g.L : ℚ) := by
      intro e0 ha hb
      exact quad_le_seg
        (f := fun w => (K0n : ℚ) + (g.b1 : ℚ) * XqQ g n w + (g.b2 : ℚ) * YqQ g e0 w + baseQ g s0 k0 s2 k2 l1 e0 n w)
        (A := 0) le_rfl (by intro w; simp only [XqQ, YqQ, baseQ]; ring)
        (by exact_mod_cast l2) (by exact_mod_cast u2) ha hb
    exact quad_le_seg
      (f := fun w => (K0n : ℚ) + (g.b1 : ℚ) * XqQ g n t2 + (g.b2 : ℚ) * YqQ g w t2 + baseQ g s0 k0 s2 k2 l1 w n t2)
      (A := 0) le_rfl (by intro w; simp only [XqQ, YqQ, baseQ]; ring)
      (by exact_mod_cast l0) (by exact_mod_cast u0) (side a0 c00 c02) (side b0 c20 c22)
  · have hmin_w : ∀ {w : ℤ}, w ≤ b2 → min (g.r1Hi : ℚ) (XqQ g n w) = (g.r1Hi : ℚ) := by
      intro w hw; apply min_eq_left; rw [XqQ_int]
      exact_mod_cast hXge.trans (hXmono hw)
    rw [hmin_w (l2.trans u2)] at c00 c20
    rw [hmin_w le_rfl] at c02 c22
    rw [hmin_w u2]
    have side : ∀ e0 : ℚ,
        (K0n : ℚ) + (g.b1 : ℚ) * (g.r1Hi : ℚ) + (g.b2 : ℚ) * YqQ g e0 a2 + baseQ g s0 k0 s2 k2 l1 e0 n a2 ≤ (g.L : ℚ) →
        (K0n : ℚ) + (g.b1 : ℚ) * (g.r1Hi : ℚ) + (g.b2 : ℚ) * YqQ g e0 b2 + baseQ g s0 k0 s2 k2 l1 e0 n b2 ≤ (g.L : ℚ) →
        (K0n : ℚ) + (g.b1 : ℚ) * (g.r1Hi : ℚ) + (g.b2 : ℚ) * YqQ g e0 t2 + baseQ g s0 k0 s2 k2 l1 e0 n t2 ≤ (g.L : ℚ) := by
      intro e0 ha hb
      exact quad_le_seg
        (f := fun w => (K0n : ℚ) + (g.b1 : ℚ) * (g.r1Hi : ℚ) + (g.b2 : ℚ) * YqQ g e0 w + baseQ g s0 k0 s2 k2 l1 e0 n w)
        (A := 0) le_rfl (by intro w; simp only [YqQ, baseQ]; ring)
        (by exact_mod_cast l2) (by exact_mod_cast u2) ha hb
    exact quad_le_seg
      (f := fun w => (K0n : ℚ) + (g.b1 : ℚ) * (g.r1Hi : ℚ) + (g.b2 : ℚ) * YqQ g w t2 + baseQ g s0 k0 s2 k2 l1 w n t2)
      (A := 0) le_rfl (by intro w; simp only [YqQ, baseQ]; ring)
      (by exact_mod_cast l0) (by exact_mod_cast u0) (side a0 c00 c02) (side b0 c20 c22)

def rectCellAtN (g : RectGD) (s0 k0 s2 k2 l1 a0 b0 n a2 b2 : ℤ) : Bool :=
  if decide (XqI g n a2 < g.r1Lo) || decide (YqI g a0 a2 < g.r2Lo) then true
  else
    let c00 := rectCornerOK g s0 k0 s2 k2 l1 a0 n a2
    let c02 := rectCornerOK g s0 k0 s2 k2 l1 a0 n b2
    let c20 := rectCornerOK g s0 k0 s2 k2 l1 b0 n a2
    let c22 := rectCornerOK g s0 k0 s2 k2 l1 b0 n b2
    let okInt := decide (b0 ≤ a0 + 1) && decide (b2 ≤ a2 + 1)
    let okConvex :=
      decide (g.r1Lo ≤ XqI g n b2) && decide (g.r2Lo ≤ YqI g b0 b2) &&
      (decide (XqI g n a2 ≤ g.r1Hi) || decide (g.r1Hi ≤ XqI g n b2)) &&
      (decide (YqI g a0 a2 ≤ g.r2Hi) || decide (g.r2Hi ≤ YqI g b0 b2))
    c00 && c02 && c20 && c22 && (okInt || okConvex)

theorem rectCellAtN_sound {g : RectGD} (hg : RectGood g) {s0 k0 s2 k2 l1 a0 b0 n a2 b2 : ℤ}
    (hc : rectCellAtN g s0 k0 s2 k2 l1 a0 b0 n a2 b2 = true)
    {t0 t2 : ℤ} (l0 : a0 ≤ t0) (u0 : t0 ≤ b0) (l2 : a2 ≤ t2) (u2 : t2 ≤ b2)
    {x y : ℚ} (hx0 : 0 ≤ x) (hxHi : x ≤ (XqI g n t2 - g.r1Lo : ℤ))
    (hy0 : 0 ≤ y) (hyHi : y ≤ (YqI g t0 t2 - g.r2Lo : ℤ)) :
    objQ g s0 k0 s2 k2 l1 t0 n t2 x y ≤ (g.L : ℚ) := by
  have hXmono : ∀ {u v : ℤ}, u ≤ v → XqI g n v ≤ XqI g n u := by
    intro u v huv; simp only [XqI]; have := hg.gJ; nlinarith
  have hYmono : ∀ {u0 v0 u2 v2 : ℤ}, u0 ≤ v0 → u2 ≤ v2 → YqI g v0 v2 ≤ YqI g u0 u2 := by
    intro u0 v0 u2 v2 h0 h2; simp only [YqI]; have := hg.gU; have := hg.gJ; have := hg.gJB; nlinarith
  have hXt : g.r1Lo ≤ XqI g n t2 := by
    have : (0 : ℚ) ≤ (XqI g n t2 - g.r1Lo : ℤ) := hx0.trans hxHi
    have : (0 : ℤ) ≤ XqI g n t2 - g.r1Lo := by exact_mod_cast this
    omega
  have hYt : g.r2Lo ≤ YqI g t0 t2 := by
    have : (0 : ℚ) ≤ (YqI g t0 t2 - g.r2Lo : ℤ) := hy0.trans hyHi
    have : (0 : ℤ) ≤ YqI g t0 t2 - g.r2Lo := by exact_mod_cast this
    omega
  have hXa : g.r1Lo ≤ XqI g n a2 := hXt.trans (hXmono l2)
  have hYa : g.r2Lo ≤ YqI g a0 a2 := hYt.trans (hYmono l0 l2)
  unfold rectCellAtN at hc
  have hnf : (decide (XqI g n a2 < g.r1Lo) || decide (YqI g a0 a2 < g.r2Lo)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [hnf] at hc
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨h00, h02⟩, h20⟩, h22⟩, ⟨hb01, hb21⟩ | ⟨⟨⟨hXr, hYr⟩, hnsX⟩, hnsY⟩⟩ := hc
  · have ht0 : t0 = a0 ∨ t0 = b0 := by omega
    have ht2 : t2 = a2 ∨ t2 = b2 := by omega
    rcases ht0 with rfl | rfl <;> rcases ht2 with rfl | rfl
    · exact rectCorner_sound hg h00 hx0 hxHi hy0 hyHi
    · exact rectCorner_sound hg h02 hx0 hxHi hy0 hyHi
    · exact rectCorner_sound hg h20 hx0 hxHi hy0 hyHi
    · exact rectCorner_sound hg h22 hx0 hxHi hy0 hyHi
  · have hxHiQ : x ≤ XqQ g n t2 - (g.r1Lo : ℚ) := by rw [XqQ_int]; push_cast at hxHi; exact hxHi
    have hyHiQ : y ≤ YqQ g t0 t2 - (g.r2Lo : ℚ) := by rw [YqQ_int]; push_cast at hyHi; exact hyHi
    have hHigh : rank lamNear muNear x (YqQ g t0 t2 - (g.r2Lo : ℚ)) +
        (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n t2 - x) + (g.b2 : ℚ) * (g.r2Lo : ℚ) +
        baseQ g s0 k0 s2 k2 l1 t0 n t2 ≤ (g.L : ℚ) :=
      sheet_cell_le hg hXr hnsX
        (fun x' hx' hxu => corner_evalAtY_le hg h00 (hXr.trans (hXmono (l2.trans u2)))
          (hYr.trans (hYmono (l0.trans u0) (l2.trans u2))) (Or.inl rfl) hx' hxu)
        (fun x' hx' hxu => corner_evalAtY_le hg h02 hXr
          (hYr.trans (hYmono (l0.trans u0) le_rfl)) (Or.inl rfl) hx' hxu)
        (fun x' hx' hxu => corner_evalAtY_le hg h20 (hXr.trans (hXmono (l2.trans u2)))
          (hYr.trans (hYmono le_rfl (l2.trans u2))) (Or.inl rfl) hx' hxu)
        (fun x' hx' hxu => corner_evalAtY_le hg h22 hXr hYr (Or.inl rfl) hx' hxu)
        l0 u0 l2 u2 hx0 hxHiQ
    unfold objQ
    rcases hnsY with hYle | hYge
    · have hYtle : YqQ g t0 t2 ≤ (g.r2Hi : ℚ) := by
        rw [YqQ_int]; exact_mod_cast (hYmono l0 l2).trans hYle
      have hminY : min (g.r2Hi : ℚ) (YqQ g t0 t2 - y) = YqQ g t0 t2 - y :=
        min_eq_right (by linarith)
      rw [hminY]
      have hLow := low_y0_cell_le hg hXr hnsX hYle h00 h02 h20 h22 hYr l0 u0 l2 u2 hx0
      exact quad_le_seg
        (f := fun t => rank lamNear muNear x t + (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n t2 - x) +
          (g.b2 : ℚ) * (YqQ g t0 t2 - t) + baseQ g s0 k0 s2 k2 l1 t0 n t2)
        (A := 1) zero_le_one (by intro t; unfold rank; ring)
        hy0 hyHiQ
        (by simpa [sub_zero] using hLow)
        (by
          have : YqQ g t0 t2 - (YqQ g t0 t2 - (g.r2Lo : ℚ)) = (g.r2Lo : ℚ) := by ring
          rw [this]; exact hHigh)
    · have hLowSheet : rank lamNear muNear x (YqQ g t0 t2 - (g.r2Hi : ℚ)) +
          (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n t2 - x) + (g.b2 : ℚ) * (g.r2Hi : ℚ) +
          baseQ g s0 k0 s2 k2 l1 t0 n t2 ≤ (g.L : ℚ) :=
        sheet_cell_le hg hXr hnsX
          (fun x' hx' hxu => corner_evalAtY_le hg h00 (hXr.trans (hXmono (l2.trans u2)))
            (hYr.trans (hYmono (l0.trans u0) (l2.trans u2)))
            (Or.inr ⟨rfl, hYge.trans (hYmono (l0.trans u0) (l2.trans u2))⟩) hx' hxu)
          (fun x' hx' hxu => corner_evalAtY_le hg h02 hXr
            (hYr.trans (hYmono (l0.trans u0) le_rfl))
            (Or.inr ⟨rfl, hYge.trans (hYmono (l0.trans u0) le_rfl)⟩) hx' hxu)
          (fun x' hx' hxu => corner_evalAtY_le hg h20 (hXr.trans (hXmono (l2.trans u2)))
            (hYr.trans (hYmono le_rfl (l2.trans u2)))
            (Or.inr ⟨rfl, hYge.trans (hYmono le_rfl (l2.trans u2))⟩) hx' hxu)
          (fun x' hx' hxu => corner_evalAtY_le hg h22 hXr hYr (Or.inr ⟨rfl, hYge⟩) hx' hxu)
          l0 u0 l2 u2 hx0 hxHiQ
      by_cases hyMid : YqQ g t0 t2 - (g.r2Hi : ℚ) ≤ y
      · have hminY : min (g.r2Hi : ℚ) (YqQ g t0 t2 - y) = YqQ g t0 t2 - y :=
          min_eq_right (by linarith)
        rw [hminY]
        exact quad_le_seg
          (f := fun t => rank lamNear muNear x t + (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n t2 - x) +
            (g.b2 : ℚ) * (YqQ g t0 t2 - t) + baseQ g s0 k0 s2 k2 l1 t0 n t2)
          (A := 1) zero_le_one (by intro t; unfold rank; ring)
          hyMid hyHiQ
          (by
            have : YqQ g t0 t2 - (YqQ g t0 t2 - (g.r2Hi : ℚ)) = (g.r2Hi : ℚ) := by ring
            rw [this]; exact hLowSheet)
          (by
            have : YqQ g t0 t2 - (YqQ g t0 t2 - (g.r2Lo : ℚ)) = (g.r2Lo : ℚ) := by ring
            rw [this]; exact hHigh)
      · push Not at hyMid
        have hminY : min (g.r2Hi : ℚ) (YqQ g t0 t2 - y) = (g.r2Hi : ℚ) :=
          min_eq_left (by linarith)
        rw [hminY]
        have hmono := rank_mono_y hx0 hy0 hyMid.le
        linarith

/-! ## Section 3: Full 3D Shifted-Box Grid Sweep (`rectGridOK` / `rectGrid_sound`) -/

def payN (terms : List (ℕ × ℕ)) (r : ℕ) : ℕ :=
  (terms.map fun t => t.2 * min t.1 r).sum

def linS (terms : List (ℕ × ℕ)) (b : ℕ) : ℕ :=
  (terms.map fun t => cond (Nat.ble b t.1) t.2 0).sum

def linK (terms : List (ℕ × ℕ)) (b : ℕ) : ℕ :=
  (terms.map fun t => cond (Nat.ble b t.1) 0 (t.2 * t.1)).sum

theorem payN_le_lin (terms : List (ℕ × ℕ)) (b r : ℕ) :
    payN terms r ≤ linS terms b * r + linK terms b := by
  induction terms with
  | nil => simp [payN, linS, linK]
  | cons t ts ih =>
    have e0 : payN (t :: ts) r = t.2 * min t.1 r + payN ts r := rfl
    have e1 : linS (t :: ts) b = cond (Nat.ble b t.1) t.2 0 + linS ts b := rfl
    have e2 : linK (t :: ts) b = cond (Nat.ble b t.1) 0 (t.2 * t.1) + linK ts b := rfl
    rw [e0, e1, e2, Nat.add_mul]
    have h : t.2 * min t.1 r ≤
        cond (Nat.ble b t.1) t.2 0 * r + cond (Nat.ble b t.1) 0 (t.2 * t.1) := by
      cases Nat.ble b t.1
      · simp only [Bool.cond_false, Nat.zero_mul, Nat.zero_add]
        exact Nat.mul_le_mul_left _ (min_le_left _ _)
      · simp only [Bool.cond_true, Nat.add_zero]
        exact Nat.mul_le_mul_left _ (min_le_right _ _)
    omega

def sweepNat (cellOK : ℕ → ℕ → Bool) (top : ℕ) : ℕ → List ℕ → Bool
  | _, [] => false
  | a, b :: bs => cellOK a b && (Nat.ble top b || sweepNat cellOK top b bs)

theorem sweepNat_sound {P : ℕ → Prop} {cellOK : ℕ → ℕ → Bool} {top : ℕ}
    (sound : ∀ a b, cellOK a b = true → ∀ t, a ≤ t → t ≤ b → P t) :
    ∀ (bs : List ℕ) (a : ℕ), sweepNat cellOK top a bs = true → ∀ t, a ≤ t → t ≤ top → P t := by
  intro bs
  induction bs with
  | nil => intro a h; simp [sweepNat] at h
  | cons b bs ih =>
    intro a h t l u
    simp only [sweepNat, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases Nat.le_total t b with tb | bt
    · exact sound a b h.1 t l tb
    · rcases h.2 with hb | hrest
      · exact sound a b h.1 t l (u.trans (Nat.le_of_ble_eq_true hb))
      · exact ih b hrest t bt u

def allRangeNat (lo count : ℕ) (p : ℕ → Bool) : Bool :=
  match count with
  | 0 => true
  | k + 1 => p (lo + k) && allRangeNat lo k p

theorem allRangeNat_sound {lo count : ℕ} {p : ℕ → Bool}
    (h : allRangeNat lo count p = true) :
    ∀ n, lo ≤ n → n < lo + count → p n = true := by
  induction count with
  | zero => intro n h1 h2; omega
  | succ k ih =>
    intro n h1 h2
    simp only [allRangeNat, Bool.and_eq_true] at h
    by_cases heq : n = lo + k
    · rw [heq]; exact h.1
    · exact ih h.2 n h1 (by omega)

def rectCell2 (g : RectGD) (T0 T1 T2 : List (ℕ × ℕ)) (a1 b1 a0 b0 a2 b2 : ℕ) : Bool :=
  let s0 : ℤ := (linS T0 b0 : ℕ)
  let k0 : ℤ := (linK T0 b0 : ℕ)
  let s2 : ℤ := (linS T2 b2 : ℕ)
  let k2 : ℤ := (linK T2 b2 : ℕ)
  allRangeNat a1 (b1 + 1 - a1) fun n =>
    rectCellAtN g s0 k0 s2 k2 (payN T1 n : ℕ) a0 b0 n a2 b2

def rectCell0 (g : RectGD) (T0 T1 T2 : List (ℕ × ℕ)) (a1 b1 a2 b2 : ℕ) (bps2 : List ℕ) (a0 b0 : ℕ) : Bool :=
  sweepNat (rectCell2 g T0 T1 T2 a1 b1 a0 b0) b2 a2 bps2

def rectGridOK (g : RectGD) (T0 T1 T2 : List (ℕ × ℕ))
    (a0 b0 a1 b1 a2 b2 : ℕ) (bps0 bps2 : List ℕ) : Bool :=
  decide (0 ≤ g.gU) && decide (0 < g.gJ) && decide (g.gJ ≤ g.gB) &&
  decide (0 ≤ g.b1) && decide (0 ≤ g.b2) &&
  decide (g.r1Lo ≤ g.r1Hi) && decide (g.r2Lo ≤ g.r2Hi) &&
  Nat.ble a1 b1 &&
  sweepNat (rectCell0 g T0 T1 T2 a1 b1 a2 b2 bps2) b0 a0 bps0

theorem rectGrid_sound {g : RectGD} {T0 T1 T2 : List (ℕ × ℕ)}
    {a0 b0 a1 b1 a2 b2 : ℕ} {bps0 bps2 : List ℕ}
    (h : rectGridOK g T0 T1 T2 a0 b0 a1 b1 a2 b2 bps0 bps2 = true) :
    ∀ t0, a0 ≤ t0 → t0 ≤ b0 → ∀ n, a1 ≤ n → n ≤ b1 → ∀ t2, a2 ≤ t2 → t2 ≤ b2 →
      ∀ x y : ℚ, 0 ≤ x → x ≤ (XqI g n t2 - g.r1Lo : ℤ) →
        0 ≤ y → y ≤ (YqI g t0 t2 - g.r2Lo : ℤ) →
        objQ g 0 (payN T0 t0 : ℕ) 0 (payN T2 t2 : ℕ) (payN T1 n : ℕ) t0 n t2 x y ≤ (g.L : ℚ) := by
  simp only [rectGridOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hgU, hgJ⟩, hgJB⟩, hb1⟩, hb2⟩, hr1⟩, hr2⟩, hab1⟩, hs0⟩ := h
  have hab1' : a1 ≤ b1 := Nat.le_of_ble_eq_true hab1
  have hg : RectGood g := ⟨hgU, hgJ, hgJB, hb1, hb2, hr1, hr2⟩
  intro t0 l0 u0 n l1 u1 t2 l2 u2 x y hx0 hxHi hy0 hyHi
  refine sweepNat_sound
    (P := fun t0 => ∀ t2, a2 ≤ t2 → t2 ≤ b2 →
      ∀ x y : ℚ, 0 ≤ x → x ≤ (XqI g n t2 - g.r1Lo : ℤ) →
        0 ≤ y → y ≤ (YqI g t0 t2 - g.r2Lo : ℤ) →
        objQ g 0 (payN T0 t0 : ℕ) 0 (payN T2 t2 : ℕ) (payN T1 n : ℕ) t0 n t2 x y ≤ (g.L : ℚ))
    ?_ bps0 a0 hs0 t0 l0 u0 t2 l2 u2 x y hx0 hxHi hy0 hyHi
  intro c0 d0 hc0 t0' lc0 uc0 t2' l2' u2' x' y' hx0' hxHi' hy0' hyHi'
  refine sweepNat_sound
    (P := fun t2' => ∀ x' y' : ℚ, 0 ≤ x' → x' ≤ (XqI g n t2' - g.r1Lo : ℤ) →
      0 ≤ y' → y' ≤ (YqI g t0' t2' - g.r2Lo : ℤ) →
      objQ g 0 (payN T0 t0' : ℕ) 0 (payN T2 t2' : ℕ) (payN T1 n : ℕ) t0' n t2' x' y' ≤ (g.L : ℚ))
    ?_ bps2 a2 hc0 t2' l2' u2' x' y' hx0' hxHi' hy0' hyHi'
  intro c2 d2 hc2 t2'' lc2 uc2 x'' y'' hx0'' hxHi'' hy0'' hyHi''
  have hcell : rectCellAtN g (linS T0 d0 : ℕ) (linK T0 d0 : ℕ) (linS T2 d2 : ℕ) (linK T2 d2 : ℕ)
      (payN T1 n : ℕ) c0 d0 n c2 d2 = true :=
    allRangeNat_sound hc2 n l1 (by omega)
  have hbig := rectCellAtN_sound hg hcell
    (by exact_mod_cast lc0) (by exact_mod_cast uc0)
    (by exact_mod_cast lc2) (by exact_mod_cast uc2)
    hx0'' hxHi'' hy0'' hyHi''
  have hp0 : ((payN T0 t0' : ℕ) : ℚ) ≤ ((linS T0 d0 : ℕ) : ℚ) * (t0' : ℚ) + ((linK T0 d0 : ℕ) : ℚ) := by
    exact_mod_cast payN_le_lin T0 d0 t0'
  have hp2 : ((payN T2 t2'' : ℕ) : ℚ) ≤ ((linS T2 d2 : ℕ) : ℚ) * (t2'' : ℚ) + ((linK T2 d2 : ℕ) : ℚ) := by
    exact_mod_cast payN_le_lin T2 d2 t2''
  unfold objQ baseQ at hbig ⊢
  push_cast at hbig ⊢
  linarith

/-! ## Section 4: Fast Raw-`Nat` Zero-Division Vertex-Once Checker (`gridFast` / `gridFast_sound`) -/

def P4N : ℕ := 6451297530150912
def P2N : ℕ := 3225648765075456
def QnN : ℕ := 23097182701
def DnN : ℕ := 8274513118
def K0nN : ℕ := 1559329
def P8Dn : ℕ := 106762692082709443727327232

private theorem P4N_eq : (P4N : ℚ) = (P4 : ℚ) := by unfold P4N P4; norm_num
private theorem P2N_eq : (P2N : ℚ) = (P2 : ℚ) := by unfold P2N P2; norm_num
private theorem QnN_eq : (QnN : ℚ) = (Qn : ℚ) := by unfold QnN Qn; norm_num
private theorem DnN_eq : (DnN : ℚ) = (Dn : ℚ) := by unfold DnN Dn; norm_num
private theorem K0nN_eq : (K0nN : ℚ) = (K0n : ℚ) := by unfold K0nN K0n; norm_num
private theorem P8Dn_eq : (P8Dn : ℚ) = 2 * (P4 : ℚ) * (Dn : ℚ) := by unfold P8Dn P4 Dn; norm_num

private theorem nat_ble_eq_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  cases h : Nat.ble a b
  · constructor
    · intro _; by_contra hle; push Not at hle; rw [Nat.ble_eq.mpr hle] at h; cases h
    · intro _; rfl
  · have hle := Nat.le_of_ble_eq_true h
    constructor
    · intro hh; cases hh
    · intro hlt; omega

def maxQuadXLE (y xA xB slopeX constAdd L : ℕ) : Bool :=
  let y2 := Nat.add y 2
  let PyQ := Nat.add (Nat.mul P4N y2) QnN
  let sD := Nat.mul slopeX DnN
  let base := Nat.add (Nat.add (Nat.mul y2 y2) 1) constAdd
  bif Nat.ble PyQ (Nat.add sD (Nat.mul P4N (Nat.add xA 1))) then
    let u := Nat.add xA 1
    Nat.ble (Nat.add (Nat.mul PyQ u) (Nat.mul DnN base))
      (Nat.add (Nat.mul DnN (Nat.add L (Nat.mul slopeX xA))) (Nat.mul (Nat.mul P2N u) u))
  else bif Nat.ble (Nat.add sD (Nat.mul P4N (Nat.add xB 1))) PyQ then
    let u := Nat.add xB 1
    Nat.ble (Nat.add (Nat.mul PyQ u) (Nat.mul DnN base))
      (Nat.add (Nat.mul DnN (Nat.add L (Nat.mul slopeX xB))) (Nat.mul (Nat.mul P2N u) u))
  else
    let C := Nat.sub PyQ sD
    Nat.ble (Nat.add (Nat.mul C C) (Nat.mul P8Dn (Nat.add slopeX base))) (Nat.mul P8Dn L)

theorem maxQuadXLE_sound {y xA xB slopeX constAdd L : ℕ} {x : ℚ}
    (h : maxQuadXLE y xA xB slopeX constAdd L = true)
    (hlo : (xA : ℚ) ≤ x) (hhi : x ≤ (xB : ℚ)) :
    rank lamNear muNear x (y : ℚ) - (slopeX : ℚ) * x + (constAdd : ℚ) ≤ (L : ℚ) := by
  have hDnQ : (0 : ℚ) < (Dn : ℚ) := by exact_mod_cast Dn_pos
  have hP4Q : (0 : ℚ) < (P4 : ℚ) := by exact_mod_cast P4_pos
  have hP42 : (P4 : ℚ) = 2 * (P2 : ℚ) := by exact_mod_cast P4_eq_two_P2
  have hP2Q : (0 : ℚ) < (P2 : ℚ) := by linarith
  have hRank : rank lamNear muNear x (y : ℚ) - (slopeX : ℚ) * x + (constAdd : ℚ) =
      (((P4 : ℚ) * ((y : ℚ) + 2) + (Qn : ℚ)) * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2) / (Dn : ℚ) -
        (slopeX : ℚ) * x + (((y : ℚ) + 2) ^ 2 + 1 + (constAdd : ℚ)) := by
    rw [rank_eq_div]; ring
  rw [hRank]
  set PyQQ : ℚ := (P4 : ℚ) * ((y : ℚ) + 2) + (Qn : ℚ)
  set CnumQ : ℚ := PyQQ - (slopeX : ℚ) * (Dn : ℚ)
  set baseQ : ℚ := ((y : ℚ) + 2) ^ 2 + 1 + (constAdd : ℚ)
  have hRew : ∀ t : ℚ,
      (PyQQ * (t + 1) - (P2 : ℚ) * (t + 1) ^ 2) / (Dn : ℚ) - (slopeX : ℚ) * t =
      (CnumQ * (t + 1) - (P2 : ℚ) * (t + 1) ^ 2) / (Dn : ℚ) + (slopeX : ℚ) := by
    intro t; simp only [CnumQ]; field_simp [hDnQ.ne']; ring
  unfold maxQuadXLE at h
  dsimp only at h
  cases h1 : Nat.ble (Nat.add (Nat.mul P4N (Nat.add y 2)) QnN)
      (Nat.add (Nat.mul slopeX DnN) (Nat.mul P4N (Nat.add xA 1)))
  · rw [h1, Bool.cond_false] at h
    cases h2 : Nat.ble (Nat.add (Nat.mul slopeX DnN) (Nat.mul P4N (Nat.add xB 1)))
        (Nat.add (Nat.mul P4N (Nat.add y 2)) QnN)
    · rw [h2, Bool.cond_false] at h
      have h1lt : slopeX * DnN + P4N * (xA + 1) < P4N * (y + 2) + QnN := by
        simp only [Nat.add_eq, Nat.mul_eq] at h1
        by_contra hle; push Not at hle; rw [Nat.ble_eq.mpr hle] at h1; cases h1
      have hle_sD : slopeX * DnN ≤ P4N * (y + 2) + QnN := by omega
      have h3 := (Nat.cast_le (α := ℚ)).mpr (Nat.le_of_ble_eq_true h)
      simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h3
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle_sD, Nat.cast_ofNat, Nat.cast_one] at h3
      rw [P4N_eq, QnN_eq, DnN_eq, P8Dn_eq] at h3
      rw [hRew x]
      have hsq : (0 : ℚ) ≤ ((P4 : ℚ) * (x + 1) - CnumQ) ^ 2 := sq_nonneg _
      have hkey : 2 * (P4 : ℚ) * (CnumQ * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2) =
          CnumQ * CnumQ - ((P4 : ℚ) * (x + 1) - CnumQ) ^ 2 := by rw [hP42]; ring
      have hpeak : (CnumQ * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2) / (Dn : ℚ) ≤
          (CnumQ * CnumQ) / (2 * (P4 : ℚ) * (Dn : ℚ)) := by
        have hden : (0 : ℚ) < 2 * (P4 : ℚ) * (Dn : ℚ) := by positivity
        rw [div_le_div_iff₀ hDnQ hden]
        have hm := mul_le_mul_of_nonneg_right
          (show 2 * (P4 : ℚ) * (CnumQ * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2) ≤ CnumQ * CnumQ by linarith) hDnQ.le
        linarith
      have hden : (0 : ℚ) < 2 * (P4 : ℚ) * (Dn : ℚ) := by positivity
      have hdiv3 : (CnumQ * CnumQ) / (2 * (P4 : ℚ) * (Dn : ℚ)) + (slopeX : ℚ) + baseQ ≤ (L : ℚ) := by
        have h3' : CnumQ * CnumQ + 2 * (P4 : ℚ) * (Dn : ℚ) * ((slopeX : ℚ) + baseQ) ≤
            2 * (P4 : ℚ) * (Dn : ℚ) * (L : ℚ) := by
          have hsqy : ((y : ℚ) + 2) ^ 2 = ((y : ℚ) + 2) * ((y : ℚ) + 2) := sq _
          simp only [CnumQ, PyQQ, baseQ, hsqy] at h3 ⊢; linarith
        rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, div_le_iff₀ hden]
        linarith
      linarith
    · rw [h2, Bool.cond_true] at h
      have h2Q : (P4 : ℚ) * ((xB : ℚ) + 1) ≤ CnumQ := by
        have q := (Nat.cast_le (α := ℚ)).mpr (Nat.le_of_ble_eq_true h2)
        simp only [Nat.add_eq, Nat.mul_eq] at q; push_cast at q; rw [P4N_eq, QnN_eq, DnN_eq] at q
        simp only [CnumQ, PyQQ]; linarith
      have hstep : CnumQ * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2 ≤
          CnumQ * ((xB : ℚ) + 1) - (P2 : ℚ) * ((xB : ℚ) + 1) ^ 2 := by
        have hfac : (CnumQ * ((xB : ℚ) + 1) - (P2 : ℚ) * ((xB : ℚ) + 1) ^ 2) -
            (CnumQ * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2) =
            ((xB : ℚ) - x) * (CnumQ - (P2 : ℚ) * ((xB : ℚ) + x + 2)) := by ring
        have h2' : (P2 : ℚ) * ((xB : ℚ) + x + 2) ≤ CnumQ := by
          have hm := mul_le_mul_of_nonneg_left (show (xB : ℚ) + x + 2 ≤ 2 * ((xB : ℚ) + 1) by linarith) hP2Q.le
          rw [hP42] at h2Q; linarith
        have := mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr h2')
        linarith
      have hdiv : (PyQQ * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2) / (Dn : ℚ) - (slopeX : ℚ) * x ≤
          (PyQQ * ((xB : ℚ) + 1) - (P2 : ℚ) * ((xB : ℚ) + 1) ^ 2) / (Dn : ℚ) - (slopeX : ℚ) * (xB : ℚ) := by
        rw [hRew x, hRew (xB : ℚ)]; linarith [div_le_div_of_nonneg_right hstep hDnQ.le]
      have h3 := (Nat.cast_le (α := ℚ)).mpr (Nat.le_of_ble_eq_true h)
      simp only [Nat.add_eq, Nat.mul_eq] at h3; push_cast at h3; rw [P4N_eq, P2N_eq, QnN_eq, DnN_eq] at h3
      have h3' : (PyQQ * ((xB : ℚ) + 1) - (P2 : ℚ) * ((xB : ℚ) + 1) ^ 2) / (Dn : ℚ) - (slopeX : ℚ) * (xB : ℚ) + baseQ ≤ (L : ℚ) := by
        rw [← le_sub_iff_add_le, sub_le_iff_le_add, div_le_iff₀ hDnQ]
        simp only [PyQQ, baseQ] at h3 ⊢; nlinarith
      linarith
  · rw [h1, Bool.cond_true] at h
    have h1Q : CnumQ ≤ (P4 : ℚ) * ((xA : ℚ) + 1) := by
      have q := (Nat.cast_le (α := ℚ)).mpr (Nat.le_of_ble_eq_true h1)
      simp only [Nat.add_eq, Nat.mul_eq] at q; push_cast at q; rw [P4N_eq, QnN_eq, DnN_eq] at q
      simp only [CnumQ, PyQQ]; linarith
    have hstep : CnumQ * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2 ≤
        CnumQ * ((xA : ℚ) + 1) - (P2 : ℚ) * ((xA : ℚ) + 1) ^ 2 := by
      have hfac : (CnumQ * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2) -
          (CnumQ * ((xA : ℚ) + 1) - (P2 : ℚ) * ((xA : ℚ) + 1) ^ 2) =
          (x - (xA : ℚ)) * (CnumQ - (P2 : ℚ) * (x + (xA : ℚ) + 2)) := by ring
      have h1' : CnumQ ≤ (P2 : ℚ) * (x + (xA : ℚ) + 2) := by
        have hm := mul_le_mul_of_nonneg_left (show 2 * ((xA : ℚ) + 1) ≤ x + (xA : ℚ) + 2 by linarith) hP2Q.le
        rw [hP42] at h1Q; linarith
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) (sub_nonpos.mpr h1')
      linarith
    have hdiv : (PyQQ * (x + 1) - (P2 : ℚ) * (x + 1) ^ 2) / (Dn : ℚ) - (slopeX : ℚ) * x ≤
        (PyQQ * ((xA : ℚ) + 1) - (P2 : ℚ) * ((xA : ℚ) + 1) ^ 2) / (Dn : ℚ) - (slopeX : ℚ) * (xA : ℚ) := by
      rw [hRew x, hRew (xA : ℚ)]; linarith [div_le_div_of_nonneg_right hstep hDnQ.le]
    have h3 := (Nat.cast_le (α := ℚ)).mpr (Nat.le_of_ble_eq_true h)
    simp only [Nat.add_eq, Nat.mul_eq] at h3; push_cast at h3; rw [P4N_eq, P2N_eq, QnN_eq, DnN_eq] at h3
    have h3' : (PyQQ * ((xA : ℚ) + 1) - (P2 : ℚ) * ((xA : ℚ) + 1) ^ 2) / (Dn : ℚ) - (slopeX : ℚ) * (xA : ℚ) + baseQ ≤ (L : ℚ) := by
      rw [← le_sub_iff_add_le, sub_le_iff_le_add, div_le_iff₀ hDnQ]
      simp only [PyQQ, baseQ] at h3 ⊢; nlinarith
    linarith

def evalAtYLE (b1 Xq r1Lo r1Hi y payY L : ℕ) : Bool :=
  let x2Lo := Nat.sub Xq r1Hi
  let x2Hi := Nat.sub Xq r1Lo
  maxQuadXLE y x2Lo x2Hi b1 (Nat.add (Nat.mul b1 Xq) payY) L &&
  (Nat.ble Xq r1Hi || maxQuadXLE y 0 x2Lo 0 (Nat.add (Nat.mul b1 r1Hi) payY) L)

theorem evalAtYLE_sound {b1 Xq r1Lo r1Hi y payY L : ℕ} {x : ℚ}
    (h : evalAtYLE b1 Xq r1Lo r1Hi y payY L = true)
    (hXr : r1Lo ≤ Xq) (hx0 : 0 ≤ x) (hxHi : x ≤ (Xq : ℚ) - (r1Lo : ℚ)) :
    rank lamNear muNear x (y : ℚ) + (b1 : ℚ) * min (r1Hi : ℚ) ((Xq : ℚ) - x) + (payY : ℚ) ≤ (L : ℚ) := by
  unfold evalAtYLE at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  by_cases hsplit : (Xq : ℚ) - (r1Hi : ℚ) ≤ x
  · rw [min_eq_right (by linarith)]
    have hlo : ((Nat.sub Xq r1Hi : ℕ) : ℚ) ≤ x := by
      by_cases hle : Xq ≤ r1Hi
      · rw [Nat.sub_eq, Nat.sub_eq_zero_of_le hle]; exact_mod_cast hx0
      · push Not at hle; rw [Nat.sub_eq, Nat.cast_sub hle.le]; exact hsplit
    have hhi : x ≤ ((Nat.sub Xq r1Lo : ℕ) : ℚ) := by rw [Nat.sub_eq, Nat.cast_sub hXr]; exact hxHi
    have hv := maxQuadXLE_sound h.1 hlo hhi
    simp only [Nat.add_eq, Nat.mul_eq] at hv; push_cast at hv; linarith
  · push Not at hsplit
    have hgt : r1Hi < Xq := by
      have : (r1Hi : ℚ) < (Xq : ℚ) := by linarith
      exact_mod_cast this
    have hq1 : maxQuadXLE y 0 (Nat.sub Xq r1Hi) 0 (Nat.add (Nat.mul b1 r1Hi) payY) L = true := by
      rcases h.2 with hle | hok
      · have := Nat.le_of_ble_eq_true hle; omega
      · exact hok
    rw [min_eq_left (by linarith)]
    have hhi : x ≤ ((Nat.sub Xq r1Hi : ℕ) : ℚ) := by rw [Nat.sub_eq, Nat.cast_sub hgt.le]; linarith
    have hv := maxQuadXLE_sound hq1 (by exact_mod_cast hx0) hhi
    simp only [Nat.add_eq, Nat.mul_eq] at hv; push_cast at hv; linarith

def maxRankRectLE (b1 b2 Xq Yq r1Lo r1Hi r2Lo r2Hi baseV L : ℕ) : Bool :=
  evalAtYLE b1 Xq r1Lo r1Hi (Nat.sub Yq r2Lo) (Nat.add (Nat.mul b2 r2Lo) baseV) L &&
  (bif Nat.ble Yq r2Hi then
     Nat.ble (Nat.add (Nat.add (Nat.add K0nN (Nat.mul b1 (bif Nat.ble r1Hi Xq then r1Hi else Xq))) (Nat.mul b2 Yq)) baseV) L
   else
     evalAtYLE b1 Xq r1Lo r1Hi (Nat.sub Yq r2Hi) (Nat.add (Nat.mul b2 r2Hi) baseV) L)

def payNN : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (k, g) :: ts, r => Nat.add (Nat.mul g (bif Nat.ble k r then k else r)) (payNN ts r)

theorem payNN_eq (terms : List (ℕ × ℕ)) (r : ℕ) : payNN terms r = payN terms r := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨k, g⟩
    show Nat.add (Nat.mul g (bif Nat.ble k r then k else r)) (payNN ts r) = g * min k r + payN ts r
    rw [ih, Nat.add_eq, Nat.mul_eq]
    cases h : Nat.ble k r
    · have hlt : r < k := by
        by_contra hle; push Not at hle; rw [Nat.ble_eq.mpr hle] at h; cases h
      rw [Bool.cond_false, min_eq_right hlt.le]
    · rw [Bool.cond_true, min_eq_left (Nat.le_of_ble_eq_true h)]

def allListN (p : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | x :: xs => p x && allListN p xs

theorem allListN_sound {p : ℕ → Bool} {xs : List ℕ} (h : allListN p xs = true) :
    ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons a tl ih =>
    intro x hx
    simp only [allListN, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | htl
    · exact h.1
    · exact ih h.2 x htl

def noSplitIn (u v : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (k, g) :: ts => (Nat.ble g 0 || Nat.ble k u || Nat.ble v k) && noSplitIn u v ts

theorem lin_eq_payN_of_noSplit {u v : ℕ} (huv : u ≤ v) {terms : List (ℕ × ℕ)}
    (h : noSplitIn u v terms = true) :
    linS terms v * u + linK terms v = payN terms u ∧
    linS terms v * v + linK terms v = payN terms v := by
  induction terms with
  | nil => simp [linS, linK, payN]
  | cons t ts ih =>
    rcases t with ⟨k, g⟩
    simp only [noSplitIn, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨ih1, ih2⟩ := ih h.2
    have e0u : payN ((k, g) :: ts) u = g * min k u + payN ts u := rfl
    have e0v : payN ((k, g) :: ts) v = g * min k v + payN ts v := rfl
    have e1 : linS ((k, g) :: ts) v = cond (Nat.ble v k) g 0 + linS ts v := rfl
    have e2 : linK ((k, g) :: ts) v = cond (Nat.ble v k) 0 (g * k) + linK ts v := rfl
    rw [e0u, e0v, e1, e2, Nat.add_mul, Nat.add_mul]
    rcases h.1 with (hg0 | hku) | hvk
    · have hg : g = 0 := Nat.le_zero.mp (Nat.le_of_ble_eq_true hg0)
      subst hg; cases Nat.ble v k <;> simp only [Bool.cond_false, Bool.cond_true, Nat.zero_mul, Nat.zero_add] <;> omega
    · have hku' := Nat.le_of_ble_eq_true hku
      cases hv : Nat.ble v k
      · simp only [Bool.cond_false, Nat.zero_mul, Nat.zero_add]
        rw [min_eq_left hku', min_eq_left (hku'.trans huv)]; omega
      · have hvk' := Nat.le_of_ble_eq_true hv
        have heq : k = v := le_antisymm (hku'.trans huv) hvk'
        have hu : u = v := le_antisymm huv (heq ▸ hku')
        subst heq; subst hu
        simp only [Bool.cond_true, min_self]; omega
    · have hvk' := Nat.le_of_ble_eq_true hvk
      rw [Nat.ble_eq.mpr hvk']
      simp only [Bool.cond_true]
      rw [min_eq_right (huv.trans hvk'), min_eq_right hvk']; omega

def chainSteps (terms : List (ℕ × ℕ)) (b : ℕ) : ℕ → List ℕ → Bool
  | u, [] => Nat.beq u b
  | u, v :: vs => Nat.ble u v && noSplitIn u v terms && chainSteps terms b v vs

def chainCovers (a b : ℕ) (terms : List (ℕ × ℕ)) : List ℕ → Bool
  | [] => false
  | x :: xs => Nat.beq x a && chainSteps terms b x xs

theorem chainSteps_find {terms : List (ℕ × ℕ)} {b : ℕ} :
    ∀ (vs : List ℕ) (u : ℕ), chainSteps terms b u vs = true →
      ∀ t, u ≤ t → t ≤ b →
        ∃ x y, x ∈ u :: vs ∧ y ∈ u :: vs ∧ u ≤ x ∧ x ≤ t ∧ t ≤ y ∧ y ≤ b ∧ noSplitIn x y terms = true := by
  intro vs
  induction vs with
  | nil =>
    intro u h t hu ht
    have hub : u = b := Nat.eq_of_beq_eq_true h
    clear h
    have hns : noSplitIn u u terms = true := by
      induction terms with
      | nil => rfl
      | cons p ps ih =>
        rcases p with ⟨k, g⟩
        simp only [noSplitIn, Bool.and_eq_true, Bool.or_eq_true]
        refine ⟨?_, ih⟩
        rcases Nat.le_total k u with hle | hge
        · left; right; exact Nat.ble_eq.mpr hle
        · right; exact Nat.ble_eq.mpr hge
    exact ⟨u, u, List.mem_cons_self, List.mem_cons_self, le_rfl, hu, by omega, by omega, hns⟩
  | cons v vs ih =>
    intro u h t hu ht
    simp only [chainSteps, Bool.and_eq_true] at h
    have huv := Nat.le_of_ble_eq_true h.1.1
    have hvb : v ≤ b := by
      have hsub : ∀ (ws : List ℕ) (w : ℕ), chainSteps terms b w ws = true → w ≤ b := by
        intro ws; induction ws with
        | nil => intro w hw; exact (Nat.eq_of_beq_eq_true hw).le
        | cons z zs ihz =>
          intro w hw; simp only [chainSteps, Bool.and_eq_true] at hw
          exact (Nat.le_of_ble_eq_true hw.1.1).trans (ihz z hw.2)
      exact hsub vs v h.2
    rcases Nat.le_total t v with htv | hvt
    · exact ⟨u, v, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, le_rfl, hu, htv, hvb, h.1.2⟩
    · obtain ⟨x, y, hx, hy, hvx, hxt, hty, hyb, hns⟩ := ih v h.2 t hvt ht
      exact ⟨x, y, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy, huv.trans hvx, hxt, hty, hyb, hns⟩

def gridFast (gU gJ gB c0 c1 c2 b0 b1 b2 b3 r1Lo r1Hi r2Lo r2Hi L : ℕ)
    (T0 T1 T2 : List (ℕ × ℕ)) (a0 b0c a1 b1c a2 b2c : ℕ) (bps0 bps2 : List ℕ) : Bool :=
  let gBJ := Nat.sub gB gJ
  let XqMin := Nat.add (Nat.mul gU (Nat.sub c1 b1c)) (Nat.mul gJ (Nat.sub c2 b2c))
  let XqMax := Nat.add (Nat.mul gU (Nat.sub c1 a1)) (Nat.mul gJ (Nat.sub c2 a2))
  let YqMin := Nat.add (Nat.mul gU (Nat.sub c0 b0c)) (Nat.mul gB (Nat.sub c2 b2c))
  let YqMax := Nat.add (Nat.mul gU (Nat.sub c0 a0)) (Nat.mul gB (Nat.sub c2 a2))
  Nat.ble 1 gJ && Nat.ble gJ gB &&
  Nat.ble a0 b0c && Nat.ble b0c c0 &&
  Nat.ble a1 b1c && Nat.ble b1c c1 &&
  Nat.ble a2 b2c && Nat.ble b2c c2 &&
  Nat.ble r1Lo r1Hi && Nat.ble r2Lo r2Hi &&
  Nat.ble r1Lo XqMin && Nat.ble r2Lo YqMin &&
  (Nat.ble XqMax r1Hi || Nat.ble r1Hi XqMin) &&
  (Nat.ble YqMax r2Hi || Nat.ble r2Hi YqMin) &&
  chainCovers a0 b0c T0 bps0 && chainCovers a2 b2c T2 bps2 &&
  allListN (fun e0 =>
    let d0 := Nat.sub c0 e0
    let p0 := payNN T0 e0
    let b0J := Nat.mul b0 (Nat.mul gJ d0)
    allListN (fun e2 =>
      let d2 := Nat.sub c2 e2
      let Yq := Nat.add (Nat.mul gU d0) (Nat.mul gB d2)
      let base02 := Nat.add (Nat.add (Nat.add b0J (Nat.mul b3 (Nat.mul gU d2))) p0) (payNN T2 e2)
      allRangeNat a1 (Nat.sub (Nat.add b1c 1) a1) (fun n =>
        let d1 := Nat.sub c1 n
        let Xq := Nat.add (Nat.mul gU d1) (Nat.mul gJ d2)
        let baseV := Nat.add (Nat.add base02 (Nat.mul b0 (Nat.mul gBJ d1))) (payNN T1 n)
        maxRankRectLE b1 b2 Xq Yq r1Lo r1Hi r2Lo r2Hi baseV L))
      bps2)
    bps0

theorem gridFast_sound {gU gJ gB c0 c1 c2 b0 b1 b2 b3 r1Lo r1Hi r2Lo r2Hi L : ℕ}
    {T0 T1 T2 : List (ℕ × ℕ)} {a0 b0c a1 b1c a2 b2c : ℕ} {bps0 bps2 : List ℕ}
    (h : gridFast gU gJ gB c0 c1 c2 b0 b1 b2 b3 r1Lo r1Hi r2Lo r2Hi L T0 T1 T2 a0 b0c a1 b1c a2 b2c bps0 bps2 = true) :
    let g : RectGD := ⟨gU, gJ, gB, c0, c1, c2, b0, b1, b2, b3, r1Lo, r1Hi, r2Lo, r2Hi, L⟩
    ∀ t0, a0 ≤ t0 → t0 ≤ b0c → ∀ n, a1 ≤ n → n ≤ b1c → ∀ t2, a2 ≤ t2 → t2 ≤ b2c →
      ∀ x y : ℚ, 0 ≤ x → x ≤ (XqI g n t2 - g.r1Lo : ℤ) →
        0 ≤ y → y ≤ (YqI g t0 t2 - g.r2Lo : ℤ) →
        objQ g 0 (payN T0 t0 : ℕ) 0 (payN T2 t2 : ℕ) (payN T1 n : ℕ) t0 n t2 x y ≤ (g.L : ℚ) := by
  dsimp only
  set g : RectGD := ⟨gU, gJ, gB, c0, c1, c2, b0, b1, b2, b3, r1Lo, r1Hi, r2Lo, r2Hi, L⟩
  unfold gridFast at h
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgJ1, hgJB⟩, ha0b⟩, hb0c⟩, ha1b⟩, hb1c⟩, ha2b⟩, hb2c⟩, hr1⟩, hr2⟩, hXmin⟩, hYmin⟩, hnsX⟩, hnsY⟩, hch0⟩, hch2⟩, hall⟩ := h
  have hgJ : 1 ≤ gJ := Nat.le_of_ble_eq_true hgJ1
  have hgJB' : gJ ≤ gB := Nat.le_of_ble_eq_true hgJB
  have hb0c' := Nat.le_of_ble_eq_true hb0c
  have hb1c' := Nat.le_of_ble_eq_true hb1c
  have hb2c' := Nat.le_of_ble_eq_true hb2c
  have hr1' := Nat.le_of_ble_eq_true hr1
  have hr2' := Nat.le_of_ble_eq_true hr2
  have hXmin' := Nat.le_of_ble_eq_true hXmin
  have hYmin' := Nat.le_of_ble_eq_true hYmin
  have hg : RectGood g := ⟨Int.natCast_nonneg _,
    show (0 : ℤ) < (gJ : ℤ) by exact_mod_cast hgJ,
    show (gJ : ℤ) ≤ (gB : ℤ) by exact_mod_cast hgJB',
    Int.natCast_nonneg _, Int.natCast_nonneg _,
    show (r1Lo : ℤ) ≤ (r1Hi : ℤ) by exact_mod_cast hr1',
    show (r2Lo : ℤ) ≤ (r2Hi : ℤ) by exact_mod_cast hr2'⟩
  cases bps0 with
  | nil => simp [chainCovers] at hch0
  | cons x0 xs0 =>
  cases bps2 with
  | nil => simp [chainCovers] at hch2
  | cons x2 xs2 =>
  simp only [chainCovers, Bool.and_eq_true] at hch0 hch2
  have hx0 : x0 = a0 := Nat.eq_of_beq_eq_true hch0.1
  have hx2 : x2 = a2 := Nat.eq_of_beq_eq_true hch2.1
  rcases hx0.symm with rfl; rcases hx2.symm with rfl
  intro t0 lt0 ut0 n ln un t2 lt2 ut2 x y hx0' hxHi hy0' hyHi
  obtain ⟨u0, v0, hu0m, hv0m, ha0u0, lu0, uv0, hv0b, hns0⟩ := chainSteps_find xs0 a0 hch0.2 t0 lt0 ut0
  obtain ⟨u2, v2, hu2m, hv2m, ha2u2, lu2, uv2, hv2b, hns2⟩ := chainSteps_find xs2 a2 hch2.2 t2 lt2 ut2
  have hlin0 := lin_eq_payN_of_noSplit (lu0.trans uv0) hns0
  have hlin2 := lin_eq_payN_of_noSplit (lu2.trans uv2) hns2
  set s0 : ℕ := linS T0 v0
  set k0 : ℕ := linK T0 v0
  set s2 : ℕ := linS T2 v2
  set k2 : ℕ := linK T2 v2
  have hXq_eq : ∀ e2 ≤ c2, ((Nat.add (Nat.mul gU (Nat.sub c1 n)) (Nat.mul gJ (Nat.sub c2 e2)) : ℕ) : ℤ) = XqI g n e2 := by
    intro e2 he2; simp only [XqI, g, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (un.trans hb1c'), Nat.cast_sub he2]
  have hYq_eq : ∀ e0 ≤ c0, ∀ e2 ≤ c2, ((Nat.add (Nat.mul gU (Nat.sub c0 e0)) (Nat.mul gB (Nat.sub c2 e2)) : ℕ) : ℤ) = YqI g e0 e2 := by
    intro e0 he0 e2 he2; simp only [YqI, g, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub he0, Nat.cast_sub he2]
  have hXr_v2 : r1Lo ≤ Nat.add (Nat.mul gU (Nat.sub c1 n)) (Nat.mul gJ (Nat.sub c2 v2)) := by
    refine hXmin'.trans ?_
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
  have hYr_v0v2 : r2Lo ≤ Nat.add (Nat.mul gU (Nat.sub c0 v0)) (Nat.mul gB (Nat.sub c2 v2)) := by
    refine hYmin'.trans ?_
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
  have hXr_int : g.r1Lo ≤ XqI g n v2 := by
    rw [← hXq_eq v2 (hv2b.trans hb2c')]; show (r1Lo : ℤ) ≤ _; exact_mod_cast hXr_v2
  have hnsX_int : XqI g n u2 ≤ g.r1Hi ∨ g.r1Hi ≤ XqI g n v2 := by
    rw [← hXq_eq u2 (((lu2.trans uv2).trans hv2b).trans hb2c'), ← hXq_eq v2 (hv2b.trans hb2c')]
    rcases hnsX with hle | hge
    · left; have h1 := Nat.le_of_ble_eq_true hle
      have h2 : Nat.add (Nat.mul gU (Nat.sub c1 n)) (Nat.mul gJ (Nat.sub c2 u2)) ≤
          Nat.add (Nat.mul gU (Nat.sub c1 a1)) (Nat.mul gJ (Nat.sub c2 a2)) := by
        simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
      show _ ≤ (r1Hi : ℤ); exact_mod_cast h2.trans h1
    · right; have h1 := Nat.le_of_ble_eq_true hge
      have h2 : Nat.add (Nat.mul gU (Nat.sub c1 b1c)) (Nat.mul gJ (Nat.sub c2 b2c)) ≤
          Nat.add (Nat.mul gU (Nat.sub c1 n)) (Nat.mul gJ (Nat.sub c2 v2)) := by
        simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
      show (r1Hi : ℤ) ≤ _; exact_mod_cast h1.trans h2
  have hnsY_nat : Nat.add (Nat.mul gU (Nat.sub c0 u0)) (Nat.mul gB (Nat.sub c2 u2)) ≤ r2Hi ∨
      r2Hi ≤ Nat.add (Nat.mul gU (Nat.sub c0 v0)) (Nat.mul gB (Nat.sub c2 v2)) := by
    rcases hnsY with hle | hge
    · left; have h1 := Nat.le_of_ble_eq_true hle
      have h2 : Nat.add (Nat.mul gU (Nat.sub c0 u0)) (Nat.mul gB (Nat.sub c2 u2)) ≤
          Nat.add (Nat.mul gU (Nat.sub c0 a0)) (Nat.mul gB (Nat.sub c2 a2)) := by
        simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
      exact h2.trans h1
    · right; have h1 := Nat.le_of_ble_eq_true hge
      have h2 : Nat.add (Nat.mul gU (Nat.sub c0 b0c)) (Nat.mul gB (Nat.sub c2 b2c)) ≤
          Nat.add (Nat.mul gU (Nat.sub c0 v0)) (Nat.mul gB (Nat.sub c2 v2)) := by
        simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
      exact h1.trans h2
  -- Extract vertex `maxRankRectLE` for any corner `(e0, e2) in {u0, v0} x {u2, v2}`!
  have hCornerMR : ∀ e0 e2, (e0 = u0 ∨ e0 = v0) → (e2 = u2 ∨ e2 = v2) →
      let Xqn := Nat.add (Nat.mul gU (Nat.sub c1 n)) (Nat.mul gJ (Nat.sub c2 e2))
      let Yqn := Nat.add (Nat.mul gU (Nat.sub c0 e0)) (Nat.mul gB (Nat.sub c2 e2))
      let baseN := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul b0 (Nat.mul gJ (Nat.sub c0 e0)))
        (Nat.mul b3 (Nat.mul gU (Nat.sub c2 e2)))) (payNN T0 e0)) (payNN T2 e2))
        (Nat.mul b0 (Nat.mul (Nat.sub gB gJ) (Nat.sub c1 n)))) (payNN T1 n)
      maxRankRectLE b1 b2 Xqn Yqn r1Lo r1Hi r2Lo r2Hi baseN L = true ∧
      e0 ≤ c0 ∧ e2 ≤ c2 ∧ r1Lo ≤ Xqn ∧ r2Lo ≤ Yqn ∧
      (baseN : ℚ) = baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) e0 n e2 := by
    intro e0 e2 he0 he2
    have hm0 : e0 ∈ a0 :: xs0 := he0.elim (· ▸ hu0m) (· ▸ hv0m)
    have hm2 : e2 ∈ a2 :: xs2 := he2.elim (· ▸ hu2m) (· ▸ hv2m)
    have he0v0 : e0 ≤ v0 := he0.elim (fun h => h ▸ (lu0.trans uv0)) (fun h => h ▸ le_rfl)
    have he2v2 : e2 ≤ v2 := he2.elim (fun h => h ▸ (lu2.trans uv2)) (fun h => h ▸ le_rfl)
    have he0c : e0 ≤ c0 := (he0v0.trans hv0b).trans hb0c'
    have he2c : e2 ≤ c2 := (he2v2.trans hv2b).trans hb2c'
    have hX : r1Lo ≤ Nat.add (Nat.mul gU (Nat.sub c1 n)) (Nat.mul gJ (Nat.sub c2 e2)) :=
      hXr_v2.trans (by simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
    have hY : r2Lo ≤ Nat.add (Nat.mul gU (Nat.sub c0 e0)) (Nat.mul gB (Nat.sub c2 e2)) :=
      hYr_v0v2.trans (by simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]; exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega)))
    have hp0 : payN T0 e0 = s0 * e0 + k0 := he0.elim (fun h => h ▸ hlin0.1.symm) (fun h => h ▸ hlin0.2.symm)
    have hp2 : payN T2 e2 = s2 * e2 + k2 := he2.elim (fun h => h ▸ hlin2.1.symm) (fun h => h ▸ hlin2.2.symm)
    have hbase : ((Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul b0 (Nat.mul gJ (Nat.sub c0 e0)))
        (Nat.mul b3 (Nat.mul gU (Nat.sub c2 e2)))) (payNN T0 e0)) (payNN T2 e2))
        (Nat.mul b0 (Nat.mul (Nat.sub gB gJ) (Nat.sub c1 n)))) (payNN T1 n) : ℕ) : ℚ) =
        baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) e0 n e2 := by
      rw [payNN_eq, payNN_eq, payNN_eq, hp0, hp2]
      simp only [baseQ, g, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub he0c, Nat.cast_sub he2c, Nat.cast_sub (un.trans hb1c'), Nat.cast_sub hgJB']
      ring
    exact ⟨allRangeNat_sound (allListN_sound (allListN_sound hall e0 hm0) e2 hm2) n ln
      (by simp only [Nat.sub_eq, Nat.add_eq]; omega), he0c, he2c, hX, hY, hbase⟩
  have hCornerSheet : ∀ (s : ℕ), (s = r2Lo ∨ (s = r2Hi ∧ r2Hi ≤ Nat.add (Nat.mul gU (Nat.sub c0 v0)) (Nat.mul gB (Nat.sub c2 v2)))) →
      ∀ e0 e2, (e0 = u0 ∨ e0 = v0) → (e2 = u2 ∨ e2 = v2) →
      ∀ x', 0 ≤ x' → x' ≤ XqQ g n e2 - (g.r1Lo : ℚ) →
        rank lamNear muNear x' (YqQ g e0 e2 - (s : ℚ)) +
          (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n e2 - x') + (g.b2 : ℚ) * (s : ℚ) +
          baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) e0 n e2 ≤ (g.L : ℚ) := by
    intro s hs e0 e2 he0 he2 x' hx' hxu
    obtain ⟨hmr, he0c, he2c, hX, hY, hbase⟩ := hCornerMR e0 e2 he0 he2
    unfold maxRankRectLE at hmr; simp only [Bool.and_eq_true] at hmr
    have hXqQ : XqQ g n e2 = ((Nat.add (Nat.mul gU (Nat.sub c1 n)) (Nat.mul gJ (Nat.sub c2 e2)) : ℕ) : ℚ) := by
      simp only [XqQ, g, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (un.trans hb1c'), Nat.cast_sub he2c]; push_cast; ring
    have hYqQ : YqQ g e0 e2 = ((Nat.add (Nat.mul gU (Nat.sub c0 e0)) (Nat.mul gB (Nat.sub c2 e2)) : ℕ) : ℚ) := by
      simp only [YqQ, g, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub he0c, Nat.cast_sub he2c]; push_cast; ring
    rw [hXqQ] at hxu ⊢; rw [hYqQ, ← hbase]
    rcases hs with hs' | ⟨hs', hge⟩
    · rw [hs']
      have hv := evalAtYLE_sound hmr.1 hX hx' hxu
      have hYs : ((Nat.sub (Nat.add (Nat.mul gU (Nat.sub c0 e0)) (Nat.mul gB (Nat.sub c2 e2))) r2Lo : ℕ) : ℚ) =
          ((Nat.add (Nat.mul gU (Nat.sub c0 e0)) (Nat.mul gB (Nat.sub c2 e2)) : ℕ) : ℚ) - (r2Lo : ℚ) := by
        rw [Nat.sub_eq, Nat.cast_sub hY]
      rw [hYs] at hv; simp only [g, Nat.add_eq, Nat.mul_eq] at hv ⊢; push_cast at hv ⊢; linarith
    · rw [hs']
      have hYge : r2Hi ≤ Nat.add (Nat.mul gU (Nat.sub c0 e0)) (Nat.mul gB (Nat.sub c2 e2)) := by
        have he0v0 : e0 ≤ v0 := he0.elim (fun h => h ▸ (lu0.trans uv0)) (fun h => h ▸ le_rfl)
        have he2v2 : e2 ≤ v2 := he2.elim (fun h => h ▸ (lu2.trans uv2)) (fun h => h ▸ le_rfl)
        refine hge.trans ?_
        simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
      by_cases heqY : Nat.add (Nat.mul gU (Nat.sub c0 e0)) (Nat.mul gB (Nat.sub c2 e2)) = r2Hi
      · have hble : Nat.ble (Nat.add (Nat.mul gU (Nat.sub c0 e0)) (Nat.mul gB (Nat.sub c2 e2))) r2Hi = true :=
          Nat.ble_eq.mpr heqY.le
        have hlow := hmr.2; rw [hble, Bool.cond_true] at hlow
        have hlowQ := (Nat.cast_le (α := ℚ)).mpr (Nat.le_of_ble_eq_true hlow)
        have hK := rank_zero_le_near x'
        have hsub0 : ((Nat.add (Nat.mul gU (Nat.sub c0 e0)) (Nat.mul gB (Nat.sub c2 e2)) : ℕ) : ℚ) - (r2Hi : ℚ) = 0 := by
          rw [heqY]; ring
        rw [hsub0]
        rw [heqY] at hlowQ
        have hm1 : min (r1Hi : ℚ) (((Nat.add (Nat.mul gU (Nat.sub c1 n)) (Nat.mul gJ (Nat.sub c2 e2)) : ℕ) : ℚ) - x') ≤
            ((bif Nat.ble r1Hi (Nat.add (Nat.mul gU (Nat.sub c1 n)) (Nat.mul gJ (Nat.sub c2 e2))) then r1Hi
              else Nat.add (Nat.mul gU (Nat.sub c1 n)) (Nat.mul gJ (Nat.sub c2 e2)) : ℕ) : ℚ) := by
          cases hbr : Nat.ble r1Hi (Nat.add (Nat.mul gU (Nat.sub c1 n)) (Nat.mul gJ (Nat.sub c2 e2)))
          · rw [Bool.cond_false]; exact (min_le_right _ _).trans (by linarith)
          · rw [Bool.cond_true]; exact min_le_left _ _
        have hbm := mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg (α := ℚ) b1)
        simp only [g, Nat.add_eq, Nat.mul_eq] at hlowQ hbm ⊢; push_cast at hlowQ hbm ⊢; rw [K0nN_eq] at hlowQ; linarith
      · have hgt : r2Hi < Nat.add (Nat.mul gU (Nat.sub c0 e0)) (Nat.mul gB (Nat.sub c2 e2)) := by omega
        have hble : Nat.ble (Nat.add (Nat.mul gU (Nat.sub c0 e0)) (Nat.mul gB (Nat.sub c2 e2))) r2Hi = false :=
          nat_ble_eq_false.mpr hgt
        have hlow := hmr.2; rw [hble, Bool.cond_false] at hlow
        have hv := evalAtYLE_sound hlow hX hx' hxu
        have hYs : ((Nat.sub (Nat.add (Nat.mul gU (Nat.sub c0 e0)) (Nat.mul gB (Nat.sub c2 e2))) r2Hi : ℕ) : ℚ) =
            ((Nat.add (Nat.mul gU (Nat.sub c0 e0)) (Nat.mul gB (Nat.sub c2 e2)) : ℕ) : ℚ) - (r2Hi : ℚ) := by
          rw [Nat.sub_eq, Nat.cast_sub hYge]
        rw [hYs] at hv; simp only [g, Nat.add_eq, Nat.mul_eq] at hv ⊢; push_cast at hv ⊢; linarith
  -- Now combine `hHigh` (`sheet_cell_le` at `s = r2Lo`) and `hLow` (`y = 0` affine OR `s = r2Hi` sheet)!
  have hxHiQ : x ≤ XqQ g n t2 - (g.r1Lo : ℚ) := by
    have : XqQ g (n : ℕ) (t2 : ℕ) = (XqI g n t2 : ℚ) := by simp only [XqQ, XqI, g]; push_cast; ring
    rw [this]; push_cast at hxHi; exact hxHi
  have hyHiQ : y ≤ YqQ g t0 t2 - (g.r2Lo : ℚ) := by
    have : YqQ g (t0 : ℕ) (t2 : ℕ) = (YqI g t0 t2 : ℚ) := by simp only [YqQ, YqI, g]; push_cast; ring
    rw [this]; push_cast at hyHi; exact hyHi
  have hHigh := sheet_cell_le hg (s0 := (s0 : ℕ)) (k0 := (k0 : ℕ)) (s2 := (s2 : ℕ)) (k2 := (k2 : ℕ))
    (l1 := (payN T1 n : ℕ)) (n := (n : ℤ)) (s := (r2Lo : ℤ))
    (a0 := (u0 : ℤ)) (b0 := (v0 : ℤ)) (a2 := (u2 : ℤ)) (b2 := (v2 : ℤ))
    (t0 := (t0 : ℤ)) (t2 := (t2 : ℤ))
    hXr_int hnsX_int
    (by simpa only [Int.cast_natCast] using hCornerSheet r2Lo (Or.inl rfl) u0 u2 (Or.inl rfl) (Or.inl rfl))
    (by simpa only [Int.cast_natCast] using hCornerSheet r2Lo (Or.inl rfl) u0 v2 (Or.inl rfl) (Or.inr rfl))
    (by simpa only [Int.cast_natCast] using hCornerSheet r2Lo (Or.inl rfl) v0 u2 (Or.inr rfl) (Or.inl rfl))
    (by simpa only [Int.cast_natCast] using hCornerSheet r2Lo (Or.inl rfl) v0 v2 (Or.inr rfl) (Or.inr rfl))
    (by exact_mod_cast lu0) (by exact_mod_cast uv0) (by exact_mod_cast lu2) (by exact_mod_cast uv2)
    hx0' (by simpa only [Int.cast_natCast] using hxHiQ)
  push_cast at hHigh
  have hobj_lin : objQ g 0 (payN T0 t0 : ℕ) 0 (payN T2 t2 : ℕ) (payN T1 n : ℕ) t0 n t2 x y ≤
      objQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) t0 n t2 x y := by
    have hp0 : ((payN T0 t0 : ℕ) : ℚ) ≤ (s0 : ℚ) * (t0 : ℚ) + (k0 : ℚ) := by exact_mod_cast payN_le_lin T0 v0 t0
    have hp2 : ((payN T2 t2 : ℕ) : ℚ) ≤ (s2 : ℚ) * (t2 : ℚ) + (k2 : ℚ) := by exact_mod_cast payN_le_lin T2 v2 t2
    unfold objQ baseQ; push_cast; linarith
  refine hobj_lin.trans ?_
  unfold objQ
  rcases hnsY_nat with hYle | hYge
  · have hYt_le : YqQ g t0 t2 ≤ (g.r2Hi : ℚ) := by
      have : YqQ g (t0 : ℕ) (t2 : ℕ) = ((Nat.add (Nat.mul gU (Nat.sub c0 t0)) (Nat.mul gB (Nat.sub c2 t2)) : ℕ) : ℚ) := by
        simp only [YqQ, g, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (ut0.trans hb0c'), Nat.cast_sub (ut2.trans hb2c')]; push_cast; ring
      rw [this]
      have hmo : Nat.add (Nat.mul gU (Nat.sub c0 t0)) (Nat.mul gB (Nat.sub c2 t2)) ≤
          Nat.add (Nat.mul gU (Nat.sub c0 u0)) (Nat.mul gB (Nat.sub c2 u2)) := by
        simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
      show _ ≤ (r2Hi : ℚ); exact_mod_cast hmo.trans hYle
    have hminY : min (g.r2Hi : ℚ) (YqQ g t0 t2 - y) = YqQ g t0 t2 - y := min_eq_right (by linarith)
    rw [hminY]
    have cLow : ∀ e0 e2, (e0 = u0 ∨ e0 = v0) → (e2 = u2 ∨ e2 = v2) →
        (K0n : ℚ) + (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n e2) +
          (g.b2 : ℚ) * YqQ g e0 e2 + baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) e0 n e2 ≤ (g.L : ℚ) := by
      intro e0 e2 he0 he2
      obtain ⟨hmr, he0c, he2c, _, _, hbase⟩ := hCornerMR e0 e2 he0 he2
      have he0u0 : u0 ≤ e0 := he0.elim (fun h => h ▸ le_rfl) (fun h => h ▸ (lu0.trans uv0))
      have he2u2 : u2 ≤ e2 := he2.elim (fun h => h ▸ le_rfl) (fun h => h ▸ (lu2.trans uv2))
      have hmo : Nat.add (Nat.mul gU (Nat.sub c0 e0)) (Nat.mul gB (Nat.sub c2 e2)) ≤
          Nat.add (Nat.mul gU (Nat.sub c0 u0)) (Nat.mul gB (Nat.sub c2 u2)) := by
        simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
      have hYl : Nat.add (Nat.mul gU (Nat.sub c0 e0)) (Nat.mul gB (Nat.sub c2 e2)) ≤ r2Hi := hmo.trans hYle
      unfold maxRankRectLE at hmr; simp only [Bool.and_eq_true] at hmr
      have hlow := hmr.2; rw [Nat.ble_eq.mpr hYl, Bool.cond_true] at hlow
      have hlowQ := (Nat.cast_le (α := ℚ)).mpr (Nat.le_of_ble_eq_true hlow)
      have hXqQ : XqQ g n e2 = ((Nat.add (Nat.mul gU (Nat.sub c1 n)) (Nat.mul gJ (Nat.sub c2 e2)) : ℕ) : ℚ) := by
        simp only [XqQ, g, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (un.trans hb1c'), Nat.cast_sub he2c]; push_cast; ring
      have hYqQ : YqQ g e0 e2 = ((Nat.add (Nat.mul gU (Nat.sub c0 e0)) (Nat.mul gB (Nat.sub c2 e2)) : ℕ) : ℚ) := by
        simp only [YqQ, g, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub he0c, Nat.cast_sub he2c]; push_cast; ring
      rw [hXqQ, hYqQ, ← hbase]
      have hmin_eq : min (r1Hi : ℚ) ((Nat.add (Nat.mul gU (Nat.sub c1 n)) (Nat.mul gJ (Nat.sub c2 e2)) : ℕ) : ℚ) =
          ((bif Nat.ble r1Hi (Nat.add (Nat.mul gU (Nat.sub c1 n)) (Nat.mul gJ (Nat.sub c2 e2))) then r1Hi
            else Nat.add (Nat.mul gU (Nat.sub c1 n)) (Nat.mul gJ (Nat.sub c2 e2)) : ℕ) : ℚ) := by
        cases hbr : Nat.ble r1Hi (Nat.add (Nat.mul gU (Nat.sub c1 n)) (Nat.mul gJ (Nat.sub c2 e2)))
        · rw [Bool.cond_false]; apply min_eq_right; have := nat_ble_eq_false.mp hbr; exact_mod_cast this.le
        · rw [Bool.cond_true]; apply min_eq_left; exact_mod_cast Nat.le_of_ble_eq_true hbr
      change (K0n : ℚ) + ((b1 : ℤ) : ℚ) * min ((r1Hi : ℤ) : ℚ) _ + ((b2 : ℤ) : ℚ) * _ + _ ≤ ((L : ℤ) : ℚ)
      rw [Int.cast_natCast r1Hi, hmin_eq]
      simp only [Nat.add_eq, Nat.mul_eq] at hlowQ ⊢; push_cast at hlowQ ⊢
      rw [← K0nN_eq]; linarith
    have hLow : rank lamNear muNear x 0 + (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n t2 - x) +
        (g.b2 : ℚ) * YqQ g t0 t2 + baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) t0 n t2 ≤ (g.L : ℚ) := by
      have hK := rank_zero_le_near x
      have hbm := mul_le_mul_of_nonneg_left (min_le_min (a := (g.r1Hi : ℚ)) le_rfl (by linarith : XqQ g n t2 - x ≤ XqQ g n t2)) (show (0 : ℚ) ≤ (g.b1 : ℚ) by simp only [g]; positivity)
      have c00 := cLow u0 u2 (Or.inl rfl) (Or.inl rfl)
      have c02 := cLow u0 v2 (Or.inl rfl) (Or.inr rfl)
      have c20 := cLow v0 u2 (Or.inr rfl) (Or.inl rfl)
      have c22 := cLow v0 v2 (Or.inr rfl) (Or.inr rfl)
      suffices haff : (K0n : ℚ) + (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n t2) +
          (g.b2 : ℚ) * YqQ g t0 t2 + baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) t0 n t2 ≤ (g.L : ℚ) by
        linarith
      have hXq_nat : ∀ w : ℕ, XqQ g (n : ℕ) (w : ℕ) = (XqI g n w : ℚ) := fun w => by simp only [XqQ, XqI, g]; push_cast; ring
      rcases hnsX_int with hXle | hXge
      · have hXmono : ∀ {u v : ℤ}, u ≤ v → XqI g n v ≤ XqI g n u := fun huv => by simp only [XqI]; have := hg.gJ; nlinarith
        have hmw : ∀ {w : ℕ}, u2 ≤ w → min (g.r1Hi : ℚ) (XqQ g n w) = XqQ g n w := fun {w} hw => by
          apply min_eq_right; rw [hXq_nat w]; exact_mod_cast (hXmono (by exact_mod_cast hw)).trans hXle
        rw [hmw le_rfl] at c00 c20; rw [hmw (lu2.trans uv2)] at c02 c22; rw [hmw lu2]
        have side : ∀ e0 : ℚ,
            (K0n : ℚ) + (g.b1 : ℚ) * XqQ g n u2 + (g.b2 : ℚ) * YqQ g e0 u2 + baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) e0 n u2 ≤ (g.L : ℚ) →
            (K0n : ℚ) + (g.b1 : ℚ) * XqQ g n v2 + (g.b2 : ℚ) * YqQ g e0 v2 + baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) e0 n v2 ≤ (g.L : ℚ) →
            (K0n : ℚ) + (g.b1 : ℚ) * XqQ g n t2 + (g.b2 : ℚ) * YqQ g e0 t2 + baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) e0 n t2 ≤ (g.L : ℚ) :=
          fun e0 ha hb => quad_le_seg
            (f := fun w => (K0n : ℚ) + (g.b1 : ℚ) * XqQ g n w + (g.b2 : ℚ) * YqQ g e0 w + baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) e0 n w)
            (A := 0) le_rfl (by intro w; simp only [XqQ, YqQ, baseQ]; ring) (by exact_mod_cast lu2) (by exact_mod_cast uv2) ha hb
        exact quad_le_seg
          (f := fun w => (K0n : ℚ) + (g.b1 : ℚ) * XqQ g n t2 + (g.b2 : ℚ) * YqQ g w t2 + baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) w n t2)
          (A := 0) le_rfl (by intro w; simp only [XqQ, YqQ, baseQ]; ring) (by exact_mod_cast lu0) (by exact_mod_cast uv0) (side u0 c00 c02) (side v0 c20 c22)
      · have hXmono : ∀ {u v : ℤ}, u ≤ v → XqI g n v ≤ XqI g n u := fun huv => by simp only [XqI]; have := hg.gJ; nlinarith
        have hmw : ∀ {w : ℕ}, w ≤ v2 → min (g.r1Hi : ℚ) (XqQ g n w) = (g.r1Hi : ℚ) := fun {w} hw => by
          apply min_eq_left; rw [hXq_nat w]; exact_mod_cast hXge.trans (hXmono (by exact_mod_cast hw))
        rw [hmw (lu2.trans uv2)] at c00 c20; rw [hmw le_rfl] at c02 c22; rw [hmw uv2]
        have side : ∀ e0 : ℚ,
            (K0n : ℚ) + (g.b1 : ℚ) * (g.r1Hi : ℚ) + (g.b2 : ℚ) * YqQ g e0 u2 + baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) e0 n u2 ≤ (g.L : ℚ) →
            (K0n : ℚ) + (g.b1 : ℚ) * (g.r1Hi : ℚ) + (g.b2 : ℚ) * YqQ g e0 v2 + baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) e0 n v2 ≤ (g.L : ℚ) →
            (K0n : ℚ) + (g.b1 : ℚ) * (g.r1Hi : ℚ) + (g.b2 : ℚ) * YqQ g e0 t2 + baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) e0 n t2 ≤ (g.L : ℚ) :=
          fun e0 ha hb => quad_le_seg
            (f := fun w => (K0n : ℚ) + (g.b1 : ℚ) * (g.r1Hi : ℚ) + (g.b2 : ℚ) * YqQ g e0 w + baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) e0 n w)
            (A := 0) le_rfl (by intro w; simp only [YqQ, baseQ]; ring) (by exact_mod_cast lu2) (by exact_mod_cast uv2) ha hb
        exact quad_le_seg
          (f := fun w => (K0n : ℚ) + (g.b1 : ℚ) * (g.r1Hi : ℚ) + (g.b2 : ℚ) * YqQ g w t2 + baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) w n t2)
          (A := 0) le_rfl (by intro w; simp only [YqQ, baseQ]; ring) (by exact_mod_cast lu0) (by exact_mod_cast uv0) (side u0 c00 c02) (side v0 c20 c22)
    exact quad_le_seg
      (f := fun t => rank lamNear muNear x t + (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n t2 - x) +
        (g.b2 : ℚ) * (YqQ g t0 t2 - t) + baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) t0 n t2)
      (A := 1) zero_le_one (by intro t; unfold rank; ring)
      hy0' hyHiQ (by rw [sub_zero]; exact hLow)
      (by have heq : YqQ g t0 t2 - (YqQ g t0 t2 - (g.r2Lo : ℚ)) = (r2Lo : ℚ) := by simp only [g]; push_cast; ring
          have hHi2 : rank lamNear muNear x (YqQ g t0 t2 - (g.r2Lo : ℚ)) + (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n t2 - x) +
              (g.b2 : ℚ) * (r2Lo : ℚ) + baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) t0 n t2 ≤ (g.L : ℚ) := by
            simpa only [g, Int.cast_natCast] using hHigh
          rw [heq]; exact hHi2)
  · have hLowSheet := sheet_cell_le hg (s0 := (s0 : ℕ)) (k0 := (k0 : ℕ)) (s2 := (s2 : ℕ)) (k2 := (k2 : ℕ))
      (l1 := (payN T1 n : ℕ)) (n := (n : ℤ)) (s := (r2Hi : ℤ))
      (a0 := (u0 : ℤ)) (b0 := (v0 : ℤ)) (a2 := (u2 : ℤ)) (b2 := (v2 : ℤ))
      (t0 := (t0 : ℤ)) (t2 := (t2 : ℤ))
      hXr_int hnsX_int
      (by simpa only [Int.cast_natCast] using hCornerSheet r2Hi (Or.inr ⟨rfl, hYge⟩) u0 u2 (Or.inl rfl) (Or.inl rfl))
      (by simpa only [Int.cast_natCast] using hCornerSheet r2Hi (Or.inr ⟨rfl, hYge⟩) u0 v2 (Or.inl rfl) (Or.inr rfl))
      (by simpa only [Int.cast_natCast] using hCornerSheet r2Hi (Or.inr ⟨rfl, hYge⟩) v0 u2 (Or.inr rfl) (Or.inl rfl))
      (by simpa only [Int.cast_natCast] using hCornerSheet r2Hi (Or.inr ⟨rfl, hYge⟩) v0 v2 (Or.inr rfl) (Or.inr rfl))
      (by exact_mod_cast lu0) (by exact_mod_cast uv0) (by exact_mod_cast lu2) (by exact_mod_cast uv2)
      hx0' (by simpa only [Int.cast_natCast] using hxHiQ)
    push_cast at hLowSheet
    have hLow2 : rank lamNear muNear x (YqQ g t0 t2 - (g.r2Hi : ℚ)) + (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n t2 - x) +
        (g.b2 : ℚ) * (g.r2Hi : ℚ) + baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) t0 n t2 ≤ (g.L : ℚ) := by
      simpa only [g, Int.cast_natCast] using hLowSheet
    have hHi2 : rank lamNear muNear x (YqQ g t0 t2 - (g.r2Lo : ℚ)) + (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n t2 - x) +
        (g.b2 : ℚ) * (g.r2Lo : ℚ) + baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) t0 n t2 ≤ (g.L : ℚ) := by
      simpa only [g, Int.cast_natCast] using hHigh
    by_cases hyMid : YqQ g t0 t2 - (g.r2Hi : ℚ) ≤ y
    · have hminY : min (g.r2Hi : ℚ) (YqQ g t0 t2 - y) = YqQ g t0 t2 - y := min_eq_right (by linarith)
      rw [hminY]
      exact quad_le_seg
        (f := fun t => rank lamNear muNear x t + (g.b1 : ℚ) * min (g.r1Hi : ℚ) (XqQ g n t2 - x) +
          (g.b2 : ℚ) * (YqQ g t0 t2 - t) + baseQ g (s0 : ℕ) (k0 : ℕ) (s2 : ℕ) (k2 : ℕ) (payN T1 n : ℕ) t0 n t2)
        (A := 1) zero_le_one (by intro t; unfold rank; ring)
        hyMid hyHiQ
        (by have heq : YqQ g t0 t2 - (YqQ g t0 t2 - (g.r2Hi : ℚ)) = (g.r2Hi : ℚ) := by ring
            rw [heq]; exact hLow2)
        (by have heq : YqQ g t0 t2 - (YqQ g t0 t2 - (g.r2Lo : ℚ)) = (g.r2Lo : ℚ) := by ring
            rw [heq]; exact hHi2)
    · push Not at hyMid
      have hminY : min (g.r2Hi : ℚ) (YqQ g t0 t2 - y) = (g.r2Hi : ℚ) := min_eq_left (by linarith)
      rw [hminY]
      have hmono := rank_mono_y hx0' hy0' hyMid.le
      linarith only [hmono, hLow2]

end Koala6978.SuperstrikeRect
