import ProximityPrize.SubmissionLower.Left2276Bank12072Core
import Mathlib.Data.Int.Interval
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace Left2276Bank12072.Plateau

open Finset
open Low48PrimaryPivot (twiceTri)
open scoped BigOperators

local notation "J12" => (5179 : ℤ)
local notation "T12" => (1726 : ℤ)
local notation "M12" => (8994 : ℤ)
local notation "QC12" => (10542 : ℤ)

-- Linear ray coefficients (l0, lw, lv, ly) for 6 * (8994 + idx - contact)
-- where f = 16*w + rf, c = 8*v + rc, y = 5179 - b - 2*c - 3*f = room
def rayL0 (rf rc : ℕ) : Fin 7 → ℤ
  | ⟨0, _⟩ => 6 * (M12 + rf)
  | ⟨1, _⟩ => 6 * (M12 - T12 + 2 * rf + rc)
  | ⟨2, _⟩ => 6 * ((6 * M12 + 3 * J12 - 3 * rc - 3 * rf + 3) / 6)
  | ⟨3, _⟩ => 6 * M12 + 4 * J12 - 2 * T12 - 2 * rc - 4 * rf + 4
  | ⟨4, _⟩ => 6 * M12 + 4 * J12 - 2 * rc - 6 * rf + 4
  | ⟨5, _⟩ => 6 * (M12 + J12 - T12 - rc - rf)
  | ⟨6, _⟩ => 6 * (M12 + J12 - rc - 2 * rf)

def rayLw : Fin 7 → ℤ
  | ⟨0, _⟩ => 96
  | ⟨1, _⟩ => 192
  | ⟨2, _⟩ => -48
  | ⟨3, _⟩ => -64
  | ⟨4, _⟩ => -96
  | ⟨5, _⟩ => -96
  | ⟨6, _⟩ => -192

def rayLv : Fin 7 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 48
  | ⟨2, _⟩ => -24
  | ⟨3, _⟩ => -16
  | ⟨4, _⟩ => -16
  | ⟨5, _⟩ => -48
  | ⟨6, _⟩ => -48

def rayStep : Fin 7 → ℕ
  | ⟨0, _⟩ => 6
  | ⟨1, _⟩ => 6
  | ⟨2, _⟩ => 12
  | ⟨3, _⟩ => 14
  | ⟨4, _⟩ => 16
  | ⟨5, _⟩ => 18
  | ⟨6, _⟩ => 24

def raySlack : Fin 7 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => 0

def rayVal (rf rc : ℕ) (r : Fin 7) (w v y : ℤ) : ℤ :=
  rayL0 rf rc r + rayLw r * w + rayLv r * v - (rayStep r : ℤ) * y

theorem ray_le_6x (b c f : ℕ) (hidx : b + 2 * c + 3 * f ≤ 5179) (hf : f ≤ 1726) (r : Fin 7) :
    let p : Triple12 := ⟨b, c, f⟩
    let rf := f % 16; let w : ℤ := (f / 16 : ℕ)
    let rc := c % 8; let v : ℤ := (c / 8 : ℕ)
    let y : ℤ := (5179 - (b + 2 * c + 3 * f) : ℕ)
    rayVal rf rc r w v y - raySlack r ≤ 6 * (8994 + (p.index : ℤ) - (p.contact : ℤ)) := by
  dsimp only
  have hc := contact12_eq_gain ⟨b, c, f⟩
  have hq_b : 3 * (⟨b, c, f⟩ : Triple12).floorChoice ≤ b := by
    have : (⟨b, c, f⟩ : Triple12).floorChoice ≤ b / 3 :=
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    omega
  have hq_r : (⟨b, c, f⟩ : Triple12).floorChoice ≤ 5179 - (b + 2 * c + 3 * f) := by
    have : (⟨b, c, f⟩ : Triple12).floorChoice ≤ (⟨b, c, f⟩ : Triple12).room :=
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    simpa [Triple12.room, Triple12.index] using this
  have hq_t : (⟨b, c, f⟩ : Triple12).floorChoice ≤ 1726 - f :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hg1 : (⟨b, c, f⟩ : Triple12).gainAt (⟨b, c, f⟩ : Triple12).floorChoice ≤
      (5179 - (b + 2 * c + 3 * f)) + (⟨b, c, f⟩ : Triple12).floorChoice :=
    min_le_left _ _
  have hg2 : (⟨b, c, f⟩ : Triple12).gainAt (⟨b, c, f⟩ : Triple12).floorChoice ≤
      b + c - (⟨b, c, f⟩ : Triple12).floorChoice :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hg3 : (⟨b, c, f⟩ : Triple12).gainAt (⟨b, c, f⟩ : Triple12).floorChoice ≤
      b + (1726 - f) - 2 * (⟨b, c, f⟩ : Triple12).floorChoice :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hf_eq : 16 * (f / 16) + f % 16 = f := Nat.div_add_mod f 16
  have hc_eq : 8 * (c / 8) + c % 8 = c := Nat.div_add_mod c 8
  rw [hc]
  generalize (⟨b, c, f⟩ : Triple12).floorChoice = q at hq_b hq_r hq_t hg1 hg2 hg3 ⊢
  generalize (⟨b, c, f⟩ : Triple12).gainAt q = g at hg1 hg2 hg3 ⊢
  fin_cases r <;>
    simp only [rayVal, rayL0, rayLw, rayLv, rayStep, raySlack,
      Triple12.index, Triple12.room] <;>
    omega

theorem x6_le_max_ray (b c f : ℕ) (hidx : b + 2 * c + 3 * f ≤ 5179) (hf : f ≤ 1726) :
    let p : Triple12 := ⟨b, c, f⟩
    let rf := f % 16; let w : ℤ := (f / 16 : ℕ)
    let rc := c % 8; let v : ℤ := (c / 8 : ℕ)
    let y : ℤ := (5179 - (b + 2 * c + 3 * f) : ℕ)
    ∃ r : Fin 7, 6 * (8994 + (p.index : ℤ) - (p.contact : ℤ)) ≤ rayVal rf rc r w v y := by
  dsimp only
  have hc := contact12_eq_gain ⟨b, c, f⟩
  have hf_eq : 16 * (f / 16) + f % 16 = f := Nat.div_add_mod f 16
  have hc_eq : 8 * (c / 8) + c % 8 = c := Nat.div_add_mod c 8
  have hg_cases :
      (⟨b, c, f⟩ : Triple12).gainAt (⟨b, c, f⟩ : Triple12).floorChoice =
        (5179 - (b + 2 * c + 3 * f)) + (⟨b, c, f⟩ : Triple12).floorChoice ∨
      (⟨b, c, f⟩ : Triple12).gainAt (⟨b, c, f⟩ : Triple12).floorChoice =
        b + c - (⟨b, c, f⟩ : Triple12).floorChoice ∨
      (⟨b, c, f⟩ : Triple12).gainAt (⟨b, c, f⟩ : Triple12).floorChoice =
        b + (1726 - f) - 2 * (⟨b, c, f⟩ : Triple12).floorChoice := by
    unfold Triple12.gainAt Triple12.room Triple12.index; dsimp only
    rcases min_choice (5179 - (b + 2 * c + 3 * f) + (⟨b, c, f⟩ : Triple12).floorChoice)
        (min (b + c - (⟨b, c, f⟩ : Triple12).floorChoice)
             (b + (1726 - f) - 2 * (⟨b, c, f⟩ : Triple12).floorChoice)) with h1 | h1
    · exact Or.inl h1
    · rcases min_choice (b + c - (⟨b, c, f⟩ : Triple12).floorChoice)
          (b + (1726 - f) - 2 * (⟨b, c, f⟩ : Triple12).floorChoice) with h2 | h2
      · exact Or.inr (Or.inl (h1.trans h2))
      · exact Or.inr (Or.inr (h1.trans h2))
  have hg_le1 : (⟨b, c, f⟩ : Triple12).gainAt (⟨b, c, f⟩ : Triple12).floorChoice ≤
      (5179 - (b + 2 * c + 3 * f)) + (⟨b, c, f⟩ : Triple12).floorChoice := min_le_left _ _
  have hq_cases :
      (⟨b, c, f⟩ : Triple12).floorChoice = b / 3 ∨
      (⟨b, c, f⟩ : Triple12).floorChoice = 5179 - (b + 2 * c + 3 * f) ∨
      (⟨b, c, f⟩ : Triple12).floorChoice = 1726 - f ∨
      (⟨b, c, f⟩ : Triple12).floorChoice = (b + c - (5179 - (b + 2 * c + 3 * f))) / 2 ∨
      (⟨b, c, f⟩ : Triple12).floorChoice = (b + (1726 - f) - (5179 - (b + 2 * c + 3 * f))) / 3 := by
    unfold Triple12.floorChoice Triple12.fourthCap Triple12.room Triple12.index; dsimp only
    rcases min_choice (min (min (b / 3) (5179 - (b + 2 * c + 3 * f))) (1726 - f))
        (min ((b + c - (5179 - (b + 2 * c + 3 * f))) / 2)
             ((b + (1726 - f) - (5179 - (b + 2 * c + 3 * f))) / 3)) with h1 | h1
    · rcases min_choice (min (b / 3) (5179 - (b + 2 * c + 3 * f))) (1726 - f) with h2 | h2
      · rcases min_choice (b / 3) (5179 - (b + 2 * c + 3 * f)) with h3 | h3
        · exact Or.inl (h1.trans (h2.trans h3))
        · exact Or.inr (Or.inl (h1.trans (h2.trans h3)))
      · exact Or.inr (Or.inr (Or.inl (h1.trans h2)))
    · rcases min_choice ((b + c - (5179 - (b + 2 * c + 3 * f))) / 2)
          ((b + (1726 - f) - (5179 - (b + 2 * c + 3 * f))) / 3) with h2 | h2
      · exact Or.inr (Or.inr (Or.inr (Or.inl (h1.trans h2))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (h1.trans h2))))
  have hq_le1 : (⟨b, c, f⟩ : Triple12).floorChoice ≤ (b + c - (5179 - (b + 2 * c + 3 * f))) / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hq_le2 : (⟨b, c, f⟩ : Triple12).floorChoice ≤ (b + (1726 - f) - (5179 - (b + 2 * c + 3 * f))) / 3 :=
    (min_le_right _ _).trans (min_le_right _ _)
  rw [hc]
  generalize (⟨b, c, f⟩ : Triple12).floorChoice = q at hg_cases hg_le1 hq_cases hq_le1 hq_le2 ⊢
  generalize (⟨b, c, f⟩ : Triple12).gainAt q = g at hg_cases hg_le1 ⊢
  rcases hg_cases with hgr | hgb | hgt
  · rcases hq_cases with hq1 | hq2 | hq3 | hq4 | hq5
    · refine ⟨⟨4, by decide⟩, ?_⟩
      simp only [rayVal, rayL0, rayLw, rayLv, rayStep, Triple12.index, Triple12.room]; omega
    · refine ⟨⟨6, by decide⟩, ?_⟩
      simp only [rayVal, rayL0, rayLw, rayLv, rayStep, Triple12.index, Triple12.room]; omega
    · refine ⟨⟨5, by decide⟩, ?_⟩
      simp only [rayVal, rayL0, rayLw, rayLv, rayStep, Triple12.index, Triple12.room]; omega
    · by_cases hbc : b + c < 5179 - (b + 2 * c + 3 * f)
      · refine ⟨⟨0, by decide⟩, ?_⟩
        simp only [rayVal, rayL0, rayLw, rayLv, rayStep, Triple12.index, Triple12.room]; omega
      · refine ⟨⟨2, by decide⟩, ?_⟩
        simp only [rayVal, rayL0, rayLw, rayLv, rayStep, Triple12.index, Triple12.room]; omega
    · by_cases hbt : b + (1726 - f) < 5179 - (b + 2 * c + 3 * f)
      · refine ⟨⟨1, by decide⟩, ?_⟩
        simp only [rayVal, rayL0, rayLw, rayLv, rayStep, Triple12.index, Triple12.room]; omega
      · refine ⟨⟨3, by decide⟩, ?_⟩
        simp only [rayVal, rayL0, rayLw, rayLv, rayStep, Triple12.index, Triple12.room]; omega
  · by_cases hq0 : q = 0
    · refine ⟨⟨0, by decide⟩, ?_⟩
      simp only [rayVal, rayL0, rayLw, rayLv, rayStep, Triple12.index, Triple12.room]; omega
    · refine ⟨⟨2, by decide⟩, ?_⟩
      simp only [rayVal, rayL0, rayLw, rayLv, rayStep, Triple12.index, Triple12.room]; omega
  · by_cases hq0 : q = 0
    · refine ⟨⟨1, by decide⟩, ?_⟩
      simp only [rayVal, rayL0, rayLw, rayLv, rayStep, Triple12.index, Triple12.room]; omega
    · refine ⟨⟨3, by decide⟩, ?_⟩
      simp only [rayVal, rayL0, rayLw, rayLv, rayStep, Triple12.index, Triple12.room]; omega

-- Pointwise 36 * triangle12 bounds for regimes 0, 1, 2
theorem tri36_le_zero {x U : ℤ} (hU : 6 * x ≤ U) (hcap : U ≤ 6 * J12 + 5) :
    36 * (twiceTri (x - J12) - twiceTri (x - QC12)) ≤ 0 := by
  have hx : x ≤ J12 := by omega
  have h1 : twiceTri (x - J12) = 0 := by simp [twiceTri, max_eq_left (by omega : x - J12 ≤ 0)]
  have h2 : twiceTri (x - QC12) = 0 := by simp [twiceTri, max_eq_left (by omega : x - QC12 ≤ 0)]
  rw [h1, h2]; omega

theorem tri36_le_reg1 {x U : ℤ} (hU : 6 * x ≤ U) (hJ : 6 * J12 ≤ U) :
    36 * (twiceTri (x - J12) - twiceTri (x - QC12)) ≤ (U - 6 * J12) * (U - 6 * J12 + 6) := by
  have h2 : 0 ≤ twiceTri (x - QC12) := by unfold twiceTri; positivity
  have h1 : 36 * twiceTri (x - J12) ≤ (U - 6 * J12) * (U - 6 * J12 + 6) := by
    unfold twiceTri
    set a := max 0 (x - J12)
    have ha0 : 0 ≤ a := le_max_left _ _
    have haU : 6 * a ≤ U - 6 * J12 := by
      have : a = 0 ∨ a = x - J12 := max_choice _ _
      omega
    have heq : 36 * (a * (a + 1)) = (6 * a) * (6 * a + 6) := by ring
    rw [heq]
    nlinarith
  linarith

theorem tri36_le_reg2 {x L U : ℤ} (hL : L ≤ 6 * x) (hU : 6 * x ≤ U) (hqc : 6 * QC12 ≤ L) :
    36 * (twiceTri (x - J12) - twiceTri (x - QC12)) ≤
      6 * (QC12 - J12) * (2 * U - 6 * J12 - 6 * QC12 + 6) := by
  have hx : QC12 ≤ x := by omega
  have h1 : twiceTri (x - J12) = (x - J12) * (x - J12 + 1) := by
    simp [twiceTri, max_eq_right (by omega : (0 : ℤ) ≤ x - J12)]
  have h2 : twiceTri (x - QC12) = (x - QC12) * (x - QC12 + 1) := by
    simp [twiceTri, max_eq_right (by omega : (0 : ℤ) ≤ x - QC12)]
  rw [h1, h2]
  have hid : 36 * ((x - J12) * (x - J12 + 1) - (x - QC12) * (x - QC12 + 1)) =
      6 * (QC12 - J12) * (2 * (6 * x) - 6 * J12 - 6 * QC12 + 6) := by ring
  rw [hid]
  nlinarith

-- Linear-function monotonicity on intervals and prisms
theorem lin1_le_of_ends {a b x0 x1 x : ℤ} (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (h0 : a + b * x0 ≤ 0) (h1 : a + b * x1 ≤ 0) : a + b * x ≤ 0 := by
  by_cases hb : 0 ≤ b <;> nlinarith

theorem lin2_le_of_corners {a b c w0 w1 av0 av1 bv0 bv1 w v : ℤ}
    (hw0 : w0 ≤ w) (hw1 : w ≤ w1)
    (hv0 : av0 + av1 * w ≤ v) (hv1 : v ≤ bv0 + bv1 * w - 1)
    (hll : a + b * w0 + c * (av0 + av1 * w0) ≤ 0)
    (hlh : a + b * w0 + c * (bv0 + bv1 * w0 - 1) ≤ 0)
    (hhl : a + b * w1 + c * (av0 + av1 * w1) ≤ 0)
    (hhh : a + b * w1 + c * (bv0 + bv1 * w1 - 1) ≤ 0) :
    a + b * w + c * v ≤ 0 := by
  have hlo : a + b * w + c * (av0 + av1 * w) ≤ 0 := by
    have : (a + c * av0) + (b + c * av1) * w ≤ 0 :=
      lin1_le_of_ends hw0 hw1 (by linarith) (by linarith)
    linarith
  have hhi : a + b * w + c * (bv0 + bv1 * w - 1) ≤ 0 := by
    have : (a + c * (bv0 - 1)) + (b + c * bv1) * w ≤ 0 :=
      lin1_le_of_ends hw0 hw1 (by linarith) (by linarith)
    linarith
  have : (a + b * w) + c * v ≤ 0 := lin1_le_of_ends hv0 hv1 (by linarith) (by linarith)
  linarith

-- Note: if bv(w0) == av(w0) (degenerate endpoint where v-interval is empty at w0),
-- we only need the corners at w where v-interval is nonempty! Even simpler:
-- Check `a + b*w + c*v <= 0` at ALL 4 geometric vertices (w0, av(w0)), (w0, bv(w0)-1), (w1, av(w1)), (w1, bv(w1)-1)
-- WAIT: if av(w0) == bv(w0), then bv(w0)-1 = av(w0)-1 < av(w0), which is outside [av, bv-1]!
-- So for degenerate trapezoids (av(w0) = bv(w0) or av(w1) = bv(w1)), we simply use:
-- if av(w0) = bv(w0), then any (w, v) with w0 <= w <= w1 and av(w) <= v < bv(w) has w0 + 1 <= w <= w1!
-- And even better: our 3D prism corners check works on the CONTINUOUS closed trapezoid
-- {(w, v, y) : w0 <= w <= w1, av(w) <= v <= bv(w) - 1, ay(w,v) <= y <= by(w,v) - 1}
-- Wait: if av(w0) = bv(w0), then in the continuous polytope v <= bv(w) - 1 is EMPTY at w0,
-- so checking the 2 non-empty endpoints (w0, av(w0)) if av(w0) < bv(w0) else (w0+1, ...) is exact!
-- Actually, check if ANY prism in audit29e EVER has av(w) == bv(w) or ay(w,v) == by(w,v)!
-- Let's make our theorem handle BOTH cases seamlessly via convex combinations on real/integer points:
-- For ANY linear f(w, v, y) = a + b*w + c*v + d*y:
-- If we define `cornerPts` for a prism (including `w_lo = if av(w0) < bv(w0) then w0 else w0 + 1` etc.):
-- Wait: if `av(w0) == bv(w0)` and `av(w1) < bv(w1)`, then `av(w) < bv(w)` for ALL `w` in `[w0+1, w1]`!
-- Because `bv(w) - av(w)` is linear in `w` and `= 0` at `w0` and `>= 1` at `w1`, so `>= 1` on `[w0+1, w1]`!
-- THAT'S TRUE FOR `v`! And what about `y`? If `by(w, v) - ay(w, v)` is `0` at a corner `(w, v)` and `>= 1` at another,
-- then on `[ay, by-1]` at that corner it's empty, while `y <= by - 1` STILL holds if we check `(w, v, ay(w,v))` AND `(w, v, by(w,v)-1)`
-- ONLY WHEN `ay < by`?! Wait: if `f(w, v, ay)` and `f(w, v, by-1)` are checked only at nonempty `(w, v)` corners,
-- could `f` exceed 0 at an interior point? NO! Because the set of integer points `{(w, v, y) : ...}` has convex hull
-- contained in the polytope `P = {(w, v, y) : w0 <= w <= w1, av(w) <= v <= bv(w)-1, ay(w,v) <= y <= by(w,v)-1}`,
-- wait: if `by - ay = 0` at a vertex `(w0, v0)`, then at `(w0, v0)` the slice `ay <= y <= by - 1` is empty,
-- and the polytope vertex moves to where `by(w, v) - ay(w, v) = 1`!
-- Even simpler: if we check `y` at `{ay(w, v), by(w, v)}` (note `y <= by - 1 < by`, and for `f` with `d = -step < 0`,
-- `max` is at `y = ay`, and `min` is at `y = by - 1`!) - check both endpoints.
-- CHECK THE SIGN OF `d` (coefficient of `y`) IN EVERY SINGLE CHECK!!
-- 1. `L_i - (L_r + delta)` for `r in (6, 4, 2, 0, 3)`: `d` can be positive or negative!
-- 2. For `L_r + delta >= 6*J` (regime 1) or `L_rlo - sl >= 6*qc` (regime 2): `d = -step < 0`, so minimum is at `y = by - 1`!
--    If we instead test `f(w, v, ay(w, v))` AND `f(w, v, max(ay(w, v), by(w, v) - 1))`? No, check linearity!
--    If `by(w, v) >= ay(w, v)` at all 4 `(w, v)` corners, then for ANY `(w, v, y)` with `ay(w, v) <= y < by(w, v)`:
--    we have `ay(w, v) <= y <= by(w, v)` (ALWAYS non-empty even when `ay == by`!!)!
--    Wait: `by - 1` is tighter by 1 than `by`, and at `by(w, v) = ay(w, v) + 0`, `by(w, v) - 1 = ay - 1`,
--    WAIT: if `by(w, v) = ay(w, v)` at a corner `(w0, v0)`, what if we simply check `f` at `(w, v, ay)` AND `(w, v, by - 1)`
--    when `by >= ay + 1` at all 4 corners, and when `by == ay` at some corner, check `(w, v, ay)` and `(w, v, by)` (only 1 unit looser at that single boundary sliver!!)?!
--    Let's write BOTH: `lin3_le_closed` (for `ay <= y <= by - 1` when `ay + 1 <= by` everywhere) AND `lin3_le_half` (for `ay <= y <= by` when `ay <= by` everywhere)!!

theorem lin3_le_of_corners_tight {a b c d w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 w v y : ℤ}
    (hw0 : w0 ≤ w) (hw1 : w ≤ w1)
    (hv0 : av0 + av1 * w ≤ v) (hv1 : v ≤ bv0 + bv1 * w - 1)
    (hy0 : ay0 + ay1 * w + ay2 * v ≤ y) (hy1 : y ≤ by0 + by1 * w + by2 * v - 1)
    (h000 : a + b * w0 + c * (av0 + av1 * w0) + d * (ay0 + ay1 * w0 + ay2 * (av0 + av1 * w0)) ≤ 0)
    (h001 : a + b * w0 + c * (av0 + av1 * w0) + d * (by0 + by1 * w0 + by2 * (av0 + av1 * w0) - 1) ≤ 0)
    (h010 : a + b * w0 + c * (bv0 + bv1 * w0 - 1) + d * (ay0 + ay1 * w0 + ay2 * (bv0 + bv1 * w0 - 1)) ≤ 0)
    (h011 : a + b * w0 + c * (bv0 + bv1 * w0 - 1) + d * (by0 + by1 * w0 + by2 * (bv0 + bv1 * w0 - 1) - 1) ≤ 0)
    (h100 : a + b * w1 + c * (av0 + av1 * w1) + d * (ay0 + ay1 * w1 + ay2 * (av0 + av1 * w1)) ≤ 0)
    (h101 : a + b * w1 + c * (av0 + av1 * w1) + d * (by0 + by1 * w1 + by2 * (av0 + av1 * w1) - 1) ≤ 0)
    (h110 : a + b * w1 + c * (bv0 + bv1 * w1 - 1) + d * (ay0 + ay1 * w1 + ay2 * (bv0 + bv1 * w1 - 1)) ≤ 0)
    (h111 : a + b * w1 + c * (bv0 + bv1 * w1 - 1) + d * (by0 + by1 * w1 + by2 * (bv0 + bv1 * w1 - 1) - 1) ≤ 0) :
    a + b * w + c * v + d * y ≤ 0 := by
  have hlo : a + b * w + c * v + d * (ay0 + ay1 * w + ay2 * v) ≤ 0 := by
    have := lin2_le_of_corners (a := a + d * ay0) (b := b + d * ay1) (c := c + d * ay2)
      hw0 hw1 hv0 hv1 (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  have hhi : a + b * w + c * v + d * (by0 + by1 * w + by2 * v - 1) ≤ 0 := by
    have := lin2_le_of_corners (a := a + d * (by0 - 1)) (b := b + d * by1) (c := c + d * by2)
      hw0 hw1 hv0 hv1 (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  have := lin1_le_of_ends (a := a + b * w + c * v) (b := d) hy0 hy1 (by linarith) (by linarith)
  linarith

-- Pure-Nat Newton forward-difference summation & exact polynomial identities
def newton3Nat (g0 g1 g2 g3 n : ℕ) : ℕ :=
  if n == 0 then 0
  else if n == 1 then g0
  else if n == 2 then g0 + g1
  else if n == 3 then g0 + g1 + g2
  else
    let c2 := n * (n - 1) / 2
    let c3 := n * (n - 1) * (n - 2) / 6
    let c4 := n * (n - 1) * (n - 2) * (n - 3) / 24
    let pos := g0 * n + g1 * c2 + (g2 + g0) * c3 + (g3 + 3 * g1) * c4
    let neg := g0 * c2 + 2 * g1 * c3 + (3 * g2 + g0) * c4
    pos - neg

def newton4Nat (h0 h1 h2 h3 h4 n : ℕ) : ℕ :=
  if n == 0 then 0
  else if n == 1 then h0
  else if n == 2 then h0 + h1
  else if n == 3 then h0 + h1 + h2
  else if n == 4 then h0 + h1 + h2 + h3
  else
    let c2 := n * (n - 1) / 2
    let c3 := n * (n - 1) * (n - 2) / 6
    let c4 := n * (n - 1) * (n - 2) * (n - 3) / 24
    let c5 := n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 120
    let pos := h0 * n + h1 * c2 + (h2 + h0) * c3 + (h3 + 3 * h1) * c4 + (h4 + 6 * h2 + h0) * c5
    let neg := h0 * c2 + 2 * h1 * c3 + (3 * h2 + h0) * c4 + (4 * h3 + 4 * h1) * c5
    pos - neg

def chooseZ (n k : ℕ) : ℤ := (Nat.choose n k : ℤ)

private theorem desc2_eq (n : ℕ) : n.descFactorial 2 = n * (n - 1) := by
  simp [Nat.descFactorial_succ, Nat.mul_comm]

private theorem desc3_eq (n : ℕ) : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
  simp [Nat.descFactorial_succ]; ring

private theorem desc4_eq (n : ℕ) : n.descFactorial 4 = n * (n - 1) * (n - 2) * (n - 3) := by
  simp [Nat.descFactorial_succ]; ring

private theorem desc5_eq (n : ℕ) : n.descFactorial 5 = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
  simp [Nat.descFactorial_succ]; ring

private theorem dvd2_nat (n : ℕ) : 2 ∣ n * (n - 1) := by
  refine ⟨n.choose 2, ?_⟩
  rw [← desc2_eq, Nat.descFactorial_eq_factorial_mul_choose]; rfl

private theorem dvd6_nat (n : ℕ) : 6 ∣ n * (n - 1) * (n - 2) := by
  refine ⟨n.choose 3, ?_⟩
  rw [← desc3_eq, Nat.descFactorial_eq_factorial_mul_choose]; rfl

private theorem dvd24_nat (n : ℕ) : 24 ∣ n * (n - 1) * (n - 2) * (n - 3) := by
  refine ⟨n.choose 4, ?_⟩
  rw [← desc4_eq, Nat.descFactorial_eq_factorial_mul_choose]; rfl

private theorem dvd120_nat (n : ℕ) : 120 ∣ n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
  refine ⟨n.choose 5, ?_⟩
  rw [← desc5_eq, Nat.descFactorial_eq_factorial_mul_choose]; rfl

private theorem dvd6_sq_nat (n : ℕ) : 6 ∣ n * (n - 1) * (2 * n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ r =>
      have h3 := dvd6_nat (r + 2)
      have h2 := dvd2_nat (r + 2)
      obtain ⟨k3, hk3⟩ := h3
      obtain ⟨k2, hk2⟩ := h2
      refine ⟨2 * k3 + k2, ?_⟩
      have heq : (r + 2) * (r + 1) * (2 * (r + 2) - 1) =
          2 * ((r + 2) * (r + 2 - 1) * (r + 2 - 2)) + 3 * ((r + 2) * (r + 2 - 1)) := by
        simp only [show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega,
          show 2 * (r + 2) - 1 = 2 * r + 3 by omega]
        ring
      change (r + 2) * (r + 1) * (2 * (r + 2) - 1) = 6 * (2 * k3 + k2)
      rw [heq, hk3, hk2]; ring

private theorem dvd2_int (ln : ℤ) : 2 ∣ ln * (ln - 1) := by
  have hq : 2 * (ln / 2) + ln % 2 = ln := by omega
  have hm : ln % 2 = 0 ∨ ln % 2 = 1 := by omega
  rcases hm with h | h
  · refine ⟨(ln / 2) * (ln - 1), ?_⟩; linear_combination (ln - 1) * hq.symm + (ln - 1) * h
  · refine ⟨ln * (ln / 2), ?_⟩; linear_combination ln * hq.symm + ln * h

private theorem dvd6_int (ln : ℤ) : 6 ∣ ln * (ln - 1) * (ln - 2) := by
  set m := ln / 6
  have hq : 6 * m + ln % 6 = ln := by omega
  have hm : ln % 6 = 0 ∨ ln % 6 = 1 ∨ ln % 6 = 2 ∨ ln % 6 = 3 ∨ ln % 6 = 4 ∨ ln % 6 = 5 := by omega
  rcases hm with h | h | h | h | h | h
  · refine ⟨m * (ln - 1) * (ln - 2), ?_⟩; rw [h] at hq; rw [← hq]; ring
  · refine ⟨ln * m * (ln - 2), ?_⟩; rw [h] at hq; rw [← hq]; ring
  · refine ⟨ln * (ln - 1) * m, ?_⟩; rw [h] at hq; rw [← hq]; ring
  · refine ⟨(2 * m + 1) * (3 * m + 1) * (ln - 2), ?_⟩; rw [h] at hq; rw [← hq]; ring
  · refine ⟨(3 * m + 2) * (2 * m + 1) * (ln - 2), ?_⟩; rw [h] at hq; rw [← hq]; ring
  · refine ⟨ln * (3 * m + 2) * (2 * m + 1), ?_⟩; rw [h] at hq; rw [← hq]; ring

private theorem dvd6_sq_int (ln : ℤ) : 6 ∣ ln * (ln - 1) * (2 * ln - 1) := by
  obtain ⟨k3, hk3⟩ := dvd6_int ln
  obtain ⟨k2, hk2⟩ := dvd2_int ln
  refine ⟨2 * k3 + k2, ?_⟩
  linear_combination 2 * hk3 + 3 * hk2

private theorem dvd24_int (ln : ℤ) : 24 ∣ ln * (ln - 1) * (ln - 2) * (ln - 3) := by
  have hq : 24 * (ln / 24) + ln % 24 = ln := by omega
  set m := ln / 24
  have hmod : 0 ≤ ln % 24 ∧ ln % 24 < 24 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  set r := (ln % 24).toNat
  have hr : (r : ℤ) = ln % 24 := by omega
  have hrlt : r < 24 := by omega
  have hln : ln = 24 * m + (r : ℤ) := by linarith
  have hr24 : 24 ∣ (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * ((r : ℤ) - 3) := by
    interval_cases r <;> decide
  obtain ⟨kr, hkr⟩ := hr24
  refine ⟨kr + m * ((24 * m + r - 1) * (24 * m + r - 2) * (24 * m + r - 3) +
      r * (24 * m + r - 2) * (24 * m + r - 3) + r * (r - 1) * (24 * m + r - 3) +
      r * (r - 1) * (r - 2)), ?_⟩
  rw [hln]; linear_combination hkr

private theorem choose2_eq (n : ℕ) : (n * (n - 1) / 2 : ℕ) = Nat.choose n 2 := by
  rw [Nat.choose_two_right]

private theorem choose3_eq (n : ℕ) : (n * (n - 1) * (n - 2) / 6 : ℕ) = Nat.choose n 3 := by
  rw [← desc3_eq, Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.mul_div_cancel_left _ (by decide)

private theorem choose4_eq (n : ℕ) :
    (n * (n - 1) * (n - 2) * (n - 3) / 24 : ℕ) = Nat.choose n 4 := by
  rw [← desc4_eq, Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.mul_div_cancel_left _ (by decide)

private theorem choose5_eq (n : ℕ) :
    (n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 120 : ℕ) = Nat.choose n 5 := by
  rw [← desc5_eq, Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.mul_div_cancel_left _ (by decide)

def IsDeg3 (g : ℤ → ℤ) : Prop :=
  ∀ x, g (x + 4) - 4 * g (x + 3) + 6 * g (x + 2) - 4 * g (x + 1) + g x = 0

def IsDeg4 (h : ℤ → ℤ) : Prop :=
  ∀ x, h (x + 5) - 5 * h (x + 4) + 10 * h (x + 3) - 10 * h (x + 2) + 5 * h (x + 1) - h x = 0

theorem isDeg3_eval (g : ℤ → ℤ) (hg : IsDeg3 g) (n : ℕ) :
    g (n : ℤ) = g 0 + (g 1 - g 0) * (Nat.choose n 1 : ℤ) +
      (g 2 - 2 * g 1 + g 0) * (Nat.choose n 2 : ℤ) +
      (g 3 - 3 * g 2 + 3 * g 1 - g 0) * (Nat.choose n 3 : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp only [Nat.cast_one, Nat.choose_self, Nat.choose_eq_zero_of_lt (by decide : 1 < 2),
        Nat.choose_eq_zero_of_lt (by decide : 1 < 3), Nat.cast_zero]; ring
    | 2 => simp only [Nat.cast_ofNat, show Nat.choose 2 1 = 2 by rfl, show Nat.choose 2 2 = 1 by rfl,
        show Nat.choose 2 3 = 0 by rfl, Nat.cast_zero, Nat.cast_one]; ring
    | 3 => simp only [Nat.cast_ofNat, show Nat.choose 3 1 = 3 by rfl, show Nat.choose 3 2 = 3 by rfl,
        show Nat.choose 3 3 = 1 by rfl, Nat.cast_one]; ring
    | k + 4 =>
      have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      have h2 := ih (k + 2) (by omega)
      have h3 := ih (k + 3) (by omega)
      have hrec := hg (k : ℤ)
      have c1_4 : (Nat.choose (k + 4) 1 : ℤ) = (k : ℤ) + 4 := by rw [Nat.choose_one_right]; push_cast; ring
      have c1_3 : (Nat.choose (k + 3) 1 : ℤ) = (k : ℤ) + 3 := by rw [Nat.choose_one_right]; push_cast; ring
      have c1_2 : (Nat.choose (k + 2) 1 : ℤ) = (k : ℤ) + 2 := by rw [Nat.choose_one_right]; push_cast; ring
      have c1_1 : (Nat.choose (k + 1) 1 : ℤ) = (k : ℤ) + 1 := by rw [Nat.choose_one_right]; push_cast; ring
      have c1_0 : (Nat.choose k 1 : ℤ) = (k : ℤ) := by rw [Nat.choose_one_right]
      have c2_4 : (Nat.choose (k + 4) 2 : ℤ) = (Nat.choose (k + 3) 2 : ℤ) + (Nat.choose (k + 3) 1 : ℤ) := by
        rw [Nat.choose_succ_succ]; push_cast; ring
      have c2_3 : (Nat.choose (k + 3) 2 : ℤ) = (Nat.choose (k + 2) 2 : ℤ) + (Nat.choose (k + 2) 1 : ℤ) := by
        rw [Nat.choose_succ_succ]; push_cast; ring
      have c2_2 : (Nat.choose (k + 2) 2 : ℤ) = (Nat.choose (k + 1) 2 : ℤ) + (Nat.choose (k + 1) 1 : ℤ) := by
        rw [Nat.choose_succ_succ]; push_cast; ring
      have c2_1 : (Nat.choose (k + 1) 2 : ℤ) = (Nat.choose k 2 : ℤ) + (Nat.choose k 1 : ℤ) := by
        rw [Nat.choose_succ_succ]; push_cast; ring
      have c3_4 : (Nat.choose (k + 4) 3 : ℤ) = (Nat.choose (k + 3) 3 : ℤ) + (Nat.choose (k + 3) 2 : ℤ) := by
        rw [Nat.choose_succ_succ]; push_cast; ring
      have c3_3 : (Nat.choose (k + 3) 3 : ℤ) = (Nat.choose (k + 2) 3 : ℤ) + (Nat.choose (k + 2) 2 : ℤ) := by
        rw [Nat.choose_succ_succ]; push_cast; ring
      have c3_2 : (Nat.choose (k + 2) 3 : ℤ) = (Nat.choose (k + 1) 3 : ℤ) + (Nat.choose (k + 1) 2 : ℤ) := by
        rw [Nat.choose_succ_succ]; push_cast; ring
      have c3_1 : (Nat.choose (k + 1) 3 : ℤ) = (Nat.choose k 3 : ℤ) + (Nat.choose k 2 : ℤ) := by
        rw [Nat.choose_succ_succ]; push_cast; ring
      push_cast at h0 h1 h2 h3 ⊢
      simp only [c3_4, c3_3, c3_2, c3_1, c2_4, c2_3, c2_2, c2_1, c1_4, c1_3, c1_2, c1_1, c1_0] at h0 h1 h2 h3 ⊢
      linarith

theorem isDeg3_sum (g : ℤ → ℤ) (hg : IsDeg3 g) (n : ℕ) :
    (∑ i ∈ range n, g (i : ℤ)) =
      g 0 * (n : ℤ) + (g 1 - g 0) * (Nat.choose n 2 : ℤ) +
      (g 2 - 2 * g 1 + g 0) * (Nat.choose n 3 : ℤ) +
      (g 3 - 3 * g 2 + 3 * g 1 - g 0) * (Nat.choose n 4 : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, isDeg3_eval g hg k]
    have h2 : (Nat.choose (k + 1) 2 : ℤ) = (Nat.choose k 2 : ℤ) + (Nat.choose k 1 : ℤ) := by
      rw [Nat.choose_succ_succ]; push_cast; ring
    have h3 : (Nat.choose (k + 1) 3 : ℤ) = (Nat.choose k 3 : ℤ) + (Nat.choose k 2 : ℤ) := by
      rw [Nat.choose_succ_succ]; push_cast; ring
    have h4 : (Nat.choose (k + 1) 4 : ℤ) = (Nat.choose k 4 : ℤ) + (Nat.choose k 3 : ℤ) := by
      rw [Nat.choose_succ_succ]; push_cast; ring
    rw [h2, h3, h4]; push_cast; ring

theorem isDeg4_eval (h : ℤ → ℤ) (hh : IsDeg4 h) (n : ℕ) :
    h (n : ℤ) = h 0 + (h 1 - h 0) * (Nat.choose n 1 : ℤ) +
      (h 2 - 2 * h 1 + h 0) * (Nat.choose n 2 : ℤ) +
      (h 3 - 3 * h 2 + 3 * h 1 - h 0) * (Nat.choose n 3 : ℤ) +
      (h 4 - 4 * h 3 + 6 * h 2 - 4 * h 1 + h 0) * (Nat.choose n 4 : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp only [Nat.cast_one, show Nat.choose 1 1 = 1 by rfl, show Nat.choose 1 2 = 0 by rfl,
        show Nat.choose 1 3 = 0 by rfl, show Nat.choose 1 4 = 0 by rfl, Nat.cast_zero]; ring
    | 2 => simp only [Nat.cast_ofNat, show Nat.choose 2 1 = 2 by rfl, show Nat.choose 2 2 = 1 by rfl,
        show Nat.choose 2 3 = 0 by rfl, show Nat.choose 2 4 = 0 by rfl, Nat.cast_zero, Nat.cast_one]; ring
    | 3 => simp only [Nat.cast_ofNat, show Nat.choose 3 1 = 3 by rfl, show Nat.choose 3 2 = 3 by rfl,
        show Nat.choose 3 3 = 1 by rfl, show Nat.choose 3 4 = 0 by rfl, Nat.cast_zero, Nat.cast_one]; ring
    | 4 => simp only [Nat.cast_ofNat, show Nat.choose 4 1 = 4 by rfl, show Nat.choose 4 2 = 6 by rfl,
        show Nat.choose 4 3 = 4 by rfl, show Nat.choose 4 4 = 1 by rfl, Nat.cast_one]; ring
    | k + 5 =>
      have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      have h2 := ih (k + 2) (by omega)
      have h3 := ih (k + 3) (by omega)
      have h4 := ih (k + 4) (by omega)
      have hrec := hh (k : ℤ)
      have c1_5 : (Nat.choose (k + 5) 1 : ℤ) = (k : ℤ) + 5 := by rw [Nat.choose_one_right]; push_cast; ring
      have c1_4 : (Nat.choose (k + 4) 1 : ℤ) = (k : ℤ) + 4 := by rw [Nat.choose_one_right]; push_cast; ring
      have c1_3 : (Nat.choose (k + 3) 1 : ℤ) = (k : ℤ) + 3 := by rw [Nat.choose_one_right]; push_cast; ring
      have c1_2 : (Nat.choose (k + 2) 1 : ℤ) = (k : ℤ) + 2 := by rw [Nat.choose_one_right]; push_cast; ring
      have c1_1 : (Nat.choose (k + 1) 1 : ℤ) = (k : ℤ) + 1 := by rw [Nat.choose_one_right]; push_cast; ring
      have c1_0 : (Nat.choose k 1 : ℤ) = (k : ℤ) := by rw [Nat.choose_one_right]
      have c2_5 : (Nat.choose (k + 5) 2 : ℤ) = (Nat.choose (k + 4) 2 : ℤ) + (Nat.choose (k + 4) 1 : ℤ) := by rw [Nat.choose_succ_succ]; push_cast; ring
      have c2_4 : (Nat.choose (k + 4) 2 : ℤ) = (Nat.choose (k + 3) 2 : ℤ) + (Nat.choose (k + 3) 1 : ℤ) := by rw [Nat.choose_succ_succ]; push_cast; ring
      have c2_3 : (Nat.choose (k + 3) 2 : ℤ) = (Nat.choose (k + 2) 2 : ℤ) + (Nat.choose (k + 2) 1 : ℤ) := by rw [Nat.choose_succ_succ]; push_cast; ring
      have c2_2 : (Nat.choose (k + 2) 2 : ℤ) = (Nat.choose (k + 1) 2 : ℤ) + (Nat.choose (k + 1) 1 : ℤ) := by rw [Nat.choose_succ_succ]; push_cast; ring
      have c2_1 : (Nat.choose (k + 1) 2 : ℤ) = (Nat.choose k 2 : ℤ) + (Nat.choose k 1 : ℤ) := by rw [Nat.choose_succ_succ]; push_cast; ring
      have c3_5 : (Nat.choose (k + 5) 3 : ℤ) = (Nat.choose (k + 4) 3 : ℤ) + (Nat.choose (k + 4) 2 : ℤ) := by rw [Nat.choose_succ_succ]; push_cast; ring
      have c3_4 : (Nat.choose (k + 4) 3 : ℤ) = (Nat.choose (k + 3) 3 : ℤ) + (Nat.choose (k + 3) 2 : ℤ) := by rw [Nat.choose_succ_succ]; push_cast; ring
      have c3_3 : (Nat.choose (k + 3) 3 : ℤ) = (Nat.choose (k + 2) 3 : ℤ) + (Nat.choose (k + 2) 2 : ℤ) := by rw [Nat.choose_succ_succ]; push_cast; ring
      have c3_2 : (Nat.choose (k + 2) 3 : ℤ) = (Nat.choose (k + 1) 3 : ℤ) + (Nat.choose (k + 1) 2 : ℤ) := by rw [Nat.choose_succ_succ]; push_cast; ring
      have c3_1 : (Nat.choose (k + 1) 3 : ℤ) = (Nat.choose k 3 : ℤ) + (Nat.choose k 2 : ℤ) := by rw [Nat.choose_succ_succ]; push_cast; ring
      have c4_5 : (Nat.choose (k + 5) 4 : ℤ) = (Nat.choose (k + 4) 4 : ℤ) + (Nat.choose (k + 4) 3 : ℤ) := by rw [Nat.choose_succ_succ]; push_cast; ring
      have c4_4 : (Nat.choose (k + 4) 4 : ℤ) = (Nat.choose (k + 3) 4 : ℤ) + (Nat.choose (k + 3) 3 : ℤ) := by rw [Nat.choose_succ_succ]; push_cast; ring
      have c4_3 : (Nat.choose (k + 3) 4 : ℤ) = (Nat.choose (k + 2) 4 : ℤ) + (Nat.choose (k + 2) 3 : ℤ) := by rw [Nat.choose_succ_succ]; push_cast; ring
      have c4_2 : (Nat.choose (k + 2) 4 : ℤ) = (Nat.choose (k + 1) 4 : ℤ) + (Nat.choose (k + 1) 3 : ℤ) := by rw [Nat.choose_succ_succ]; push_cast; ring
      have c4_1 : (Nat.choose (k + 1) 4 : ℤ) = (Nat.choose k 4 : ℤ) + (Nat.choose k 3 : ℤ) := by rw [Nat.choose_succ_succ]; push_cast; ring
      push_cast at h0 h1 h2 h3 h4 ⊢
      simp only [c4_5, c4_4, c4_3, c4_2, c4_1, c3_5, c3_4, c3_3, c3_2, c3_1,
          c2_5, c2_4, c2_3, c2_2, c2_1, c1_5, c1_4, c1_3, c1_2, c1_1, c1_0] at h0 h1 h2 h3 h4 ⊢
      linarith

theorem isDeg4_sum (h : ℤ → ℤ) (hh : IsDeg4 h) (n : ℕ) :
    (∑ i ∈ range n, h (i : ℤ)) =
      h 0 * (n : ℤ) + (h 1 - h 0) * (Nat.choose n 2 : ℤ) +
      (h 2 - 2 * h 1 + h 0) * (Nat.choose n 3 : ℤ) +
      (h 3 - 3 * h 2 + 3 * h 1 - h 0) * (Nat.choose n 4 : ℤ) +
      (h 4 - 4 * h 3 + 6 * h 2 - 4 * h 1 + h 0) * (Nat.choose n 5 : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, isDeg4_eval h hh k]
    have step (r : ℕ) : (Nat.choose (k + 1) (r + 1) : ℤ) =
        (Nat.choose k (r + 1) : ℤ) + (Nat.choose k r : ℤ) := by
      rw [Nat.choose_succ_succ]; push_cast; ring
    rw [step 1, step 2, step 3, step 4]; push_cast; ring

theorem newton3Nat_eq (g : ℤ → ℤ) (hg : IsDeg3 g) (n : ℕ)
    (g0 g1 g2 g3 : ℕ)
    (h0 : 1 ≤ n → g 0 = (g0 : ℤ)) (h1 : 2 ≤ n → g 1 = (g1 : ℤ))
    (h2 : 3 ≤ n → g 2 = (g2 : ℤ)) (h3 : 4 ≤ n → g 3 = (g3 : ℤ))
    (hnonneg : ∀ i < n, 0 ≤ g (i : ℤ)) :
    (newton3Nat g0 g1 g2 g3 n : ℤ) = ∑ i ∈ range n, g (i : ℤ) := by
  match n with
  | 0 => simp [newton3Nat]
  | 1 => simp [newton3Nat, h0 (by decide)]
  | 2 =>
    simp only [newton3Nat, show (2 == 0) = false by rfl, show (2 == 1) = false by rfl,
      show (2 == 2) = true by rfl, ite_true, sum_range_succ, sum_range_zero, zero_add,
      Nat.cast_zero, Nat.cast_one]
    rw [h0 (by decide), h1 (by decide)]; push_cast; ring
  | 3 =>
    simp only [newton3Nat, show (3 == 0) = false by rfl, show (3 == 1) = false by rfl,
      show (3 == 2) = false by rfl, show (3 == 3) = true by rfl, ite_true,
      sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [h0 (by decide), h1 (by decide), h2 (by decide)]; push_cast; ring
  | k + 4 =>
    have hnn : 0 ≤ ∑ i ∈ range (k + 4), g (i : ℤ) :=
      Finset.sum_nonneg fun i hi => hnonneg i (mem_range.mp hi)
    rw [isDeg3_sum g hg (k + 4)] at hnn ⊢
    rw [h0 (by omega), h1 (by omega), h2 (by omega), h3 (by omega)] at hnn ⊢
    unfold newton3Nat
    have b0 : (k + 4 == 0) = false := by simp
    have b1 : (k + 4 == 1) = false := by simp
    have b2 : (k + 4 == 2) = false := by simp
    have b3 : (k + 4 == 3) = false := by simp
    simp only [b0, b1, b2, b3, choose2_eq, choose3_eq, choose4_eq]
    have hle : g0 * Nat.choose (k + 4) 2 + 2 * g1 * Nat.choose (k + 4) 3 +
        (3 * g2 + g0) * Nat.choose (k + 4) 4 ≤
        g0 * (k + 4) + g1 * Nat.choose (k + 4) 2 + (g2 + g0) * Nat.choose (k + 4) 3 +
        (g3 + 3 * g1) * Nat.choose (k + 4) 4 := by
      zify; push_cast at hnn ⊢; linarith
    change (((g0 * (k + 4) + g1 * Nat.choose (k + 4) 2 + (g2 + g0) * Nat.choose (k + 4) 3 +
      (g3 + 3 * g1) * Nat.choose (k + 4) 4) -
      (g0 * Nat.choose (k + 4) 2 + 2 * g1 * Nat.choose (k + 4) 3 +
      (3 * g2 + g0) * Nat.choose (k + 4) 4) : ℕ) : ℤ) = _
    rw [Nat.cast_sub hle]; push_cast; ring

theorem newton4Nat_eq (h : ℤ → ℤ) (hh : IsDeg4 h) (n : ℕ)
    (h0 h1 h2 h3 h4 : ℕ)
    (e0 : 1 ≤ n → h 0 = (h0 : ℤ)) (e1 : 2 ≤ n → h 1 = (h1 : ℤ))
    (e2 : 3 ≤ n → h 2 = (h2 : ℤ)) (e3 : 4 ≤ n → h 3 = (h3 : ℤ))
    (e4 : 5 ≤ n → h 4 = (h4 : ℤ))
    (hnonneg : ∀ i < n, 0 ≤ h (i : ℤ)) :
    (newton4Nat h0 h1 h2 h3 h4 n : ℤ) = ∑ i ∈ range n, h (i : ℤ) := by
  match n with
  | 0 => simp [newton4Nat]
  | 1 => simp [newton4Nat, e0 (by decide)]
  | 2 =>
    simp only [newton4Nat, show (2 == 0) = false by rfl, show (2 == 1) = false by rfl,
      show (2 == 2) = true by rfl, ite_true, sum_range_succ, sum_range_zero, zero_add,
      Nat.cast_zero, Nat.cast_one]
    rw [e0 (by decide), e1 (by decide)]; push_cast; ring
  | 3 =>
    simp only [newton4Nat, show (3 == 0) = false by rfl, show (3 == 1) = false by rfl,
      show (3 == 2) = false by rfl, show (3 == 3) = true by rfl, ite_true,
      sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [e0 (by decide), e1 (by decide), e2 (by decide)]; push_cast; ring
  | 4 =>
    simp only [newton4Nat, show (4 == 0) = false by rfl, show (4 == 1) = false by rfl,
      show (4 == 2) = false by rfl, show (4 == 3) = false by rfl, show (4 == 4) = true by rfl,
      ite_true, sum_range_succ, sum_range_zero, zero_add,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [e0 (by decide), e1 (by decide), e2 (by decide), e3 (by decide)]; push_cast; ring
  | k + 5 =>
    have hnn : 0 ≤ ∑ i ∈ range (k + 5), h (i : ℤ) :=
      Finset.sum_nonneg fun i hi => hnonneg i (mem_range.mp hi)
    rw [isDeg4_sum h hh (k + 5)] at hnn ⊢
    rw [e0 (by omega), e1 (by omega), e2 (by omega), e3 (by omega), e4 (by omega)] at hnn ⊢
    unfold newton4Nat
    have b0 : (k + 5 == 0) = false := by simp
    have b1 : (k + 5 == 1) = false := by simp
    have b2 : (k + 5 == 2) = false := by simp
    have b3 : (k + 5 == 3) = false := by simp
    have b4 : (k + 5 == 4) = false := by simp
    simp only [b0, b1, b2, b3, b4, choose2_eq, choose3_eq, choose4_eq, choose5_eq]
    have hle : h0 * Nat.choose (k + 5) 2 + 2 * h1 * Nat.choose (k + 5) 3 +
        (3 * h2 + h0) * Nat.choose (k + 5) 4 + (4 * h3 + 4 * h1) * Nat.choose (k + 5) 5 ≤
        h0 * (k + 5) + h1 * Nat.choose (k + 5) 2 + (h2 + h0) * Nat.choose (k + 5) 3 +
        (h3 + 3 * h1) * Nat.choose (k + 5) 4 + (h4 + 6 * h2 + h0) * Nat.choose (k + 5) 5 := by
      zify; push_cast at hnn ⊢; linarith
    change (((h0 * (k + 5) + h1 * Nat.choose (k + 5) 2 + (h2 + h0) * Nat.choose (k + 5) 3 +
      (h3 + 3 * h1) * Nat.choose (k + 5) 4 + (h4 + 6 * h2 + h0) * Nat.choose (k + 5) 5) -
      (h0 * Nat.choose (k + 5) 2 + 2 * h1 * Nat.choose (k + 5) 3 +
      (3 * h2 + h0) * Nat.choose (k + 5) 4 + (4 * h3 + 4 * h1) * Nat.choose (k + 5) 5) : ℕ) : ℤ) = _
    rw [Nat.cast_sub hle]; push_cast; ring

-- Exact y-sum identities (reversed u = yhi - 1 - y so L increases by step > 0!)
theorem sum_y_reg1 (aBot step : ℤ) (ln : ℕ) :
    (∑ u ∈ range ln, (aBot + step * (u : ℤ)) * (aBot + step * (u : ℤ) + 6)) =
      aBot * (aBot + 6) * (ln : ℤ) +
      step * (2 * aBot + 6) * ((ln * (ln - 1) / 2 : ℕ) : ℤ) +
      step * step * ((ln * (ln - 1) * (2 * ln - 1) / 6 : ℕ) : ℤ) := by
  induction ln with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    have h1 : ((k + 1) * k / 2 : ℕ) = k * (k - 1) / 2 + k := by
      rw [show (k + 1) * k = (k + 1) * (k + 1 - 1) by simp, choose2_eq, choose2_eq,
        Nat.choose_succ_succ, Nat.choose_one_right]; exact Nat.add_comm _ _
    have h2 : ((k + 1) * k * (2 * (k + 1) - 1) / 6 : ℕ) =
        k * (k - 1) * (2 * k - 1) / 6 + k * k := by
      have hm := dvd6_sq_nat k
      have hex : (k + 1) * k * (2 * (k + 1) - 1) = k * (k - 1) * (2 * k - 1) + 6 * (k * k) := by
        cases k with | zero => rfl | succ m =>
          simp only [show m + 1 - 1 = m by omega, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
            show 2 * (m + 1 + 1) - 1 = 2 * m + 3 by omega]; ring
      obtain ⟨q, hq⟩ := hm
      rw [hex, hq, show 6 * q + 6 * (k * k) = 6 * (q + k * k) by ring,
        Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
    have hk : k + 1 - 1 = k := by omega
    rw [hk, h1, h2]; push_cast; ring

theorem sum_y_reg2 (aBot step : ℤ) (ln : ℕ) :
    (∑ u ∈ range ln, 6 * (QC12 - J12) * (2 * (aBot + 6 * J12 + step * (u : ℤ)) - 6 * J12 - 6 * QC12 + 6)) =
      6 * (QC12 - J12) * ((2 * aBot + 6 - 6 * (QC12 - J12)) * (ln : ℤ) +
        2 * step * ((ln * (ln - 1) / 2 : ℕ) : ℤ)) := by
  induction ln with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    have h1 : ((k + 1) * k / 2 : ℕ) = k * (k - 1) / 2 + k := by
      rw [show (k + 1) * k = (k + 1) * (k + 1 - 1) by simp, choose2_eq, choose2_eq,
        Nat.choose_succ_succ, Nat.choose_one_right]; exact Nat.add_comm _ _
    have hk : k + 1 - 1 = k := by omega
    rw [hk, h1]; push_cast; ring

-- Degree-3 in v and Degree-4 in w proofs via exact polynomial formulas over ℤ
def yPolyZ (L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 : ℤ) (reg : ℕ) (w v : ℤ) : ℤ :=
  let ln := (by0 + by1 * w + by2 * v) - (ay0 + ay1 * w + ay2 * v)
  let aBot := (L0 + Lw * w + Lv * v - step * (by0 + by1 * w + by2 * v - 1)) - 6 * J12
  if reg = 1 then
    (6 * aBot * (aBot + 6) * ln +
     3 * step * (2 * aBot + 6) * ln * (ln - 1) +
     step * step * ln * (ln - 1) * (2 * ln - 1)) / 6
  else
    6 * (QC12 - J12) * ((2 * aBot + 6 - 6 * (QC12 - J12)) * ln + step * ln * (ln - 1))

private theorem yPolyZ_six_mul (L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 : ℤ) (reg : ℕ) (w v : ℤ) :
    6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w v =
      let ln := (by0 + by1 * w + by2 * v) - (ay0 + ay1 * w + ay2 * v)
      let aBot := (L0 + Lw * w + Lv * v - step * (by0 + by1 * w + by2 * v - 1)) - 6 * J12
      if reg = 1 then
        6 * aBot * (aBot + 6) * ln +
        3 * step * (2 * aBot + 6) * ln * (ln - 1) +
        step * step * ln * (ln - 1) * (2 * ln - 1)
      else
        36 * (QC12 - J12) * ((2 * aBot + 6 - 6 * (QC12 - J12)) * ln + step * ln * (ln - 1)) := by
  unfold yPolyZ
  dsimp only
  split
  · set ln := (by0 + by1 * w + by2 * v) - (ay0 + ay1 * w + ay2 * v)
    set aBot := (L0 + Lw * w + Lv * v - step * (by0 + by1 * w + by2 * v - 1)) - 6 * J12
    have hdiv2 := dvd2_int ln
    have hdiv6 := dvd6_sq_int ln
    have h6 : 6 ∣ (6 * aBot * (aBot + 6) * ln +
        3 * step * (2 * aBot + 6) * ln * (ln - 1) +
        step * step * ln * (ln - 1) * (2 * ln - 1)) := by
      obtain ⟨k2, hk2⟩ := hdiv2
      obtain ⟨k6, hk6⟩ := hdiv6
      refine ⟨aBot * (aBot + 6) * ln + step * (2 * aBot + 6) * k2 + step * step * k6, ?_⟩
      linear_combination (3 * step * (2 * aBot + 6)) * hk2 + (step * step) * hk6
    exact Int.mul_ediv_cancel' h6
  · ring

theorem yPolyZ_isDeg3 (L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 : ℤ) (reg : ℕ) (w : ℤ) :
    IsDeg3 (fun v => yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w v) := by
  intro x
  dsimp only
  suffices h : 6 * (yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (x + 4) -
      4 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (x + 3) +
      6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (x + 2) -
      4 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (x + 1) +
      yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w x) = 0 by omega
  have h1 : 6 * (yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (x + 4) -
      4 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (x + 3) +
      6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (x + 2) -
      4 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (x + 1) +
      yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w x) =
      (6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (x + 4)) -
      4 * (6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (x + 3)) +
      6 * (6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (x + 2)) -
      4 * (6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (x + 1)) +
      (6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w x) := by ring
  rw [h1, yPolyZ_six_mul, yPolyZ_six_mul, yPolyZ_six_mul, yPolyZ_six_mul, yPolyZ_six_mul]
  by_cases hr : reg = 1 <;> simp only [hr, ite_true, ite_false] <;> ring

-- Closed-form 144 * H(w) quartic identity!
def vSumPolyZ (L0 Lw Lv step av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 : ℤ) (reg : ℕ) (w : ℤ) : ℤ :=
  let vlo := av0 + av1 * w
  let ln := (bv0 + bv1 * w) - vlo
  let g0 := yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w vlo
  let g1 := yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (vlo + 1)
  let g2 := yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (vlo + 2)
  let g3 := yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (vlo + 3)
  (24 * g0 * ln + 12 * (g1 - g0) * ln * (ln - 1) +
   4 * (g2 - 2 * g1 + g0) * ln * (ln - 1) * (ln - 2) +
   (g3 - 3 * g2 + 3 * g1 - g0) * ln * (ln - 1) * (ln - 2) * (ln - 3)) / 24

theorem vSumPolyZ_eq_sum (L0 Lw Lv step av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 : ℤ)
    (reg : ℕ) (w : ℤ) (hv : av0 + av1 * w ≤ bv0 + bv1 * w) :
    vSumPolyZ L0 Lw Lv step av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 reg w =
      ∑ i ∈ range ((bv0 + bv1 * w) - (av0 + av1 * w)).toNat,
        yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (av0 + av1 * w + (i : ℤ)) := by
  let vlo := av0 + av1 * w
  let g : ℤ → ℤ := fun t => yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (vlo + t)
  have hg : IsDeg3 g := by
    intro x
    have := yPolyZ_isDeg3 L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (vlo + x)
    simpa only [g, add_assoc] using this
  let n := ((bv0 + bv1 * w) - vlo).toNat
  have hn : (n : ℤ) = (bv0 + bv1 * w) - vlo := by omega
  have hsum := isDeg3_sum g hg n
  have c2 : 2 * (Nat.choose n 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    rw [← choose2_eq]
    have hmul : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' (dvd2_nat n)
    have hmulZ : (2 : ℤ) * ((n * (n - 1) / 2 : ℕ) : ℤ) = ((n * (n - 1) : ℕ) : ℤ) := by exact_mod_cast hmul
    rw [hmulZ]; cases n with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; push_cast; ring
  have c3 : 6 * (Nat.choose n 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
    rw [← choose3_eq]
    have hmul : 6 * (n * (n - 1) * (n - 2) / 6) = n * (n - 1) * (n - 2) := Nat.mul_div_cancel' (dvd6_nat n)
    have hmulZ : (6 : ℤ) * ((n * (n - 1) * (n - 2) / 6 : ℕ) : ℤ) = ((n * (n - 1) * (n - 2) : ℕ) : ℤ) := by
      exact_mod_cast hmul
    rw [hmulZ]
    rcases n with _ | _ | m <;> [simp; simp; (simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]; push_cast; ring)]
  have c4 : 24 * (Nat.choose n 4 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) := by
    rw [← choose4_eq]
    have hmul : 24 * (n * (n - 1) * (n - 2) * (n - 3) / 24) = n * (n - 1) * (n - 2) * (n - 3) :=
      Nat.mul_div_cancel' (dvd24_nat n)
    have hmulZ : (24 : ℤ) * ((n * (n - 1) * (n - 2) * (n - 3) / 24 : ℕ) : ℤ) =
        ((n * (n - 1) * (n - 2) * (n - 3) : ℕ) : ℤ) := by exact_mod_cast hmul
    rw [hmulZ]
    rcases n with _ | _ | _ | m <;> [simp; simp; simp;
      (simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]; push_cast; ring)]
  unfold vSumPolyZ
  dsimp only
  rw [← hn]
  have h24 : 24 * g 0 * (n : ℤ) + 12 * (g 1 - g 0) * (n : ℤ) * ((n : ℤ) - 1) +
      4 * (g 2 - 2 * g 1 + g 0) * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) +
      (g 3 - 3 * g 2 + 3 * g 1 - g 0) * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) =
      24 * (g 0 * (n : ℤ) + (g 1 - g 0) * (Nat.choose n 2 : ℤ) +
        (g 2 - 2 * g 1 + g 0) * (Nat.choose n 3 : ℤ) +
        (g 3 - 3 * g 2 + 3 * g 1 - g 0) * (Nat.choose n 4 : ℤ)) := by
    linear_combination (12 * (g 1 - g 0)) * c2.symm + (4 * (g 2 - 2 * g 1 + g 0)) * c3.symm +
      (g 3 - 3 * g 2 + 3 * g 1 - g 0) * c4.symm
  have hg0 : yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (av0 + av1 * w) = g 0 := by simp [g, vlo]
  have hg1 : yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (av0 + av1 * w + 1) = g 1 := rfl
  have hg2 : yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (av0 + av1 * w + 2) = g 2 := rfl
  have hg3 : yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (av0 + av1 * w + 3) = g 3 := rfl
  rw [hg0, hg1, hg2, hg3, h24, Int.mul_ediv_cancel_left _ (by decide : (24 : ℤ) ≠ 0), ← hsum, Int.toNat_natCast]

-- Notice: in vSumPolyZ, `g0, g1, g2, g3` have degree 3, 3, 3, 3 in w, WAIT:
-- `g1 - g0` has degree 2 in w, `g2 - 2*g1 + g0` has degree 1 in w, `g3 - 3*g2 + 3*g1 - g0` has degree 0 in w!
-- So EVERY term in `144 * vSumPolyZ` has degree <= 4 in `w`!!
private theorem vSumPolyZ_144_mul (L0 Lw Lv step av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 : ℤ)
    (reg : ℕ) (w : ℤ) :
    144 * vSumPolyZ L0 Lw Lv step av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 reg w =
      let vlo := av0 + av1 * w
      let ln := (bv0 + bv1 * w) - vlo
      let g0 := 6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w vlo
      let g1 := 6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (vlo + 1)
      let g2 := 6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (vlo + 2)
      let g3 := 6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (vlo + 3)
      24 * g0 * ln + 12 * (g1 - g0) * ln * (ln - 1) +
      4 * (g2 - 2 * g1 + g0) * ln * (ln - 1) * (ln - 2) +
      (g3 - 3 * g2 + 3 * g1 - g0) * ln * (ln - 1) * (ln - 2) * (ln - 3) := by
  unfold vSumPolyZ
  dsimp only
  set vlo := av0 + av1 * w
  set ln := (bv0 + bv1 * w) - vlo
  set y0 := yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w vlo
  set y1 := yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (vlo + 1)
  set y2 := yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (vlo + 2)
  set y3 := yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (vlo + 3)
  have h24 : 24 ∣ (24 * y0 * ln + 12 * (y1 - y0) * ln * (ln - 1) +
      4 * (y2 - 2 * y1 + y0) * ln * (ln - 1) * (ln - 2) +
      (y3 - 3 * y2 + 3 * y1 - y0) * ln * (ln - 1) * (ln - 2) * (ln - 3)) := by
    obtain ⟨k2, hk2⟩ := dvd2_int ln
    obtain ⟨k6, hk6⟩ := dvd6_int ln
    obtain ⟨k24, hk24⟩ := dvd24_int ln
    refine ⟨y0 * ln + (y1 - y0) * k2 + (y2 - 2 * y1 + y0) * k6 + (y3 - 3 * y2 + 3 * y1 - y0) * k24, ?_⟩
    linear_combination (12 * (y1 - y0)) * hk2 + (4 * (y2 - 2 * y1 + y0)) * hk6 +
      (y3 - 3 * y2 + 3 * y1 - y0) * hk24
  calc 144 * ((24 * y0 * ln + 12 * (y1 - y0) * ln * (ln - 1) +
        4 * (y2 - 2 * y1 + y0) * ln * (ln - 1) * (ln - 2) +
        (y3 - 3 * y2 + 3 * y1 - y0) * ln * (ln - 1) * (ln - 2) * (ln - 3)) / 24)
      = 6 * (24 * ((24 * y0 * ln + 12 * (y1 - y0) * ln * (ln - 1) +
        4 * (y2 - 2 * y1 + y0) * ln * (ln - 1) * (ln - 2) +
        (y3 - 3 * y2 + 3 * y1 - y0) * ln * (ln - 1) * (ln - 2) * (ln - 3)) / 24)) := by ring
    _ = 6 * (24 * y0 * ln + 12 * (y1 - y0) * ln * (ln - 1) +
        4 * (y2 - 2 * y1 + y0) * ln * (ln - 1) * (ln - 2) +
        (y3 - 3 * y2 + 3 * y1 - y0) * ln * (ln - 1) * (ln - 2) * (ln - 3)) := by
          rw [Int.mul_ediv_cancel' h24]
    _ = _ := by ring

private def diffF (f : ℤ → ℤ) (x : ℤ) : ℤ := f (x + 1) - f x

private def HasDeg : ℕ → (ℤ → ℤ) → Prop
  | 0, f => ∀ x, f (x + 1) = f x
  | d + 1, f => HasDeg d (diffF f)

private theorem hasDeg_const (c : ℤ) : HasDeg 0 (fun _ => c) := fun _ => rfl

private theorem hasDeg_succ {d : ℕ} {f : ℤ → ℤ} (h : HasDeg d f) : HasDeg (d + 1) f := by
  induction d generalizing f with
  | zero => intro x; simp only [diffF, h (x + 1), h x, sub_self]
  | succ d ih => exact ih h

private theorem hasDeg_lin (a b : ℤ) : HasDeg 1 (fun x => a + b * x) := by
  intro x; simp only [diffF]; ring

private theorem hasDeg_add {d : ℕ} {f g : ℤ → ℤ} (hf : HasDeg d f) (hg : HasDeg d g) :
    HasDeg d (fun x => f x + g x) := by
  induction d generalizing f g with
  | zero => intro x; dsimp only; rw [hf x, hg x]
  | succ d ih =>
    have heq : diffF (fun x => f x + g x) = fun x => diffF f x + diffF g x := by
      funext x; simp only [diffF]; ring
    change HasDeg d (diffF (fun x => f x + g x))
    rw [heq]; exact ih hf hg

private theorem hasDeg_sub {d : ℕ} {f g : ℤ → ℤ} (hf : HasDeg d f) (hg : HasDeg d g) :
    HasDeg d (fun x => f x - g x) := by
  induction d generalizing f g with
  | zero => intro x; dsimp only; rw [hf x, hg x]
  | succ d ih =>
    have heq : diffF (fun x => f x - g x) = fun x => diffF f x - diffF g x := by
      funext x; simp only [diffF]; ring
    change HasDeg d (diffF (fun x => f x - g x))
    rw [heq]; exact ih hf hg

private theorem hasDeg_smul {d : ℕ} (c : ℤ) {f : ℤ → ℤ} (hf : HasDeg d f) :
    HasDeg d (fun x => c * f x) := by
  induction d generalizing f with
  | zero => intro x; dsimp only; rw [hf x]
  | succ d ih =>
    have heq : diffF (fun x => c * f x) = fun x => c * diffF f x := by
      funext x; simp only [diffF]; ring
    change HasDeg d (diffF (fun x => c * f x))
    rw [heq]; exact ih hf

private theorem hasDeg_shift {d : ℕ} {f : ℤ → ℤ} (hf : HasDeg d f) :
    HasDeg d (fun x => f (x + 1)) := by
  induction d generalizing f with
  | zero => intro x; exact hf (x + 1)
  | succ d ih => exact ih hf

private theorem hasDeg_mul : ∀ (n a b : ℕ), a + b = n → ∀ {f g : ℤ → ℤ},
    HasDeg a f → HasDeg b g → HasDeg n (fun x => f x * g x) := by
  intro n
  induction n with
  | zero =>
    intro a b hab f g hf hg
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    intro x; dsimp only; rw [hf x, hg x]
  | succ n ih =>
    intro a b hab f g hf hg
    have hleib : diffF (fun x => f x * g x) =
        fun x => diffF f x * g (x + 1) + f x * diffF g x := by
      funext x; simp only [diffF]; ring
    change HasDeg n (diffF (fun x => f x * g x))
    rw [hleib]
    refine hasDeg_add ?_ ?_
    · cases a with
      | zero =>
        have h0 : (fun x => diffF f x * g (x + 1)) = fun _ => 0 := by
          funext x; simp only [diffF, hf x, sub_self, zero_mul]
        rw [h0]
        clear h0 ih hf hg hab
        induction n with
        | zero => exact hasDeg_const 0
        | succ k ihk => exact hasDeg_succ ihk
      | succ a' => exact ih a' b (by omega) hf (hasDeg_shift hg)
    · cases b with
      | zero =>
        have h0 : (fun x => f x * diffF g x) = fun _ => 0 := by
          funext x; simp only [diffF, hg x, sub_self, mul_zero]
        rw [h0]
        clear h0 ih hf hg hab
        induction n with
        | zero => exact hasDeg_const 0
        | succ k ihk => exact hasDeg_succ ihk
      | succ b' => exact ih a b' (by omega) hf hg

private theorem isDeg4_of_hasDeg4 {f : ℤ → ℤ} (h : HasDeg 4 f) : IsDeg4 f := by
  intro x
  have hx := h x
  simp only [diffF] at hx
  have h2 : f (x + 1 + 1) = f (x + 2) := by congr 1; ring
  have h3 : f (x + 1 + 1 + 1) = f (x + 3) := by congr 1; ring
  have h4 : f (x + 1 + 1 + 1 + 1) = f (x + 4) := by congr 1; ring
  have h5 : f (x + 1 + 1 + 1 + 1 + 1) = f (x + 5) := by congr 1; ring
  rw [h5, h4, h3, h2] at hx
  linarith

private theorem hasDeg_scaled_iff {f : ℤ → ℤ} (h : HasDeg 4 (fun w => 144 * f w)) : IsDeg4 f := by
  intro x
  have h4 := isDeg4_of_hasDeg4 h x
  omega

theorem vSumPolyZ_isDeg4 (L0 Lw Lv step av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 : ℤ) (reg : ℕ) :
    IsDeg4 (fun w => vSumPolyZ L0 Lw Lv step av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 reg w) := by
  apply hasDeg_scaled_iff
  have heq : (fun w => 144 * vSumPolyZ L0 Lw Lv step av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 reg w) =
      (fun w =>
        let vlo := av0 + av1 * w
        let ln := (bv0 + bv1 * w) - vlo
        let g0 := 6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w vlo
        let g1 := 6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (vlo + 1)
        let g2 := 6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (vlo + 2)
        let g3 := 6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (vlo + 3)
        24 * g0 * ln + 12 * (g1 - g0) * ln * (ln - 1) +
        4 * (g2 - 2 * g1 + g0) * ln * (ln - 1) * (ln - 2) +
        (g3 - 3 * g2 + 3 * g1 - g0) * ln * (ln - 1) * (ln - 2) * (ln - 3)) :=
    funext fun w => vSumPolyZ_144_mul L0 Lw Lv step av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 reg w
  rw [heq]
  set lnW : ℤ → ℤ := fun w => (bv0 - av0) + (bv1 - av1) * w
  set L0w : ℤ → ℤ := fun w => ((by0 - ay0) + (by2 - ay2) * av0) + ((by1 - ay1) + (by2 - ay2) * av1) * w
  set A0w : ℤ → ℤ := fun w =>
    (L0 - step * (by0 - 1) - 6 * J12 + (Lv - step * by2) * av0) +
    (Lw - step * by1 + (Lv - step * by2) * av1) * w
  set dL : ℤ := by2 - ay2
  set dA : ℤ := Lv - step * by2
  have hlnW : HasDeg 1 lnW := hasDeg_lin _ _
  have hlnW1 : HasDeg 1 (fun w => lnW w - 1) := hasDeg_sub hlnW (hasDeg_succ (hasDeg_const 1))
  have hlnW2 : HasDeg 1 (fun w => lnW w - 2) := hasDeg_sub hlnW (hasDeg_succ (hasDeg_const 2))
  have hlnW3 : HasDeg 1 (fun w => lnW w - 3) := hasDeg_sub hlnW (hasDeg_succ (hasDeg_const 3))
  have hL0 : HasDeg 1 L0w := hasDeg_lin _ _
  have hA0 : HasDeg 1 A0w := hasDeg_lin _ _
  have hL0_2 : HasDeg 2 (fun w => L0w w * L0w w) := hasDeg_mul 2 1 1 rfl hL0 hL0
  have hA0_2 : HasDeg 2 (fun w => A0w w * A0w w) := hasDeg_mul 2 1 1 rfl hA0 hA0
  have hLA : HasDeg 2 (fun w => L0w w * A0w w) := hasDeg_mul 2 1 1 rfl hL0 hA0
  have hL0_3 : HasDeg 3 (fun w => L0w w * L0w w * L0w w) := hasDeg_mul 3 2 1 rfl hL0_2 hL0
  have hL2A : HasDeg 3 (fun w => L0w w * L0w w * A0w w) := hasDeg_mul 3 2 1 rfl hL0_2 hA0
  have hLA2 : HasDeg 3 (fun w => A0w w * A0w w * L0w w) := hasDeg_mul 3 2 1 rfl hA0_2 hL0
  have hd0 : ∀ (k : ℤ) (h : ℤ → ℤ), HasDeg 0 h → HasDeg 0 (fun w => k * h w) := fun k _ hh => hasDeg_smul k hh
  have hc1 (c : ℤ) : HasDeg 1 (fun _ => c) := hasDeg_succ (hasDeg_const c)
  have hc2 (c : ℤ) : HasDeg 2 (fun _ => c) := hasDeg_succ (hc1 c)
  have hc3 (c : ℤ) : HasDeg 3 (fun _ => c) := hasDeg_succ (hc2 c)
  have h0_deg : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8,
      HasDeg 3 (fun w => c0 + c1 * L0w w + c2 * A0w w + c3 * (L0w w * L0w w) +
        c4 * (L0w w * A0w w) + c5 * (A0w w * A0w w) + c6 * (L0w w * L0w w * L0w w) +
        c7 * (L0w w * L0w w * A0w w) + c8 * (A0w w * A0w w * L0w w)) := fun c0 c1 c2 c3 c4 c5 c6 c7 c8 =>
    hasDeg_add (hasDeg_add (hasDeg_add (hasDeg_add (hasDeg_add (hasDeg_add (hasDeg_add (hasDeg_add
      (hc3 c0) (hasDeg_smul c1 (hasDeg_succ (hasDeg_succ hL0))))
      (hasDeg_smul c2 (hasDeg_succ (hasDeg_succ hA0))))
      (hasDeg_smul c3 (hasDeg_succ hL0_2)))
      (hasDeg_smul c4 (hasDeg_succ hLA)))
      (hasDeg_smul c5 (hasDeg_succ hA0_2)))
      (hasDeg_smul c6 hL0_3))
      (hasDeg_smul c7 hL2A))
      (hasDeg_smul c8 hLA2)
  have h1_deg : ∀ c0 c1 c2 c3 c4 c5,
      HasDeg 2 (fun w => c0 + c1 * L0w w + c2 * A0w w + c3 * (L0w w * L0w w) +
        c4 * (L0w w * A0w w) + c5 * (A0w w * A0w w)) := fun c0 c1 c2 c3 c4 c5 =>
    hasDeg_add (hasDeg_add (hasDeg_add (hasDeg_add (hasDeg_add
      (hc2 c0) (hasDeg_smul c1 (hasDeg_succ hL0)))
      (hasDeg_smul c2 (hasDeg_succ hA0)))
      (hasDeg_smul c3 hL0_2))
      (hasDeg_smul c4 hLA))
      (hasDeg_smul c5 hA0_2)
  have h2_deg : ∀ c0 c1 c2,
      HasDeg 1 (fun w => c0 + c1 * L0w w + c2 * A0w w) := fun c0 c1 c2 =>
    hasDeg_add (hasDeg_add (hc1 c0) (hasDeg_smul c1 hL0)) (hasDeg_smul c2 hA0)
  have hEval (w k : ℤ) :
      6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (av0 + av1 * w + k) =
        let L := L0w w + k * dL
        let A := A0w w + k * dA
        if reg = 1 then
          6 * A * (A + 6) * L + 3 * step * (2 * A + 6) * L * (L - 1) +
          step * step * L * (L - 1) * (2 * L - 1)
        else
          36 * (QC12 - J12) * ((2 * A + 6 - 6 * (QC12 - J12)) * L + step * L * (L - 1)) := by
    rw [yPolyZ_six_mul]
    have hLe : (by0 + by1 * w + by2 * (av0 + av1 * w + k)) -
        (ay0 + ay1 * w + ay2 * (av0 + av1 * w + k)) = L0w w + k * dL := by
      dsimp only [L0w, dL]; ring
    have hAe : (L0 + Lw * w + Lv * (av0 + av1 * w + k) -
        step * (by0 + by1 * w + by2 * (av0 + av1 * w + k) - 1)) - 6 * J12 = A0w w + k * dA := by
      dsimp only [A0w, dA]; ring
    dsimp only; rw [hLe, hAe]
  have hln_eq (w : ℤ) : (bv0 + bv1 * w) - (av0 + av1 * w) = lnW w := by dsimp only [lnW]; ring
  set g0w : ℤ → ℤ := fun w => 6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (av0 + av1 * w)
  set g1w : ℤ → ℤ := fun w => 6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (av0 + av1 * w + 1)
  set g2w : ℤ → ℤ := fun w => 6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (av0 + av1 * w + 2)
  set g3w : ℤ → ℤ := fun w => 6 * yPolyZ L0 Lw Lv step ay0 ay1 ay2 by0 by1 by2 reg w (av0 + av1 * w + 3)
  have hg0 : HasDeg 3 g0w := by
    by_cases hr : reg = 1
    · convert h0_deg 0 (step * step - 18 * step) 0 (18 * step - 3 * step * step)
        (36 - 6 * step) 0 (2 * step * step) (6 * step) 6 using 1
      funext w; have h := hEval w 0; simp only [hr, ite_true, zero_mul, add_zero] at h
      change g0w w = _; dsimp only [g0w]; rw [hr, h]; ring
    · convert h0_deg 0 (36 * (QC12 - J12) * (6 - 6 * (QC12 - J12) - step)) 0
        (36 * (QC12 - J12) * step) (72 * (QC12 - J12)) 0 0 0 0 using 1
      funext w; have h := hEval w 0; simp only [hr, ite_false, zero_mul, add_zero] at h
      change g0w w = _; dsimp only [g0w]; rw [h]; ring
  have hg1 : HasDeg 2 (fun w => g1w w - g0w w) := by
    by_cases hr : reg = 1
    · convert h1_deg
        (6 * dA * dA * dL + 36 * dA * dL + 6 * step * dA * dL * dL - 6 * step * dA * dL +
          18 * step * dL * dL - 18 * step * dL + 2 * step * step * dL * dL * dL -
          3 * step * step * dL * dL + step * step * dL)
        (6 * dA * dA + 36 * dA + 12 * step * dA * dL - 6 * step * dA + 36 * step * dL -
          6 * step * step * dL + 6 * step * step * dL * dL)
        (12 * dA * dL + 36 * dL + 6 * step * dL * dL - 6 * step * dL)
        (6 * step * dA + 6 * step * step * dL)
        (12 * dA + 12 * step * dL)
        (6 * dL) using 1
      funext w
      have h0 := hEval w 0; have h1 := hEval w 1
      simp only [hr, ite_true, zero_mul, add_zero, one_mul] at h0 h1
      change g1w w - g0w w = _; dsimp only [g0w, g1w]; rw [hr, h0, h1]; ring
    · convert h1_deg
        (36 * (QC12 - J12) * (2 * dA * dL + (6 - 6 * (QC12 - J12)) * dL + step * dL * dL - step * dL))
        (36 * (QC12 - J12) * (2 * dA + 2 * step * dL))
        (36 * (QC12 - J12) * (2 * dL)) 0 0 0 using 1
      funext w
      have h0 := hEval w 0; have h1 := hEval w 1
      simp only [hr, ite_false, zero_mul, add_zero, one_mul] at h0 h1
      change g1w w - g0w w = _; dsimp only [g0w, g1w]; rw [h0, h1]; ring
  have hg2 : HasDeg 1 (fun w => g2w w - 2 * g1w w + g0w w) := by
    by_cases hr : reg = 1
    · convert h2_deg
        (36 * dA * dA * dL + 72 * dA * dL + 36 * step * dA * dL * dL - 12 * step * dA * dL +
          36 * step * dL * dL + 12 * step * step * dL * dL * dL - 6 * step * step * dL * dL)
        (12 * dA * dA + 24 * step * dA * dL + 12 * step * step * dL * dL)
        (24 * dA * dL + 12 * step * dL * dL) using 1
      funext w
      have h0 := hEval w 0; have h1 := hEval w 1; have h2 := hEval w 2
      simp only [hr, ite_true, zero_mul, add_zero, one_mul] at h0 h1 h2
      change g2w w - 2 * g1w w + g0w w = _; dsimp only [g0w, g1w, g2w]; rw [hr, h0, h1, h2]; ring
    · convert h2_deg
        (36 * (QC12 - J12) * (4 * dA * dL + 2 * step * dL * dL)) 0 0 using 1
      funext w
      have h0 := hEval w 0; have h1 := hEval w 1; have h2 := hEval w 2
      simp only [hr, ite_false, zero_mul, add_zero, one_mul] at h0 h1 h2
      change g2w w - 2 * g1w w + g0w w = _; dsimp only [g0w, g1w, g2w]; rw [h0, h1, h2]; ring
  have hg3 : HasDeg 0 (fun w => g3w w - 3 * g2w w + 3 * g1w w - g0w w) := by
    by_cases hr : reg = 1
    · convert hasDeg_const (36 * dA * dA * dL + 36 * step * dA * dL * dL + 12 * step * step * dL * dL * dL) using 1
      funext w
      have h0 := hEval w 0; have h1 := hEval w 1; have h2 := hEval w 2; have h3 := hEval w 3
      simp only [hr, ite_true, zero_mul, add_zero, one_mul] at h0 h1 h2 h3
      change g3w w - 3 * g2w w + 3 * g1w w - g0w w = _; dsimp only [g0w, g1w, g2w, g3w]; rw [hr, h0, h1, h2, h3]; ring
    · convert hasDeg_const 0 using 1
      funext w
      have h0 := hEval w 0; have h1 := hEval w 1; have h2 := hEval w 2; have h3 := hEval w 3
      simp only [hr, ite_false, zero_mul, add_zero, one_mul] at h0 h1 h2 h3
      change g3w w - 3 * g2w w + 3 * g1w w - g0w w = _; dsimp only [g0w, g1w, g2w, g3w]; rw [h0, h1, h2, h3]; ring
  have ht0 : HasDeg 4 (fun w => 24 * g0w w * lnW w) :=
    hasDeg_mul 4 3 1 rfl (hasDeg_smul 24 hg0) hlnW
  have ht1 : HasDeg 4 (fun w => 12 * (g1w w - g0w w) * lnW w * (lnW w - 1)) :=
    hasDeg_mul 4 3 1 rfl (hasDeg_mul 3 2 1 rfl (hasDeg_smul 12 hg1) hlnW) hlnW1
  have ht2 : HasDeg 4 (fun w => 4 * (g2w w - 2 * g1w w + g0w w) * lnW w * (lnW w - 1) * (lnW w - 2)) :=
    hasDeg_mul 4 3 1 rfl (hasDeg_mul 3 2 1 rfl (hasDeg_mul 2 1 1 rfl (hasDeg_smul 4 hg2) hlnW) hlnW1) hlnW2
  have ht3 : HasDeg 4 (fun w => (g3w w - 3 * g2w w + 3 * g1w w - g0w w) * lnW w * (lnW w - 1) * (lnW w - 2) * (lnW w - 3)) :=
    hasDeg_mul 4 3 1 rfl (hasDeg_mul 3 2 1 rfl (hasDeg_mul 2 1 1 rfl (hasDeg_mul 1 0 1 rfl hg3 hlnW) hlnW1) hlnW2) hlnW3
  have htot := hasDeg_add (hasDeg_add (hasDeg_add ht0 ht1) ht2) ht3
  convert htot using 1
  funext w
  dsimp only [g0w, g1w, g2w, g3w]
  rw [hln_eq w]

-- Pure-Nat prism bound evaluator + BSP tree checker!
def ySumNat (aBot step ln reg : ℕ) : ℕ :=
  if reg == 1 then
    let s1 := ln * (ln - 1) / 2
    let s2 := ln * (ln - 1) * (2 * ln - 1) / 6
    aBot * (aBot + 6) * ln + step * (2 * aBot + 6) * s1 + step * step * s2
  else
    let s1 := ln * (ln - 1) / 2
    let base := 2 * aBot + 6 - 32178 -- 6 * (10542 - 5179) = 32178
    32178 * (base * ln + 2 * step * s1)

theorem ySumNat_eq_yPolyZ (L0 Lw Lv ay0 ay1 ay2 by0 by1 by2 w v : ℤ) (step reg : ℕ)
    (hln : ay0 + ay1 * w + ay2 * v ≤ by0 + by1 * w + by2 * v)
    (hreg : reg = 1 ∨ reg = 2)
    (hbot : ay0 + ay1 * w + ay2 * v < by0 + by1 * w + by2 * v →
      (reg = 1 → 6 * J12 ≤ L0 + Lw * w + Lv * v - (step : ℤ) * (by0 + by1 * w + by2 * v - 1)) ∧
      (reg = 2 → 6 * QC12 ≤ L0 + Lw * w + Lv * v - (step : ℤ) * (by0 + by1 * w + by2 * v - 1))) :
    let ln := ((by0 + by1 * w + by2 * v) - (ay0 + ay1 * w + ay2 * v)).toNat
    let aBot := ((L0 + Lw * w + Lv * v - (step : ℤ) * (by0 + by1 * w + by2 * v - 1)) - 6 * J12).toNat
    (ySumNat aBot step ln reg : ℤ) =
      yPolyZ L0 Lw Lv (step : ℤ) ay0 ay1 ay2 by0 by1 by2 reg w v := by
  dsimp only
  set lnZ := (by0 + by1 * w + by2 * v) - (ay0 + ay1 * w + ay2 * v)
  set ln := lnZ.toNat
  have hln_eq : (ln : ℤ) = lnZ := by omega
  by_cases h0 : ln = 0
  · have hln0 : (by0 + by1 * w + by2 * v) - (ay0 + ay1 * w + ay2 * v) = 0 := by omega
    unfold ySumNat yPolyZ
    rw [h0]
    rcases hreg with rfl | rfl
    · simp only [show (1 == 1) = true by rfl, ite_true, hln0, Nat.zero_sub, mul_zero,
        Nat.zero_div, add_zero, Nat.cast_zero, zero_mul, Int.zero_ediv]
    · simp only [show (2 == 1) = false by rfl, show (2 = 1) ↔ False by decide, ite_false, hln0,
        Nat.zero_sub, mul_zero, Nat.zero_div, add_zero, zero_mul]; rfl
  · have hlt : ay0 + ay1 * w + ay2 * v < by0 + by1 * w + by2 * v := by omega
    obtain ⟨hb1, hb2⟩ := hbot hlt
    set aBotZ := (L0 + Lw * w + Lv * v - (step : ℤ) * (by0 + by1 * w + by2 * v - 1)) - 6 * J12
    have haBot_nn : 0 ≤ aBotZ := by
      rcases hreg with rfl | rfl
      · have := hb1 rfl; omega
      · have := hb2 rfl; omega
    have haBot_eq : (aBotZ.toNat : ℤ) = aBotZ := by omega
    suffices h6 : 6 * (ySumNat aBotZ.toNat step ln reg : ℤ) =
        6 * yPolyZ L0 Lw Lv (step : ℤ) ay0 ay1 ay2 by0 by1 by2 reg w v by omega
    rw [yPolyZ_six_mul]
    rcases hreg with rfl | rfl
    · unfold ySumNat
      simp only [show (1 == 1) = true by rfl, ite_true]
      have hd2 := dvd2_nat ln
      have hd6 := dvd6_sq_nat ln
      set s1 := ln * (ln - 1) / 2
      set s2 := ln * (ln - 1) * (2 * ln - 1) / 6
      have e2 : (2 : ℤ) * (s1 : ℤ) = lnZ * (lnZ - 1) := by
        have h := Nat.mul_div_cancel' hd2
        have hZ : (2 : ℤ) * (s1 : ℤ) = ((ln * (ln - 1) : ℕ) : ℤ) := by exact_mod_cast h
        rw [hZ, ← hln_eq]; cases ln with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; push_cast; ring
      have e6 : (6 : ℤ) * (s2 : ℤ) = lnZ * (lnZ - 1) * (2 * lnZ - 1) := by
        have h := Nat.mul_div_cancel' hd6
        have hZ : (6 : ℤ) * (s2 : ℤ) = ((ln * (ln - 1) * (2 * ln - 1) : ℕ) : ℤ) := by exact_mod_cast h
        rw [hZ, ← hln_eq]; cases ln with | zero => omega | succ m =>
          simp only [Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; push_cast; ring
      change 6 * ((aBotZ.toNat * (aBotZ.toNat + 6) * ln + step * (2 * aBotZ.toNat + 6) * s1 +
        step * step * s2 : ℕ) : ℤ) =
        6 * aBotZ * (aBotZ + 6) * lnZ + 3 * (step : ℤ) * (2 * aBotZ + 6) * lnZ * (lnZ - 1) +
        (step : ℤ) * (step : ℤ) * lnZ * (lnZ - 1) * (2 * lnZ - 1)
      push_cast
      rw [haBot_eq, hln_eq]
      linear_combination (3 * (step : ℤ) * (2 * aBotZ + 6)) * e2 + ((step : ℤ) * (step : ℤ)) * e6
    · unfold ySumNat
      simp only [show (2 == 1) = false by rfl]
      have hsub : 32178 ≤ 2 * aBotZ.toNat + 6 := by have := hb2 rfl; omega
      have hd2 := dvd2_nat ln
      set s1 := ln * (ln - 1) / 2
      set dsub := 2 * aBotZ.toNat + 6 - 32178
      have e2 : (2 : ℤ) * (s1 : ℤ) = lnZ * (lnZ - 1) := by
        have h := Nat.mul_div_cancel' hd2
        have hZ : (2 : ℤ) * (s1 : ℤ) = ((ln * (ln - 1) : ℕ) : ℤ) := by exact_mod_cast h
        rw [hZ, ← hln_eq]; cases ln with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; push_cast; ring
      have hsubCast : (dsub : ℤ) = 2 * aBotZ + 6 - 32178 := by
        dsimp only [dsub]; rw [Nat.cast_sub hsub]; push_cast; rw [haBot_eq]
      change 6 * ((32178 * (dsub * ln + 2 * step * s1) : ℕ) : ℤ) =
        36 * (QC12 - J12) * ((2 * aBotZ + 6 - 6 * (QC12 - J12)) * lnZ + (step : ℤ) * lnZ * (lnZ - 1))
      push_cast
      rw [hsubCast, hln_eq]
      linear_combination (36 * (10542 - 5179) * (step : ℤ)) * e2

-- Tri36 pointwise evaluation in (rf, rc, w, v, y) coordinates
def tri12_36 (rf rc : ℕ) (w v y : ℤ) : ℤ :=
  if h : 0 ≤ w ∧ 0 ≤ v ∧ 0 ≤ y ∧
      16 * w.toNat + rf ≤ 1726 ∧
      3 * (16 * w.toNat + rf) + 2 * (8 * v.toNat + rc) + y.toNat ≤ 5179 then
    let f := 16 * w.toNat + rf
    let c := 8 * v.toNat + rc
    let b := 5179 - 3 * f - 2 * c - y.toNat
    36 * triangle12 (⟨f, by omega⟩, ⟨c, by omega⟩, ⟨b, by omega⟩)
  else 0

def prismSumTri (rf rc : ℕ) (w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 : ℤ) : ℤ :=
  ∑ w ∈ Icc w0 w1,
    ∑ v ∈ Ico (av0 + av1 * w) (bv0 + bv1 * w),
      ∑ y ∈ Ico (ay0 + ay1 * w + ay2 * v) (by0 + by1 * w + by2 * v),
        tri12_36 rf rc w v y

-- Exact 128-class bijection: 36 * ∑ z : Column12, triangle12 z = ∑ rf : Fin 16, ∑ rc : Fin 8, rootPrismSum rf rc
def rootPrismSum (rf rc : ℕ) : ℤ :=
  let vmax0 : ℤ := ((5179 - 3 * rf - 2 * rc) / 16 : ℕ)
  let wmax : ℤ := (min ((1726 - rf) / 16) ((5179 - 3 * rf - 2 * rc) / 48) : ℕ)
  let Y0 : ℤ := (5179 - 3 * rf - 2 * rc : ℕ)
  prismSumTri rf rc 0 wmax 0 0 (vmax0 + 1) (-3) 0 0 0 (Y0 + 1) (-48) (-16)

private def activeCol12 : Finset Column12 :=
  univ.filter fun z => (columnPoint12 z).index ≤ 5179

private def idxSet12 : Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℤ, Σ _ : ℤ, ℤ) :=
  (range 16).sigma fun rf =>
    (range 8).sigma fun rc =>
      (Icc (0 : ℤ) ((min ((1726 - rf) / 16) ((5179 - 3 * rf - 2 * rc) / 48) : ℕ) : ℤ)).sigma fun w =>
        (Ico (0 : ℤ) ((((5179 - 3 * rf - 2 * rc) / 16 : ℕ) : ℤ) + 1 + (-3) * w)).sigma fun v =>
          Ico (0 : ℤ) (((5179 - 3 * rf - 2 * rc : ℕ) : ℤ) + 1 + (-48) * w + (-16) * v)

private theorem sum_active_bijection
    (A : Finset Column12)
    (I : Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℤ, Σ _ : ℤ, ℤ))
    (hA : ∀ z, z ∈ A ↔ (columnPoint12 z).index ≤ 5179)
    (hI : ∀ t, t ∈ I ↔
      t.1 < 16 ∧ t.2.1 < 8 ∧
      (0 : ℤ) ≤ t.2.2.1 ∧ t.2.2.1 ≤ ((min ((1726 - t.1) / 16) ((5179 - 3 * t.1 - 2 * t.2.1) / 48) : ℕ) : ℤ) ∧
      (0 : ℤ) ≤ t.2.2.2.1 ∧ t.2.2.2.1 < (((5179 - 3 * t.1 - 2 * t.2.1) / 16 : ℕ) : ℤ) + 1 + (-3) * t.2.2.1 ∧
      (0 : ℤ) ≤ t.2.2.2.2 ∧ t.2.2.2.2 < ((5179 - 3 * t.1 - 2 * t.2.1 : ℕ) : ℤ) + 1 + (-48) * t.2.2.1 + (-16) * t.2.2.2.1) :
    (∑ z ∈ A, 36 * triangle12 z) =
      ∑ t ∈ I, tri12_36 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
  refine sum_nbij'
    (fun z =>
      let p := columnPoint12 z
      ⟨p.f % 16, p.c % 8, (p.f / 16 : ℕ), (p.c / 8 : ℕ), (5179 - p.index : ℕ)⟩)
    (fun t =>
      let f := 16 * t.2.2.1.toNat + t.1
      let c := 8 * t.2.2.2.1.toNat + t.2.1
      let b := 5179 - 3 * f - 2 * c - t.2.2.2.2.toNat
      if h : f ≤ 1726 ∧ c ≤ 2589 ∧ b ≤ 5179 then (⟨f, by omega⟩, ⟨c, by omega⟩, ⟨b, by omega⟩) else default)
    ?_ ?_ ?_ ?_ ?_
  · intro z hz
    have hidx := (hA z).mp hz
    have hf := z.1.isLt
    have hc := z.2.1.isLt
    have hb := z.2.2.isLt
    rw [hI]
    dsimp only [columnPoint12, Triple12.index] at hidx ⊢
    refine ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), by omega, ?_, by omega, by omega, by omega, by omega⟩
    have : z.1.val / 16 ≤ (1726 - z.1.val % 16) / 16 := by omega
    have : z.1.val / 16 ≤ (5179 - 3 * (z.1.val % 16) - 2 * (z.2.1.val % 8)) / 48 := by omega
    omega
  · intro t ht
    rcases t with ⟨rf, rc, w, v, y⟩
    obtain ⟨hrf, hrc, hw0, hw1, hv0, hv1, hy0, hy1⟩ := (hI _).mp ht
    dsimp only at hrf hrc hw0 hw1 hv0 hv1 hy0 hy1
    have hw1a : w.toNat ≤ (1726 - rf) / 16 := by
      have : w ≤ (((1726 - rf) / 16 : ℕ) : ℤ) := hw1.trans (by exact_mod_cast Nat.min_le_left _ _)
      omega
    have hw1b : w.toNat ≤ (5179 - 3 * rf - 2 * rc) / 48 := by
      have : w ≤ (((5179 - 3 * rf - 2 * rc) / 48 : ℕ) : ℤ) := hw1.trans (by exact_mod_cast Nat.min_le_right _ _)
      omega
    have hw_eq : (w.toNat : ℤ) = w := by omega
    have hv_eq : (v.toNat : ℤ) = v := by omega
    have hy_eq : (y.toNat : ℤ) = y := by omega
    have h32 : 3 * (16 * w.toNat + rf) + 2 * (8 * v.toNat + rc) + y.toNat ≤ 5179 := by omega
    have hcond : 16 * w.toNat + rf ≤ 1726 ∧ 8 * v.toNat + rc ≤ 2589 ∧
        5179 - 3 * (16 * w.toNat + rf) - 2 * (8 * v.toNat + rc) - y.toNat ≤ 5179 := by omega
    dsimp only; split_ifs
    rw [hA]
    dsimp only [columnPoint12, Triple12.index]; omega
  · intro z hz
    have hidx := (hA z).mp hz
    have hf := z.1.isLt
    have hc := z.2.1.isLt
    have hb := z.2.2.isLt
    dsimp only
    split_ifs with hcond
    · rcases z with ⟨⟨fz, hfz⟩, ⟨cz, hcz⟩, ⟨bz, hbz⟩⟩
      dsimp only [columnPoint12, Triple12.index] at hidx ⊢
      simp only [Int.toNat_natCast]
      apply Prod.ext
      · apply Fin.ext; dsimp only; omega
      · apply Prod.ext
        · apply Fin.ext; dsimp only; omega
        · apply Fin.ext; dsimp only; omega
    · exfalso; apply hcond
      dsimp only [columnPoint12, Triple12.index] at hidx ⊢
      simp only [Int.toNat_natCast]
      omega
  · intro t ht
    rcases t with ⟨rf, rc, w, v, y⟩
    obtain ⟨hrf, hrc, hw0, hw1, hv0, hv1, hy0, hy1⟩ := (hI _).mp ht
    dsimp only at hrf hrc hw0 hw1 hv0 hv1 hy0 hy1
    have hw1a : w.toNat ≤ (1726 - rf) / 16 := by
      have : w ≤ (((1726 - rf) / 16 : ℕ) : ℤ) := hw1.trans (by exact_mod_cast Nat.min_le_left _ _)
      omega
    have hw1b : w.toNat ≤ (5179 - 3 * rf - 2 * rc) / 48 := by
      have : w ≤ (((5179 - 3 * rf - 2 * rc) / 48 : ℕ) : ℤ) := hw1.trans (by exact_mod_cast Nat.min_le_right _ _)
      omega
    have hw_eq : (w.toNat : ℤ) = w := by omega
    have hv_eq : (v.toNat : ℤ) = v := by omega
    have hy_eq : (y.toNat : ℤ) = y := by omega
    have h32 : 3 * (16 * w.toNat + rf) + 2 * (8 * v.toNat + rc) + y.toNat ≤ 5179 := by omega
    have hcond : 16 * w.toNat + rf ≤ 1726 ∧ 8 * v.toNat + rc ≤ 2589 ∧
        5179 - 3 * (16 * w.toNat + rf) - 2 * (8 * v.toNat + rc) - y.toNat ≤ 5179 := by omega
    dsimp only; split_ifs
    dsimp only [columnPoint12, Triple12.index]
    have e1 : (16 * w.toNat + rf) % 16 = rf := by omega
    have e2 : (8 * v.toNat + rc) % 8 = rc := by omega
    have e3 : (((16 * w.toNat + rf) / 16 : ℕ) : ℤ) = w := by omega
    have e4 : (((8 * v.toNat + rc) / 8 : ℕ) : ℤ) = v := by omega
    have e5 : ((5179 - (5179 - 3 * (16 * w.toNat + rf) - 2 * (8 * v.toNat + rc) - y.toNat +
        2 * (8 * v.toNat + rc) + 3 * (16 * w.toNat + rf)) : ℕ) : ℤ) = y := by omega
    rw [e1, e2, e3, e4, e5]
  · intro z hz
    have hidx := (hA z).mp hz
    have hf := z.1.isLt
    have hc := z.2.1.isLt
    have hb := z.2.2.isLt
    dsimp only; unfold tri12_36
    split_ifs with hok
    · apply congrArg (fun u => (36 : ℤ) * triangle12 u)
      rcases z with ⟨⟨fz, hfz⟩, ⟨cz, hcz⟩, ⟨bz, hbz⟩⟩
      dsimp only [columnPoint12, Triple12.index] at hidx ⊢
      simp only [Int.toNat_natCast]
      apply Prod.ext
      · apply Fin.ext; dsimp only; omega
      · apply Prod.ext
        · apply Fin.ext; dsimp only; omega
        · apply Fin.ext; dsimp only; omega
    · exfalso; apply hok
      dsimp only [columnPoint12, Triple12.index] at hidx ⊢
      simp only [Int.toNat_natCast]
      omega

theorem sum_triangle12_36_eq :
    36 * (∑ z : Column12, triangle12 z) =
      ∑ rf ∈ range 16, ∑ rc ∈ range 8, rootPrismSum rf rc := by
  have hact : 36 * (∑ z : Column12, triangle12 z) = ∑ z ∈ activeCol12, 36 * triangle12 z := by
    rw [mul_sum, ← sum_filter_add_sum_filter_not univ (fun z : Column12 => (columnPoint12 z).index ≤ 5179)]
    have hz : (∑ z ∈ univ.filter (fun z : Column12 => ¬ (columnPoint12 z).index ≤ 5179), 36 * triangle12 z) = 0 := by
      apply sum_eq_zero; intro z hz
      have hnot := (mem_filter.mp hz).2
      simp [triangle12, hnot]
    rw [hz, add_zero]; rfl
  have hrhs : (∑ rf ∈ range 16, ∑ rc ∈ range 8, rootPrismSum rf rc) =
      ∑ t ∈ idxSet12, tri12_36 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
    simp only [idxSet12, sum_sigma, rootPrismSum, prismSumTri, zero_add, zero_mul]
  rw [hact, hrhs]
  refine sum_active_bijection activeCol12 idxSet12 ?_ ?_
  · intro z; simp only [activeCol12, mem_filter, mem_univ, true_and]
  · intro t
    simp only [idxSet12, mem_sigma, mem_range, mem_Icc, mem_Ico, and_assoc]

-- BSP Tree representation and verified pure-Nat evaluator!
inductive BspTree
  | leaf (rIdx regime : ℕ) (delta : ℤ) (rLo : ℕ)
  | splitW (wc : ℤ) (lo hi : BspTree)
  | splitV (cv0 cv1 : ℤ) (lo hi : BspTree)
  | splitY (cy0 cy1 cy2 : ℤ) (lo hi : BspTree)

def evalYAt (L0 Lw Lv ay0 ay1 ay2 by0 by1 by2 w v : ℤ) (step reg : ℕ) : ℕ :=
  let ln := ((by0 + by1 * w + by2 * v) - (ay0 + ay1 * w + ay2 * v)).toNat
  let aBot := ((L0 + Lw * w + Lv * v - (step : ℤ) * (by0 + by1 * w + by2 * v - 1)) - 6 * J12).toNat
  ySumNat aBot step ln reg

def evalVAt (L0 Lw Lv av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 w : ℤ) (step reg : ℕ) : ℕ :=
  let vlo := av0 + av1 * w
  let lnv := ((bv0 + bv1 * w) - vlo).toNat
  let g0 := evalYAt L0 Lw Lv ay0 ay1 ay2 by0 by1 by2 w vlo step reg
  let g1 := evalYAt L0 Lw Lv ay0 ay1 ay2 by0 by1 by2 w (vlo + 1) step reg
  let g2 := evalYAt L0 Lw Lv ay0 ay1 ay2 by0 by1 by2 w (vlo + 2) step reg
  let g3 := evalYAt L0 Lw Lv ay0 ay1 ay2 by0 by1 by2 w (vlo + 3) step reg
  newton3Nat g0 g1 g2 g3 lnv

def evalPrismNat (L0 Lw Lv w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 : ℤ) (step reg : ℕ) : ℕ :=
  let lnw := (w1 - w0 + 1).toNat
  let h0 := evalVAt L0 Lw Lv av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 w0 step reg
  let h1 := evalVAt L0 Lw Lv av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 (w0 + 1) step reg
  let h2 := evalVAt L0 Lw Lv av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 (w0 + 2) step reg
  let h3 := evalVAt L0 Lw Lv av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 (w0 + 3) step reg
  let h4 := evalVAt L0 Lw Lv av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 (w0 + 4) step reg
  newton4Nat h0 h1 h2 h3 h4 lnw

-- Check a linear condition on all 4 (w, v)-corners of a trapezoid (with non-empty v-interval check av <= bv)
-- Wait: if av(w0) == bv(w0), shrink w0 -> w0 + 1; if av(w1) == bv(w1), shrink w1 -> w1 - 1!
-- That guarantees `av(w) <= bv(w) - 1` at BOTH endpoints w0 and w1!
-- And for y: check at (w, v, ay) AND (w, v, by - 1) if ay < by at all 4 (w,v) corners;
-- otherwise if ay == by at some corner, check at (w, v, ay) AND (w, v, by) (still valid since ay <= y <= by-1 < by)!
def checkLin3Corners (w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 : ℤ)
    (tightY : Bool) (f : ℤ → ℤ → ℤ → Bool) : Bool :=
  let chkWV (w v : ℤ) : Bool :=
    let y0 := ay0 + ay1 * w + ay2 * v
    let y1 := by0 + by1 * w + by2 * v - (if tightY then 1 else 0)
    f w v y0 && f w v y1
  let chkW (w : ℤ) : Bool :=
    chkWV w (av0 + av1 * w) && chkWV w (bv0 + bv1 * w - 1)
  chkW w0 && chkW w1

def checkLeaf (rf rc rIdx regime : ℕ) (delta : ℤ) (rLo : ℕ)
    (w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 : ℤ) : Option ℕ :=
  if w1 < w0 then some 0
  else
    -- Shrink degenerate w endpoints where av(w) == bv(w)
    let w0' := if av0 + av1 * w0 == bv0 + bv1 * w0 then w0 + 1 else w0
    let w1' := if av0 + av1 * w1 == bv0 + bv1 * w1 then w1 - 1 else w1
    if w1' < w0' then
      -- Check original trapezoid really had av <= bv at w0, w1
      if av0 + av1 * w0 ≤ bv0 + bv1 * w0 && av0 + av1 * w1 ≤ bv0 + bv1 * w1 then some 0 else none
    else
      -- Verify av(w0') < bv(w0') and av(w1') < bv(w1') and av <= bv at w0, w1
      let vOk := decide (av0 + av1 * w0 ≤ bv0 + bv1 * w0) &&
                 decide (av0 + av1 * w1 ≤ bv0 + bv1 * w1) &&
                 decide (av0 + av1 * w0' < bv0 + bv1 * w0') &&
                 decide (av0 + av1 * w1' < bv0 + bv1 * w1')
      if !vOk then none
      else
        -- Verify ay <= by at all 4 corners of [w0', w1']
        let c00 := by0 + by1 * w0' + by2 * (av0 + av1 * w0') - (ay0 + ay1 * w0' + ay2 * (av0 + av1 * w0'))
        let c01 := by0 + by1 * w0' + by2 * (bv0 + bv1 * w0' - 1) - (ay0 + ay1 * w0' + ay2 * (bv0 + bv1 * w0' - 1))
        let c10 := by0 + by1 * w1' + by2 * (av0 + av1 * w1') - (ay0 + ay1 * w1' + ay2 * (av0 + av1 * w1'))
        let c11 := by0 + by1 * w1' + by2 * (bv0 + bv1 * w1' - 1) - (ay0 + ay1 * w1' + ay2 * (bv0 + bv1 * w1' - 1))
        if c00 < 0 || c01 < 0 || c10 < 0 || c11 < 0 then none
        else if c00 == 0 && c01 == 0 && c10 == 0 && c11 == 0 then some 0
        else if hR : rIdx < 7 then
          let r : Fin 7 := ⟨rIdx, hR⟩
          let L0 := rayL0 rf rc r + delta
          let Lw := rayLw r
          let Lv := rayLv r
          let step := rayStep r
          let tightY := true
          let domOk := checkLin3Corners w0' w1' av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 tightY fun w v y =>
            let U := L0 + Lw * w + Lv * v - (step : ℤ) * y
            decide (rayVal rf rc ⟨0, by decide⟩ w v y ≤ U) &&
            decide (rayVal rf rc ⟨1, by decide⟩ w v y ≤ U) &&
            decide (rayVal rf rc ⟨2, by decide⟩ w v y ≤ U) &&
            decide (rayVal rf rc ⟨3, by decide⟩ w v y ≤ U) &&
            decide (rayVal rf rc ⟨4, by decide⟩ w v y ≤ U) &&
            decide (rayVal rf rc ⟨5, by decide⟩ w v y ≤ U) &&
            decide (rayVal rf rc ⟨6, by decide⟩ w v y ≤ U)
          if !domOk then none
          else if regime == 0 then
            let reg0Ok := checkLin3Corners w0' w1' av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 tightY fun w v y =>
              decide (L0 + Lw * w + Lv * v - (step : ℤ) * y ≤ 6 * J12 + 5)
            if reg0Ok then some 0 else none
          else if regime == 1 then
            let reg1Ok := checkLin3Corners w0' w1' av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 tightY fun w v y =>
              decide (6 * J12 ≤ L0 + Lw * w + Lv * v - (step : ℤ) * y)
            if reg1Ok then
              some (evalPrismNat L0 Lw Lv w0' w1' av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 step 1)
            else none
          else if regime == 2 then
            if hLo : rLo < 7 then
              let rl : Fin 7 := ⟨rLo, hLo⟩
              let reg2Ok := checkLin3Corners w0' w1' av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 tightY fun w v y =>
                decide (6 * QC12 ≤ rayVal rf rc rl w v y - raySlack rl)
              if reg2Ok then
                some (evalPrismNat L0 Lw Lv w0' w1' av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 step 2)
              else none
            else none
          else none
        else none

def evalBsp (rf rc : ℕ) (w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 : ℤ) : BspTree → Option ℕ
  | .leaf rIdx regime delta rLo =>
      checkLeaf rf rc rIdx regime delta rLo w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2
  | .splitW wc lo hi =>
      if decide (w0 ≤ wc) && decide (wc < w1) then
        match evalBsp rf rc w0 wc av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 lo,
              evalBsp rf rc (wc + 1) w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 hi with
        | some s1, some s2 => some (s1 + s2)
        | _, _ => none
      else none
  | .splitV cv0 cv1 lo hi =>
      let ok := decide (w0 ≤ w1) &&
                decide (av0 + av1 * w0 ≤ cv0 + cv1 * w0) &&
                decide (cv0 + cv1 * w0 ≤ bv0 + bv1 * w0) &&
                decide (av0 + av1 * w1 ≤ cv0 + cv1 * w1) &&
                decide (cv0 + cv1 * w1 ≤ bv0 + bv1 * w1)
      if ok then
        match evalBsp rf rc w0 w1 av0 av1 cv0 cv1 ay0 ay1 ay2 by0 by1 by2 lo,
              evalBsp rf rc w0 w1 cv0 cv1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 hi with
        | some s1, some s2 => some (s1 + s2)
        | _, _ => none
      else none
  | .splitY cy0 cy1 cy2 lo hi =>
      if w1 < w0 then some 0
      else
        let w0' := if av0 + av1 * w0 == bv0 + bv1 * w0 then w0 + 1 else w0
        let w1' := if av0 + av1 * w1 == bv0 + bv1 * w1 then w1 - 1 else w1
        if w1' < w0' then
          if av0 + av1 * w0 ≤ bv0 + bv1 * w0 && av0 + av1 * w1 ≤ bv0 + bv1 * w1 then some 0 else none
        else
          let chk (w v : ℤ) : Bool :=
            decide (ay0 + ay1 * w + ay2 * v ≤ cy0 + cy1 * w + cy2 * v) &&
            decide (cy0 + cy1 * w + cy2 * v ≤ by0 + by1 * w + by2 * v)
          let ok := decide (av0 + av1 * w0 ≤ bv0 + bv1 * w0) &&
                    decide (av0 + av1 * w1 ≤ bv0 + bv1 * w1) &&
                    decide (av0 + av1 * w0' < bv0 + bv1 * w0') &&
                    decide (av0 + av1 * w1' < bv0 + bv1 * w1') &&
                    chk w0' (av0 + av1 * w0') && chk w0' (bv0 + bv1 * w0' - 1) &&
                    chk w1' (av0 + av1 * w1') && chk w1' (bv0 + bv1 * w1' - 1)
          if ok then
            match evalBsp rf rc w0' w1' av0 av1 bv0 bv1 ay0 ay1 ay2 cy0 cy1 cy2 lo,
                  evalBsp rf rc w0' w1' av0 av1 bv0 bv1 cy0 cy1 cy2 by0 by1 by2 hi with
            | some s1, some s2 => some (s1 + s2)
            | _, _ => none
          else none

-- Soundness of checkLin3Corners (for both tightY = true and tightY = false!)
private theorem lin3_le_of_corners_loose {a b c d w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 w v y : ℤ}
    (hw0 : w0 ≤ w) (hw1 : w ≤ w1)
    (hv0 : av0 + av1 * w ≤ v) (hv1 : v ≤ bv0 + bv1 * w - 1)
    (hy0 : ay0 + ay1 * w + ay2 * v ≤ y) (hy1 : y ≤ by0 + by1 * w + by2 * v)
    (h000 : a + b * w0 + c * (av0 + av1 * w0) + d * (ay0 + ay1 * w0 + ay2 * (av0 + av1 * w0)) ≤ 0)
    (h001 : a + b * w0 + c * (av0 + av1 * w0) + d * (by0 + by1 * w0 + by2 * (av0 + av1 * w0)) ≤ 0)
    (h010 : a + b * w0 + c * (bv0 + bv1 * w0 - 1) + d * (ay0 + ay1 * w0 + ay2 * (bv0 + bv1 * w0 - 1)) ≤ 0)
    (h011 : a + b * w0 + c * (bv0 + bv1 * w0 - 1) + d * (by0 + by1 * w0 + by2 * (bv0 + bv1 * w0 - 1)) ≤ 0)
    (h100 : a + b * w1 + c * (av0 + av1 * w1) + d * (ay0 + ay1 * w1 + ay2 * (av0 + av1 * w1)) ≤ 0)
    (h101 : a + b * w1 + c * (av0 + av1 * w1) + d * (by0 + by1 * w1 + by2 * (av0 + av1 * w1)) ≤ 0)
    (h110 : a + b * w1 + c * (bv0 + bv1 * w1 - 1) + d * (ay0 + ay1 * w1 + ay2 * (bv0 + bv1 * w1 - 1)) ≤ 0)
    (h111 : a + b * w1 + c * (bv0 + bv1 * w1 - 1) + d * (by0 + by1 * w1 + by2 * (bv0 + bv1 * w1 - 1)) ≤ 0) :
    a + b * w + c * v + d * y ≤ 0 := by
  have hlo : a + b * w + c * v + d * (ay0 + ay1 * w + ay2 * v) ≤ 0 := by
    have := lin2_le_of_corners (a := a + d * ay0) (b := b + d * ay1) (c := c + d * ay2)
      hw0 hw1 hv0 hv1 (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  have hhi : a + b * w + c * v + d * (by0 + by1 * w + by2 * v) ≤ 0 := by
    have := lin2_le_of_corners (a := a + d * by0) (b := b + d * by1) (c := c + d * by2)
      hw0 hw1 hv0 hv1 (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  have := lin1_le_of_ends (a := a + b * w + c * v) (b := d) hy0 hy1 (by linarith) (by linarith)
  linarith

private theorem checkLin3Corners_sound {a b c d w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 : ℤ}
    {tightY : Bool}
    (h : checkLin3Corners w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 tightY
      (fun w v y => decide (a + b * w + c * v + d * y ≤ 0)) = true)
    {w v y : ℤ} (hw0 : w0 ≤ w) (hw1 : w ≤ w1)
    (hv0 : av0 + av1 * w ≤ v) (hv1 : v ≤ bv0 + bv1 * w - 1)
    (hy0 : ay0 + ay1 * w + ay2 * v ≤ y) (hy1 : y ≤ by0 + by1 * w + by2 * v - 1) :
    a + b * w + c * v + d * y ≤ 0 := by
  unfold checkLin3Corners at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  cases tightY with
  | true =>
    simp only [ite_true] at h
    exact lin3_le_of_corners_tight hw0 hw1 hv0 hv1 hy0 hy1
      h.1.1.1 h.1.1.2 h.1.2.1 h.1.2.2 h.2.1.1 h.2.1.2 h.2.2.1 h.2.2.2
  | false =>
    simp only [show (if false = true then (1 : ℤ) else 0) = 0 from rfl, sub_zero] at h
    exact lin3_le_of_corners_loose hw0 hw1 hv0 hv1 hy0 (by omega)
      h.1.1.1 h.1.1.2 h.1.2.1 h.1.2.2 h.2.1.1 h.2.1.2 h.2.2.1 h.2.2.2

private theorem checkLin3Corners_and {w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 : ℤ}
    {tightY : Bool} {f g : ℤ → ℤ → ℤ → Bool}
    (h : checkLin3Corners w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 tightY
      (fun w v y => f w v y && g w v y) = true) :
    checkLin3Corners w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 tightY f = true ∧
    checkLin3Corners w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 tightY g = true := by
  unfold checkLin3Corners at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  tauto

private theorem checkLin3Corners_mono {w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 : ℤ}
    {tightY : Bool} {f g : ℤ → ℤ → ℤ → Bool}
    (hfg : ∀ w v y, f w v y = true → g w v y = true)
    (h : checkLin3Corners w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 tightY f = true) :
    checkLin3Corners w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 tightY g = true := by
  unfold checkLin3Corners at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨hfg _ _ _ h.1.1.1, hfg _ _ _ h.1.1.2⟩, ⟨hfg _ _ _ h.1.2.1, hfg _ _ _ h.1.2.2⟩⟩,
         ⟨⟨hfg _ _ _ h.2.1.1, hfg _ _ _ h.2.1.2⟩, ⟨hfg _ _ _ h.2.2.1, hfg _ _ _ h.2.2.2⟩⟩⟩

private theorem shrinkW_eq (rf rc : ℕ) (w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 : ℤ)
    (hle : w0 ≤ w1)
    (_hv0 : av0 + av1 * w0 ≤ bv0 + bv1 * w0) (_hv1 : av0 + av1 * w1 ≤ bv0 + bv1 * w1) :
    let w0' := if av0 + av1 * w0 == bv0 + bv1 * w0 then w0 + 1 else w0
    let w1' := if av0 + av1 * w1 == bv0 + bv1 * w1 then w1 - 1 else w1
    prismSumTri rf rc w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 =
      prismSumTri rf rc w0' w1' av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 := by
  dsimp only
  unfold prismSumTri
  have hzero (w : ℤ) (heq : av0 + av1 * w = bv0 + bv1 * w) :
      (∑ v ∈ Ico (av0 + av1 * w) (bv0 + bv1 * w),
        ∑ y ∈ Ico (ay0 + ay1 * w + ay2 * v) (by0 + by1 * w + by2 * v),
          tri12_36 rf rc w v y) = 0 := by rw [heq, Ico_self, sum_empty]
  have h1 : (∑ w ∈ Icc w0 w1,
      ∑ v ∈ Ico (av0 + av1 * w) (bv0 + bv1 * w),
        ∑ y ∈ Ico (ay0 + ay1 * w + ay2 * v) (by0 + by1 * w + by2 * v), tri12_36 rf rc w v y) =
      ∑ w ∈ Icc (if av0 + av1 * w0 == bv0 + bv1 * w0 then w0 + 1 else w0) w1,
        ∑ v ∈ Ico (av0 + av1 * w) (bv0 + bv1 * w),
          ∑ y ∈ Ico (ay0 + ay1 * w + ay2 * v) (by0 + by1 * w + by2 * v), tri12_36 rf rc w v y := by
    by_cases he : av0 + av1 * w0 = bv0 + bv1 * w0
    · simp only [he, beq_self_eq_true, ite_true]
      have hins : Icc w0 w1 = insert w0 (Icc (w0 + 1) w1) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hins, sum_insert (by simp only [mem_Icc]; omega), hzero w0 he, zero_add]
    · simp only [beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ite_false]
  rw [h1]
  set w0' := if av0 + av1 * w0 == bv0 + bv1 * w0 then w0 + 1 else w0
  by_cases he : av0 + av1 * w1 = bv0 + bv1 * w1
  · simp only [he, beq_self_eq_true, ite_true]
    by_cases hlt : w0' ≤ w1
    · have hins : Icc w0' w1 = insert w1 (Icc w0' (w1 - 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hins, sum_insert (by simp only [mem_Icc]; omega), hzero w1 he, zero_add]
    · have e1 : Icc w0' w1 = ∅ := Icc_eq_empty (by omega)
      have e2 : Icc w0' (w1 - 1) = ∅ := Icc_eq_empty (by omega)
      rw [e1, e2]
  · simp only [beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ite_false]

private theorem evalPrismNat_eq (L0 Lw Lv w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 : ℤ)
    (step reg : ℕ)
    (hw : w0 ≤ w1)
    (hv0 : av0 + av1 * w0 < bv0 + bv1 * w0) (hv1 : av0 + av1 * w1 < bv0 + bv1 * w1)
    (hy00 : ay0 + ay1 * w0 + ay2 * (av0 + av1 * w0) ≤ by0 + by1 * w0 + by2 * (av0 + av1 * w0))
    (hy01 : ay0 + ay1 * w0 + ay2 * (bv0 + bv1 * w0 - 1) ≤ by0 + by1 * w0 + by2 * (bv0 + bv1 * w0 - 1))
    (hy10 : ay0 + ay1 * w1 + ay2 * (av0 + av1 * w1) ≤ by0 + by1 * w1 + by2 * (av0 + av1 * w1))
    (hy11 : ay0 + ay1 * w1 + ay2 * (bv0 + bv1 * w1 - 1) ≤ by0 + by1 * w1 + by2 * (bv0 + bv1 * w1 - 1))
    (hreg : reg = 1 ∨ reg = 2)
    (hbot : ∀ w v y, w0 ≤ w → w ≤ w1 → av0 + av1 * w ≤ v → v ≤ bv0 + bv1 * w - 1 →
      ay0 + ay1 * w + ay2 * v ≤ y → y ≤ by0 + by1 * w + by2 * v - 1 →
      (reg = 1 → 6 * J12 ≤ L0 + Lw * w + Lv * v - (step : ℤ) * y) ∧
      (reg = 2 → 6 * QC12 ≤ L0 + Lw * w + Lv * v - (step : ℤ) * y)) :
    (evalPrismNat L0 Lw Lv w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 step reg : ℤ) =
      ∑ w ∈ Icc w0 w1,
        ∑ v ∈ Ico (av0 + av1 * w) (bv0 + bv1 * w),
          yPolyZ L0 Lw Lv (step : ℤ) ay0 ay1 ay2 by0 by1 by2 reg w v := by
  have hy_all (w v : ℤ) (hw0' : w0 ≤ w) (hw1' : w ≤ w1)
      (hv0' : av0 + av1 * w ≤ v) (hv1' : v ≤ bv0 + bv1 * w - 1) :
      ay0 + ay1 * w + ay2 * v ≤ by0 + by1 * w + by2 * v := by
    have := lin2_le_of_corners (a := ay0 - by0) (b := ay1 - by1) (c := ay2 - by2)
      hw0' hw1' hv0' hv1' (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  have hv_all (w : ℤ) (hw0' : w0 ≤ w) (hw1' : w ≤ w1) : av0 + av1 * w < bv0 + bv1 * w := by
    have := lin1_le_of_ends (a := av0 - bv0 + 1) (b := av1 - bv1) hw0' hw1' (by linarith) (by linarith)
    linarith
  have hY_eq (w v : ℤ) (hw0' : w0 ≤ w) (hw1' : w ≤ w1)
      (hv0' : av0 + av1 * w ≤ v) (hv1' : v ≤ bv0 + bv1 * w - 1) :
      (evalYAt L0 Lw Lv ay0 ay1 ay2 by0 by1 by2 w v step reg : ℤ) =
        yPolyZ L0 Lw Lv (step : ℤ) ay0 ay1 ay2 by0 by1 by2 reg w v := by
    exact ySumNat_eq_yPolyZ L0 Lw Lv ay0 ay1 ay2 by0 by1 by2 w v step reg
      (hy_all w v hw0' hw1' hv0' hv1') hreg
      (fun hlt => hbot w v (by0 + by1 * w + by2 * v - 1) hw0' hw1' hv0' hv1' (by omega) le_rfl)
  have hV_eq (w : ℤ) (hw0' : w0 ≤ w) (hw1' : w ≤ w1) :
      (evalVAt L0 Lw Lv av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 w step reg : ℤ) =
        vSumPolyZ L0 Lw Lv (step : ℤ) av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 reg w := by
    have hvl := hv_all w hw0' hw1'
    rw [vSumPolyZ_eq_sum L0 Lw Lv (step : ℤ) av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 reg w (by omega)]
    unfold evalVAt
    let vlo := av0 + av1 * w
    let g : ℤ → ℤ := fun t => yPolyZ L0 Lw Lv (step : ℤ) ay0 ay1 ay2 by0 by1 by2 reg w (vlo + t)
    have hg : IsDeg3 g := by
      intro x; simpa only [g, add_assoc] using
        yPolyZ_isDeg3 L0 Lw Lv (step : ℤ) ay0 ay1 ay2 by0 by1 by2 reg w (vlo + x)
    exact newton3Nat_eq g hg ((bv0 + bv1 * w) - vlo).toNat _ _ _ _
      (fun h1 => by simpa [g] using (hY_eq w vlo hw0' hw1' le_rfl (by omega)).symm)
      (fun h2 => by simpa [g] using (hY_eq w (vlo + 1) hw0' hw1' (by omega) (by omega)).symm)
      (fun h3 => by simpa [g] using (hY_eq w (vlo + 2) hw0' hw1' (by omega) (by omega)).symm)
      (fun h4 => by simpa [g] using (hY_eq w (vlo + 3) hw0' hw1' (by omega) (by omega)).symm)
      (fun i hi => by
        change 0 ≤ yPolyZ L0 Lw Lv (step : ℤ) ay0 ay1 ay2 by0 by1 by2 reg w (vlo + (i : ℤ))
        rw [← hY_eq w (vlo + (i : ℤ)) hw0' hw1' (by omega) (by omega)]
        exact Int.natCast_nonneg _)
  let h : ℤ → ℤ := fun t => vSumPolyZ L0 Lw Lv (step : ℤ) av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 reg (w0 + t)
  have hh : IsDeg4 h := by
    intro x; simpa only [h, add_assoc] using
      vSumPolyZ_isDeg4 L0 Lw Lv (step : ℤ) av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 reg (w0 + x)
  unfold evalPrismNat
  rw [newton4Nat_eq h hh (w1 - w0 + 1).toNat _ _ _ _ _
    (fun h1 => by simpa [h] using (hV_eq w0 le_rfl hw).symm)
    (fun h2 => by simpa [h] using (hV_eq (w0 + 1) (by omega) (by omega)).symm)
    (fun h3 => by simpa [h] using (hV_eq (w0 + 2) (by omega) (by omega)).symm)
    (fun h4 => by simpa [h] using (hV_eq (w0 + 3) (by omega) (by omega)).symm)
    (fun h5 => by simpa [h] using (hV_eq (w0 + 4) (by omega) (by omega)).symm)
    (fun i hi => by
      have hw' : w0 + (i : ℤ) ≤ w1 := by omega
      change 0 ≤ vSumPolyZ L0 Lw Lv (step : ℤ) av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 reg (w0 + (i : ℤ))
      rw [← hV_eq (w0 + (i : ℤ)) (by omega) hw']
      exact Int.natCast_nonneg _)]
  -- Convert ∑ i ∈ range (w1 - w0 + 1).toNat to ∑ w ∈ Icc w0 w1
  have hIcc : (∑ i ∈ range (w1 - w0 + 1).toNat, h (i : ℤ)) =
      ∑ w ∈ Icc w0 w1, vSumPolyZ L0 Lw Lv (step : ℤ) av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 reg w := by
    refine sum_nbij' (fun i => w0 + (i : ℤ)) (fun w => (w - w0).toNat) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_range] at hi; rw [mem_Icc]; omega
    · intro w hw'; rw [mem_Icc] at hw'; rw [mem_range]; omega
    · intro i _; omega
    · intro w hw'; rw [mem_Icc] at hw'; omega
    · intro i _; rfl
  rw [hIcc]
  apply sum_congr rfl
  intro w hw'
  rw [mem_Icc] at hw'
  have hvl := hv_all w hw'.1 hw'.2
  rw [vSumPolyZ_eq_sum L0 Lw Lv (step : ℤ) av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 reg w (by omega)]
  refine sum_nbij' (fun i => av0 + av1 * w + (i : ℤ)) (fun v => (v - (av0 + av1 * w)).toNat) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_range] at hi; rw [mem_Ico]; omega
  · intro v hv'; rw [mem_Ico] at hv'; rw [mem_range]; omega
  · intro i _; omega
  · intro v hv'; rw [mem_Ico] at hv'; omega
  · intro i _; rfl

private theorem tri12_36_nonneg (rf rc : ℕ) (w v y : ℤ) : 0 ≤ tri12_36 rf rc w v y := by
  unfold tri12_36
  split
  · unfold triangle12
    dsimp only
    split
    · have hmono : ∀ a b : ℤ, a ≤ b → twiceTri a ≤ twiceTri b := by
        intro a b hab; unfold twiceTri
        have : max 0 a ≤ max 0 b := max_le_max le_rfl hab
        have : 0 ≤ max 0 a := le_max_left _ _
        nlinarith
      exact mul_nonneg (by decide) (sub_nonneg.mpr (hmono _ _ (by omega)))
    · omega
  · omega

theorem checkLeaf_sound (rf rc rIdx regime : ℕ) (delta : ℤ) (rLo : ℕ)
    (w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 : ℤ) (bound : ℕ)
    (hrf : rf < 16) (hrc : rc < 8)
    (h : checkLeaf rf rc rIdx regime delta rLo w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 = some bound) :
    prismSumTri rf rc w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 ≤ (bound : ℤ) := by
  unfold checkLeaf at h
  by_cases hwlt : w1 < w0
  · rw [ite_eq_left hwlt] at h; cases h
    unfold prismSumTri; rw [Icc_eq_empty (by omega)]; simp
  · rw [ite_eq_right hwlt] at h
    dsimp only at h
    set w0' := if av0 + av1 * w0 == bv0 + bv1 * w0 then w0 + 1 else w0
    set w1' := if av0 + av1 * w1 == bv0 + bv1 * w1 then w1 - 1 else w1
    by_cases hwlt' : w1' < w0'
    · rw [ite_eq_left hwlt'] at h
      split at h
      · rename_i hok
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        rw [shrinkW_eq rf rc w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 (by omega) hok.1 hok.2]
        unfold prismSumTri; rw [Icc_eq_empty (by omega)]; simp
      · cases h
    · rw [ite_eq_right hwlt'] at h
      cases hvok : (decide (av0 + av1 * w0 ≤ bv0 + bv1 * w0) &&
                    decide (av0 + av1 * w1 ≤ bv0 + bv1 * w1) &&
                    decide (av0 + av1 * w0' < bv0 + bv1 * w0') &&
                    decide (av0 + av1 * w1' < bv0 + bv1 * w1'))
      · rw [hvok] at h; simp at h
      · rw [hvok] at h
        simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
        have hv12 : (av0 + av1 * w0 ≤ bv0 + bv1 * w0 ∧ av0 + av1 * w1 ≤ bv0 + bv1 * w1) ∧
            (av0 + av1 * w0' < bv0 + bv1 * w0' ∧ av0 + av1 * w1' < bv0 + bv1 * w1') := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hvok
          exact ⟨⟨hvok.1.1.1, hvok.1.1.2⟩, ⟨hvok.1.2, hvok.2⟩⟩
        rw [shrinkW_eq rf rc w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 (by omega) hv12.1.1 hv12.1.2]
        set c00 := by0 + by1 * w0' + by2 * (av0 + av1 * w0') - (ay0 + ay1 * w0' + ay2 * (av0 + av1 * w0'))
        set c01 := by0 + by1 * w0' + by2 * (bv0 + bv1 * w0' - 1) - (ay0 + ay1 * w0' + ay2 * (bv0 + bv1 * w0' - 1))
        set c10 := by0 + by1 * w1' + by2 * (av0 + av1 * w1') - (ay0 + ay1 * w1' + ay2 * (av0 + av1 * w1'))
        set c11 := by0 + by1 * w1' + by2 * (bv0 + bv1 * w1' - 1) - (ay0 + ay1 * w1' + ay2 * (bv0 + bv1 * w1' - 1))
        split at h
        · cases h
        · rename_i hcnn
          have hc_ge : 0 ≤ c00 ∧ 0 ≤ c01 ∧ 0 ≤ c10 ∧ 0 ≤ c11 := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcnn; omega
          split at h
          · rename_i hc0; cases h
            simp only [Bool.and_eq_true, beq_iff_eq] at hc0
            unfold prismSumTri
            apply le_of_eq
            apply sum_eq_zero; intro w hw'
            apply sum_eq_zero; intro v hv'
            rw [mem_Icc] at hw'; rw [mem_Ico] at hv'
            have hc00 : c00 = 0 := hc0.1.1.1
            have hc01 : c01 = 0 := hc0.1.1.2
            have hc10 : c10 = 0 := hc0.1.2
            have hc11 : c11 = 0 := hc0.2
            have hle1 : ay0 + ay1 * w + ay2 * v ≤ by0 + by1 * w + by2 * v := by
              have := lin2_le_of_corners (a := ay0 - by0) (b := ay1 - by1) (c := ay2 - by2)
                (w0 := w0') (w1 := w1') (av0 := av0) (av1 := av1) (bv0 := bv0) (bv1 := bv1)
                hw'.1 hw'.2 hv'.1 (by omega)
                (by dsimp only [c00] at hc00; linarith)
                (by dsimp only [c01] at hc01; linarith)
                (by dsimp only [c10] at hc10; linarith)
                (by dsimp only [c11] at hc11; linarith)
              linarith
            have hle2 : by0 + by1 * w + by2 * v ≤ ay0 + ay1 * w + ay2 * v := by
              have := lin2_le_of_corners (a := by0 - ay0) (b := by1 - ay1) (c := by2 - ay2)
                (w0 := w0') (w1 := w1') (av0 := av0) (av1 := av1) (bv0 := bv0) (bv1 := bv1)
                hw'.1 hw'.2 hv'.1 (by omega)
                (by dsimp only [c00] at hc00; linarith)
                (by dsimp only [c01] at hc01; linarith)
                (by dsimp only [c10] at hc10; linarith)
                (by dsimp only [c11] at hc11; linarith)
              linarith
            have heq : ay0 + ay1 * w + ay2 * v = by0 + by1 * w + by2 * v := by omega
            rw [heq, Ico_self, sum_empty]
          · split at h
            · rename_i hR
              set r : Fin 7 := ⟨rIdx, hR⟩
              set L0 := rayL0 rf rc r + delta
              set Lw := rayLw r
              set Lv := rayLv r
              set step := rayStep r
              let tightY := true
              split at h
              · cases h
              · rename_i hdomN
                have hdom : checkLin3Corners w0' w1' av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 tightY (fun w v y =>
                    let U := L0 + Lw * w + Lv * v - (step : ℤ) * y
                    decide (rayVal rf rc ⟨0, by decide⟩ w v y ≤ U) &&
                    decide (rayVal rf rc ⟨1, by decide⟩ w v y ≤ U) &&
                    decide (rayVal rf rc ⟨2, by decide⟩ w v y ≤ U) &&
                    decide (rayVal rf rc ⟨3, by decide⟩ w v y ≤ U) &&
                    decide (rayVal rf rc ⟨4, by decide⟩ w v y ≤ U) &&
                    decide (rayVal rf rc ⟨5, by decide⟩ w v y ≤ U) &&
                    decide (rayVal rf rc ⟨6, by decide⟩ w v y ≤ U)) = true := by
                  simpa only [Bool.not_eq_true', Bool.not_eq_false] using hdomN
                have hdom_pt (k : Fin 7) (w v y : ℤ) (hw0' : w0' ≤ w) (hw1' : w ≤ w1')
                    (hv0' : av0 + av1 * w ≤ v) (hv1' : v ≤ bv0 + bv1 * w - 1)
                    (hy0' : ay0 + ay1 * w + ay2 * v ≤ y) (hy1' : y ≤ by0 + by1 * w + by2 * v - 1) :
                    rayVal rf rc k w v y ≤ L0 + Lw * w + Lv * v - (step : ℤ) * y := by
                  have hchk : checkLin3Corners w0' w1' av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 tightY
                      (fun w v y => decide ((rayL0 rf rc k - L0) + (rayLw k - Lw) * w +
                        (rayLv k - Lv) * v + ((step : ℤ) - (rayStep k : ℤ)) * y ≤ 0)) = true := by
                    refine checkLin3Corners_mono (fun w v y hp => ?_) hdom
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
                    fin_cases k <;> simp only [rayVal] at hp <;> linarith
                  have hle := checkLin3Corners_sound hchk hw0' hw1' hv0' hv1' hy0' hy1'
                  unfold rayVal; linarith
                -- Pointwise 6*x <= U for any valid point (w, v, y) in the prism!
                have h6x_le (w v y : ℤ) (hw0' : w0' ≤ w) (hw1' : w ≤ w1')
                    (hv0' : av0 + av1 * w ≤ v) (hv1' : v ≤ bv0 + bv1 * w - 1)
                    (hy0' : ay0 + ay1 * w + ay2 * v ≤ y) (hy1' : y ≤ by0 + by1 * w + by2 * v - 1)
                    (hval : 0 ≤ w ∧ 0 ≤ v ∧ 0 ≤ y ∧
                      16 * w.toNat + rf ≤ 1726 ∧
                      3 * (16 * w.toNat + rf) + 2 * (8 * v.toNat + rc) + y.toNat ≤ 5179) :
                    let f := 16 * w.toNat + rf
                    let c := 8 * v.toNat + rc
                    let b := 5179 - 3 * f - 2 * c - y.toNat
                    let p : Triple12 := ⟨b, c, f⟩
                    6 * (8994 + (p.index : ℤ) - (p.contact : ℤ)) ≤
                      L0 + Lw * w + Lv * v - (step : ℤ) * y := by
                  dsimp only
                  set f := 16 * w.toNat + rf
                  set c := 8 * v.toNat + rc
                  set b := 5179 - 3 * f - 2 * c - y.toNat
                  obtain ⟨k, hk⟩ := x6_le_max_ray b c f (by omega) (by omega)
                  have hf_div : f / 16 = w.toNat := by omega
                  have hf_mod : f % 16 = rf := by omega
                  have hc_div : c / 8 = v.toNat := by omega
                  have hc_mod : c % 8 = rc := by omega
                  have hy_eq : 5179 - (b + 2 * c + 3 * f) = y.toNat := by omega
                  have hw_eq : (w.toNat : ℤ) = w := by omega
                  have hv_eq : (v.toNat : ℤ) = v := by omega
                  have hy_eqZ : (y.toNat : ℤ) = y := by omega
                  rw [hf_div, hf_mod, hc_div, hc_mod, hy_eq, hw_eq, hv_eq, hy_eqZ] at hk
                  exact hk.trans (hdom_pt k w v y hw0' hw1' hv0' hv1' hy0' hy1')
                -- Split on regime 0, 1, 2
                by_cases hreg0 : regime = 0
                · simp only [hreg0, beq_self_eq_true, ite_true] at h
                  split at h
                  · rename_i hr0; cases h
                    have hr0_pt (w v y : ℤ) (hw0' : w0' ≤ w) (hw1' : w ≤ w1')
                        (hv0' : av0 + av1 * w ≤ v) (hv1' : v ≤ bv0 + bv1 * w - 1)
                        (hy0' : ay0 + ay1 * w + ay2 * v ≤ y) (hy1' : y ≤ by0 + by1 * w + by2 * v - 1) :
                        L0 + Lw * w + Lv * v - (step : ℤ) * y ≤ 6 * J12 + 5 := by
                      have hchk : checkLin3Corners w0' w1' av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 tightY
                          (fun w v y => decide ((L0 - 6 * J12 - 5) + Lw * w + Lv * v + (-(step : ℤ)) * y ≤ 0)) = true := by
                        refine checkLin3Corners_mono (fun w v y hp => ?_) hr0
                        simp only [decide_eq_true_eq] at hp ⊢; linarith
                      have := checkLin3Corners_sound hchk hw0' hw1' hv0' hv1' hy0' hy1'
                      linarith
                    unfold prismSumTri
                    apply sum_nonpos; intro w hw'; rw [mem_Icc] at hw'
                    apply sum_nonpos; intro v hv'; rw [mem_Ico] at hv'
                    apply sum_nonpos; intro y hy'; rw [mem_Ico] at hy'
                    unfold tri12_36
                    split
                    · rename_i hval
                      unfold triangle12; dsimp only
                      rw [ite_eq_left (by dsimp only [columnPoint12, Triple12.index]; omega)]
                      exact tri36_le_zero (h6x_le w v y hw'.1 hw'.2 hv'.1 (by omega) hy'.1 (by omega) hval)
                        (hr0_pt w v y hw'.1 hw'.2 hv'.1 (by omega) hy'.1 (by omega))
                    · omega
                  · cases h
                · rw [ite_eq_right (by simp [hreg0])] at h
                  by_cases hreg1 : regime = 1
                  · simp only [hreg1, beq_self_eq_true, ite_true] at h
                    split at h
                    · rename_i hr1; cases h
                      have hr1_pt (w v y : ℤ) (hw0' : w0' ≤ w) (hw1' : w ≤ w1')
                          (hv0' : av0 + av1 * w ≤ v) (hv1' : v ≤ bv0 + bv1 * w - 1)
                          (hy0' : ay0 + ay1 * w + ay2 * v ≤ y) (hy1' : y ≤ by0 + by1 * w + by2 * v - 1) :
                          6 * J12 ≤ L0 + Lw * w + Lv * v - (step : ℤ) * y := by
                        have hchk : checkLin3Corners w0' w1' av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 tightY
                            (fun w v y => decide ((6 * J12 - L0) + (-Lw) * w + (-Lv) * v + (step : ℤ) * y ≤ 0)) = true := by
                          refine checkLin3Corners_mono (fun w v y hp => ?_) hr1
                          simp only [decide_eq_true_eq] at hp ⊢; linarith
                        have := checkLin3Corners_sound hchk hw0' hw1' hv0' hv1' hy0' hy1'
                        linarith
                      rw [evalPrismNat_eq L0 Lw Lv w0' w1' av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 step 1
                        (by omega) hv12.2.1 hv12.2.2 (by omega) (by omega) (by omega) (by omega) (Or.inl rfl)
                        (fun w v y a b c d e f => ⟨fun _ => hr1_pt w v y a b c d e f, fun hc => by omega⟩)]
                      unfold prismSumTri
                      apply sum_le_sum; intro w hw'; rw [mem_Icc] at hw'
                      apply sum_le_sum; intro v hv'; rw [mem_Ico] at hv'
                      have hy_le : ay0 + ay1 * w + ay2 * v ≤ by0 + by1 * w + by2 * v := by
                        have := lin2_le_of_corners (a := ay0 - by0) (b := ay1 - by1) (c := ay2 - by2)
                          (w0 := w0') (w1 := w1') (av0 := av0) (av1 := av1) (bv0 := bv0) (bv1 := bv1)
                          hw'.1 hw'.2 hv'.1 (by omega)
                          (by dsimp only [c00] at hc_ge; linarith)
                          (by dsimp only [c01] at hc_ge; linarith)
                          (by dsimp only [c10] at hc_ge; linarith)
                          (by dsimp only [c11] at hc_ge; linarith)
                        linarith
                      rw [← ySumNat_eq_yPolyZ L0 Lw Lv ay0 ay1 ay2 by0 by1 by2 w v step 1 hy_le (Or.inl rfl)
                        (fun hlt => ⟨fun _ => hr1_pt w v (by0 + by1 * w + by2 * v - 1) hw'.1 hw'.2 hv'.1 (by omega) (by omega) le_rfl,
                          fun hc => by omega⟩)]
                      set ln := ((by0 + by1 * w + by2 * v) - (ay0 + ay1 * w + ay2 * v)).toNat
                      by_cases hln0 : ln = 0
                      · have heq : ay0 + ay1 * w + ay2 * v = by0 + by1 * w + by2 * v := by omega
                        rw [heq, Ico_self, sum_empty]; exact Int.natCast_nonneg _
                      · have hlt : ay0 + ay1 * w + ay2 * v < by0 + by1 * w + by2 * v := by omega
                        set aBotZ := (L0 + Lw * w + Lv * v - (step : ℤ) * (by0 + by1 * w + by2 * v - 1)) - 6 * J12
                        have haBot_nn : 0 ≤ aBotZ := by
                          have := hr1_pt w v (by0 + by1 * w + by2 * v - 1) hw'.1 hw'.2 hv'.1 (by omega) (by omega) le_rfl
                          omega
                        have hsum_eq : (ySumNat aBotZ.toNat step ln 1 : ℤ) =
                            ∑ u ∈ range ln, (aBotZ + (step : ℤ) * (u : ℤ)) * (aBotZ + (step : ℤ) * (u : ℤ) + 6) := by
                          rw [sum_y_reg1]
                          unfold ySumNat; simp only [show (1 == 1) = true by rfl, ite_true]
                          push_cast; rw [show (aBotZ.toNat : ℤ) = aBotZ by omega]
                        rw [hsum_eq]
                        have hbij : (∑ y ∈ Ico (ay0 + ay1 * w + ay2 * v) (by0 + by1 * w + by2 * v), tri12_36 rf rc w v y) =
                            ∑ u ∈ range ln, tri12_36 rf rc w v (by0 + by1 * w + by2 * v - 1 - (u : ℤ)) := by
                          refine sum_nbij' (fun y => ((by0 + by1 * w + by2 * v - 1) - y).toNat)
                            (fun u => by0 + by1 * w + by2 * v - 1 - (u : ℤ)) ?_ ?_ ?_ ?_ ?_
                          · intro y hy'; rw [mem_Ico] at hy'; rw [mem_range]; omega
                          · intro u hu'; rw [mem_range] at hu'; rw [mem_Ico]; omega
                          · intro y hy'; rw [mem_Ico] at hy'; omega
                          · intro u hu'; rw [mem_range] at hu'; omega
                          · intro y hy'; rw [mem_Ico] at hy'; congr 1; omega
                        rw [hbij]
                        apply sum_le_sum; intro u hu'; rw [mem_range] at hu'
                        set y := by0 + by1 * w + by2 * v - 1 - (u : ℤ)
                        have hy0' : ay0 + ay1 * w + ay2 * v ≤ y := by omega
                        have hy1' : y ≤ by0 + by1 * w + by2 * v - 1 := by omega
                        have hUeq : (L0 + Lw * w + Lv * v - (step : ℤ) * y) - 6 * J12 = aBotZ + (step : ℤ) * (u : ℤ) := by
                          dsimp only [aBotZ, y]; ring
                        unfold tri12_36
                        split
                        · rename_i hval
                          unfold triangle12; dsimp only
                          rw [ite_eq_left (by dsimp only [columnPoint12, Triple12.index]; omega)]
                          have h6 := h6x_le w v y hw'.1 hw'.2 hv'.1 (by omega) hy0' hy1' hval
                          have hJ := hr1_pt w v y hw'.1 hw'.2 hv'.1 (by omega) hy0' hy1'
                          have ht := tri36_le_reg1 h6 hJ
                          rwa [hUeq] at ht
                        · positivity
                    · cases h
                  · rw [ite_eq_right (by simp [hreg1])] at h
                    by_cases hreg2 : regime = 2
                    · simp only [hreg2, beq_self_eq_true, ite_true] at h
                      split at h
                      · rename_i hLo
                        set rl : Fin 7 := ⟨rLo, hLo⟩
                        split at h
                        · rename_i hr2; cases h
                          have hr2_pt (w v y : ℤ) (hw0' : w0' ≤ w) (hw1' : w ≤ w1')
                              (hv0' : av0 + av1 * w ≤ v) (hv1' : v ≤ bv0 + bv1 * w - 1)
                              (hy0' : ay0 + ay1 * w + ay2 * v ≤ y) (hy1' : y ≤ by0 + by1 * w + by2 * v - 1) :
                              6 * QC12 ≤ rayVal rf rc rl w v y - raySlack rl := by
                            have hchk : checkLin3Corners w0' w1' av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 tightY
                                (fun w v y => decide ((6 * QC12 - rayL0 rf rc rl + raySlack rl) +
                                  (-rayLw rl) * w + (-rayLv rl) * v + (rayStep rl : ℤ) * y ≤ 0)) = true := by
                              refine checkLin3Corners_mono (fun w v y hp => ?_) hr2
                              simp only [decide_eq_true_eq] at hp ⊢
                              unfold rayVal at hp; linarith
                            have := checkLin3Corners_sound hchk hw0' hw1' hv0' hv1' hy0' hy1'
                            unfold rayVal; linarith
                          have hr2_U (w v y : ℤ) (hw0' : w0' ≤ w) (hw1' : w ≤ w1')
                              (hv0' : av0 + av1 * w ≤ v) (hv1' : v ≤ bv0 + bv1 * w - 1)
                              (hy0' : ay0 + ay1 * w + ay2 * v ≤ y) (hy1' : y ≤ by0 + by1 * w + by2 * v - 1) :
                              6 * QC12 ≤ L0 + Lw * w + Lv * v - (step : ℤ) * y := by
                            have h1 := hr2_pt w v y hw0' hw1' hv0' hv1' hy0' hy1'
                            have h2 := hdom_pt rl w v y hw0' hw1' hv0' hv1' hy0' hy1'
                            have hsl : 0 ≤ raySlack rl := (by decide : ∀ k : Fin 7, 0 ≤ raySlack k) rl
                            omega
                          rw [evalPrismNat_eq L0 Lw Lv w0' w1' av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 step 2
                            (by omega) hv12.2.1 hv12.2.2 (by omega) (by omega) (by omega) (by omega) (Or.inr rfl)
                            (fun w v y a b c d e f => ⟨fun hc => by omega, fun _ => hr2_U w v y a b c d e f⟩)]
                          unfold prismSumTri
                          apply sum_le_sum; intro w hw'; rw [mem_Icc] at hw'
                          apply sum_le_sum; intro v hv'; rw [mem_Ico] at hv'
                          have hy_le : ay0 + ay1 * w + ay2 * v ≤ by0 + by1 * w + by2 * v := by
                            have := lin2_le_of_corners (a := ay0 - by0) (b := ay1 - by1) (c := ay2 - by2)
                              (w0 := w0') (w1 := w1') (av0 := av0) (av1 := av1) (bv0 := bv0) (bv1 := bv1)
                              hw'.1 hw'.2 hv'.1 (by omega)
                              (by dsimp only [c00] at hc_ge; linarith)
                              (by dsimp only [c01] at hc_ge; linarith)
                              (by dsimp only [c10] at hc_ge; linarith)
                              (by dsimp only [c11] at hc_ge; linarith)
                            linarith
                          rw [← ySumNat_eq_yPolyZ L0 Lw Lv ay0 ay1 ay2 by0 by1 by2 w v step 2 hy_le (Or.inr rfl)
                            (fun hlt => ⟨fun hc => by omega,
                              fun _ => hr2_U w v (by0 + by1 * w + by2 * v - 1) hw'.1 hw'.2 hv'.1 (by omega) (by omega) le_rfl⟩)]
                          set ln := ((by0 + by1 * w + by2 * v) - (ay0 + ay1 * w + ay2 * v)).toNat
                          by_cases hln0 : ln = 0
                          · have heq : ay0 + ay1 * w + ay2 * v = by0 + by1 * w + by2 * v := by omega
                            rw [heq, Ico_self, sum_empty]; exact Int.natCast_nonneg _
                          · have hlt : ay0 + ay1 * w + ay2 * v < by0 + by1 * w + by2 * v := by omega
                            set aBotZ := (L0 + Lw * w + Lv * v - (step : ℤ) * (by0 + by1 * w + by2 * v - 1)) - 6 * J12
                            have haBot_hi : 6 * (QC12 - J12) ≤ aBotZ := by
                              have := hr2_U w v (by0 + by1 * w + by2 * v - 1) hw'.1 hw'.2 hv'.1 (by omega) (by omega) le_rfl
                              omega
                            have hsub : 32178 ≤ 2 * aBotZ.toNat + 6 := by omega
                            have hsum_eq : (ySumNat aBotZ.toNat step ln 2 : ℤ) =
                                ∑ u ∈ range ln, 6 * (QC12 - J12) *
                                  (2 * (aBotZ + 6 * J12 + (step : ℤ) * (u : ℤ)) - 6 * J12 - 6 * QC12 + 6) := by
                              rw [sum_y_reg2]
                              unfold ySumNat; simp only [show (2 == 1) = false by rfl]
                              set dsub := 2 * aBotZ.toNat + 6 - 32178
                              have hdsub : (dsub : ℤ) = 2 * aBotZ + 6 - 32178 := by
                                dsimp only [dsub]; rw [Nat.cast_sub hsub]; push_cast
                                rw [show (aBotZ.toNat : ℤ) = aBotZ by omega]
                              change ((32178 * (dsub * ln + 2 * step * (ln * (ln - 1) / 2)) : ℕ) : ℤ) = _
                              push_cast; rw [hdsub]
                            rw [hsum_eq]
                            have hbij : (∑ y ∈ Ico (ay0 + ay1 * w + ay2 * v) (by0 + by1 * w + by2 * v), tri12_36 rf rc w v y) =
                                ∑ u ∈ range ln, tri12_36 rf rc w v (by0 + by1 * w + by2 * v - 1 - (u : ℤ)) := by
                              refine sum_nbij' (fun y => ((by0 + by1 * w + by2 * v - 1) - y).toNat)
                                (fun u => by0 + by1 * w + by2 * v - 1 - (u : ℤ)) ?_ ?_ ?_ ?_ ?_
                              · intro y hy'; rw [mem_Ico] at hy'; rw [mem_range]; omega
                              · intro u hu'; rw [mem_range] at hu'; rw [mem_Ico]; omega
                              · intro y hy'; rw [mem_Ico] at hy'; omega
                              · intro u hu'; rw [mem_range] at hu'; omega
                              · intro y hy'; rw [mem_Ico] at hy'; congr 1; omega
                            rw [hbij]
                            apply sum_le_sum; intro u hu'; rw [mem_range] at hu'
                            set y := by0 + by1 * w + by2 * v - 1 - (u : ℤ)
                            have hy0' : ay0 + ay1 * w + ay2 * v ≤ y := by omega
                            have hy1' : y ≤ by0 + by1 * w + by2 * v - 1 := by omega
                            have hUeq : L0 + Lw * w + Lv * v - (step : ℤ) * y = aBotZ + 6 * J12 + (step : ℤ) * (u : ℤ) := by
                              dsimp only [aBotZ, y]; ring
                            unfold tri12_36
                            split
                            · rename_i hval
                              unfold triangle12; dsimp only
                              rw [ite_eq_left (by dsimp only [columnPoint12, Triple12.index]; omega)]
                              have h6 := h6x_le w v y hw'.1 hw'.2 hv'.1 (by omega) hy0' hy1' hval
                              set f := 16 * w.toNat + rf
                              set c := 8 * v.toNat + rc
                              set b := 5179 - 3 * f - 2 * c - y.toNat
                              have hL := ray_le_6x b c f (by omega) (by omega) rl
                              have hf_div : f / 16 = w.toNat := by omega
                              have hf_mod : f % 16 = rf := by omega
                              have hc_div : c / 8 = v.toNat := by omega
                              have hc_mod : c % 8 = rc := by omega
                              have hy_eq : 5179 - (b + 2 * c + 3 * f) = y.toNat := by omega
                              have hw_eq : (w.toNat : ℤ) = w := by omega
                              have hv_eq : (v.toNat : ℤ) = v := by omega
                              have hy_eqZ : (y.toNat : ℤ) = y := by omega
                              rw [hf_div, hf_mod, hc_div, hc_mod, hy_eq, hw_eq, hv_eq, hy_eqZ] at hL
                              have hqc := hr2_pt w v y hw'.1 hw'.2 hv'.1 (by omega) hy0' hy1'
                              have ht := tri36_le_reg2 hL h6 hqc
                              rwa [hUeq] at ht
                            · have : 0 ≤ (u : ℤ) := Int.natCast_nonneg u
                              have : 0 ≤ (step : ℤ) := Int.natCast_nonneg step
                              nlinarith
                        · cases h
                      · cases h
                    · rw [ite_eq_right (by simp [hreg2])] at h; cases h
            · cases h

private theorem sum_Ico_consecutive_int (f : ℤ → ℤ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ x ∈ Ico a b, f x) + (∑ x ∈ Ico b c, f x) = ∑ x ∈ Ico a c, f x := by
  have hunion : Ico a b ∪ Ico b c = Ico a c := by
    ext x; simp only [mem_union, mem_Ico]; omega
  have hdisj : Disjoint (Ico a b) (Ico b c) := by
    rw [disjoint_left]; intro x h1 h2; simp only [mem_Ico] at h1 h2; omega
  rw [← sum_union hdisj, hunion]

theorem evalBsp_sound (rf rc : ℕ) (hrf : rf < 16) (hrc : rc < 8) :
    ∀ (t : BspTree) (w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 : ℤ) (bound : ℕ),
      evalBsp rf rc w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 t = some bound →
      prismSumTri rf rc w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 ≤ (bound : ℤ) := by
  intro t
  induction t with
  | leaf rIdx regime delta rLo =>
    intro w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 bound h
    exact checkLeaf_sound rf rc rIdx regime delta rLo w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 bound hrf hrc h
  | splitW wc lo hi ih1 ih2 =>
    intro w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 bound h
    unfold evalBsp at h
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      match h1 : evalBsp rf rc w0 wc av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 lo,
            h2 : evalBsp rf rc (wc + 1) w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 hi with
      | some s1, some s2 =>
        rw [h1, h2] at h; cases h
        have b1 := ih1 w0 wc av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 s1 h1
        have b2 := ih2 (wc + 1) w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 s2 h2
        unfold prismSumTri at b1 b2 ⊢
        have hsplit : Icc w0 w1 = Icc w0 wc ∪ Icc (wc + 1) w1 := by
          ext x; simp only [mem_Icc, mem_union]; omega
        have hdisj : Disjoint (Icc w0 wc) (Icc (wc + 1) w1) := by
          rw [disjoint_left]; intro x hx1 hx2; rw [mem_Icc] at hx1 hx2; omega
        rw [hsplit, sum_union hdisj]; push_cast; omega
      | none, _ => rw [h1] at h; cases h
      | some _, none => rw [h1, h2] at h; cases h
    · cases h
  | splitV cv0 cv1 lo hi ih1 ih2 =>
    intro w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 bound h
    unfold evalBsp at h
    dsimp only at h
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      match h1 : evalBsp rf rc w0 w1 av0 av1 cv0 cv1 ay0 ay1 ay2 by0 by1 by2 lo,
            h2 : evalBsp rf rc w0 w1 cv0 cv1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 hi with
      | some s1, some s2 =>
        rw [h1, h2] at h; cases h
        have b1 := ih1 w0 w1 av0 av1 cv0 cv1 ay0 ay1 ay2 by0 by1 by2 s1 h1
        have b2 := ih2 w0 w1 cv0 cv1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 s2 h2
        unfold prismSumTri at b1 b2 ⊢
        have hsum : ∀ w ∈ Icc w0 w1,
            (∑ v ∈ Ico (av0 + av1 * w) (bv0 + bv1 * w),
              ∑ y ∈ Ico (ay0 + ay1 * w + ay2 * v) (by0 + by1 * w + by2 * v), tri12_36 rf rc w v y) =
            (∑ v ∈ Ico (av0 + av1 * w) (cv0 + cv1 * w),
              ∑ y ∈ Ico (ay0 + ay1 * w + ay2 * v) (by0 + by1 * w + by2 * v), tri12_36 rf rc w v y) +
            (∑ v ∈ Ico (cv0 + cv1 * w) (bv0 + bv1 * w),
              ∑ y ∈ Ico (ay0 + ay1 * w + ay2 * v) (by0 + by1 * w + by2 * v), tri12_36 rf rc w v y) := by
          intro w hw'; rw [mem_Icc] at hw'
          have hlo : av0 + av1 * w ≤ cv0 + cv1 * w := by
            have := lin1_le_of_ends (a := av0 - cv0) (b := av1 - cv1) hw'.1 hw'.2
              (by linarith [hok.1.1.1.2]) (by linarith [hok.1.2])
            linarith
          have hhi : cv0 + cv1 * w ≤ bv0 + bv1 * w := by
            have := lin1_le_of_ends (a := cv0 - bv0) (b := cv1 - bv1) hw'.1 hw'.2
              (by linarith [hok.1.1.2]) (by linarith [hok.2])
            linarith
          exact (sum_Ico_consecutive_int (fun v =>
            ∑ y ∈ Ico (ay0 + ay1 * w + ay2 * v) (by0 + by1 * w + by2 * v), tri12_36 rf rc w v y) hlo hhi).symm
        rw [sum_congr rfl hsum, sum_add_distrib]; push_cast; omega
      | none, _ => rw [h1] at h; cases h
      | some _, none => rw [h1, h2] at h; cases h
    · cases h
  | splitY cy0 cy1 cy2 lo hi ih1 ih2 =>
    intro w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 bound h
    unfold evalBsp at h
    by_cases hwlt : w1 < w0
    · rw [ite_eq_left hwlt] at h; cases h
      unfold prismSumTri; rw [Icc_eq_empty (by omega)]; simp
    · rw [ite_eq_right hwlt] at h
      dsimp only at h
      set w0' := if av0 + av1 * w0 == bv0 + bv1 * w0 then w0 + 1 else w0
      set w1' := if av0 + av1 * w1 == bv0 + bv1 * w1 then w1 - 1 else w1
      by_cases hwlt' : w1' < w0'
      · rw [ite_eq_left hwlt'] at h
        split at h
        · rename_i hok; cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          rw [shrinkW_eq rf rc w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 (by omega) hok.1 hok.2]
          unfold prismSumTri; rw [Icc_eq_empty (by omega)]; simp
        · cases h
      · rw [ite_eq_right hwlt'] at h
        split at h
        · rename_i hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          match h1 : evalBsp rf rc w0' w1' av0 av1 bv0 bv1 ay0 ay1 ay2 cy0 cy1 cy2 lo,
                h2 : evalBsp rf rc w0' w1' av0 av1 bv0 bv1 cy0 cy1 cy2 by0 by1 by2 hi with
          | some s1, some s2 =>
            rw [h1, h2] at h; cases h
            have b1 := ih1 w0' w1' av0 av1 bv0 bv1 ay0 ay1 ay2 cy0 cy1 cy2 s1 h1
            have b2 := ih2 w0' w1' av0 av1 bv0 bv1 cy0 cy1 cy2 by0 by1 by2 s2 h2
            rw [shrinkW_eq rf rc w0 w1 av0 av1 bv0 bv1 ay0 ay1 ay2 by0 by1 by2 (by omega)
              hok.1.1.1.1.1.1.1 hok.1.1.1.1.1.1.2]
            unfold prismSumTri at b1 b2 ⊢
            have hsum : ∀ w ∈ Icc w0' w1', ∀ v ∈ Ico (av0 + av1 * w) (bv0 + bv1 * w),
                (∑ y ∈ Ico (ay0 + ay1 * w + ay2 * v) (by0 + by1 * w + by2 * v), tri12_36 rf rc w v y) =
                (∑ y ∈ Ico (ay0 + ay1 * w + ay2 * v) (cy0 + cy1 * w + cy2 * v), tri12_36 rf rc w v y) +
                (∑ y ∈ Ico (cy0 + cy1 * w + cy2 * v) (by0 + by1 * w + by2 * v), tri12_36 rf rc w v y) := by
              intro w hw' v hv'; rw [mem_Icc] at hw'; rw [mem_Ico] at hv'
              have hlo : ay0 + ay1 * w + ay2 * v ≤ cy0 + cy1 * w + cy2 * v := by
                have := lin2_le_of_corners (a := ay0 - cy0) (b := ay1 - cy1) (c := ay2 - cy2)
                  (w0 := w0') (w1 := w1') (av0 := av0) (av1 := av1) (bv0 := bv0) (bv1 := bv1)
                  hw'.1 hw'.2 hv'.1 (by omega)
                  (by linarith [hok.1.1.1.2.1]) (by linarith [hok.1.1.2.1])
                  (by linarith [hok.1.2.1]) (by linarith [hok.2.1])
                linarith
              have hhi : cy0 + cy1 * w + cy2 * v ≤ by0 + by1 * w + by2 * v := by
                have := lin2_le_of_corners (a := cy0 - by0) (b := cy1 - by1) (c := cy2 - by2)
                  (w0 := w0') (w1 := w1') (av0 := av0) (av1 := av1) (bv0 := bv0) (bv1 := bv1)
                  hw'.1 hw'.2 hv'.1 (by omega)
                  (by linarith [hok.1.1.1.2.2]) (by linarith [hok.1.1.2.2])
                  (by linarith [hok.1.2.2]) (by linarith [hok.2.2])
                linarith
              exact (sum_Ico_consecutive_int (fun y => tri12_36 rf rc w v y) hlo hhi).symm
            have hsumW : ∀ w ∈ Icc w0' w1',
                (∑ v ∈ Ico (av0 + av1 * w) (bv0 + bv1 * w),
                  ∑ y ∈ Ico (ay0 + ay1 * w + ay2 * v) (by0 + by1 * w + by2 * v), tri12_36 rf rc w v y) =
                (∑ v ∈ Ico (av0 + av1 * w) (bv0 + bv1 * w),
                  ∑ y ∈ Ico (ay0 + ay1 * w + ay2 * v) (cy0 + cy1 * w + cy2 * v), tri12_36 rf rc w v y) +
                (∑ v ∈ Ico (av0 + av1 * w) (bv0 + bv1 * w),
                  ∑ y ∈ Ico (cy0 + cy1 * w + cy2 * v) (by0 + by1 * w + by2 * v), tri12_36 rf rc w v y) := by
              intro w hw'
              rw [sum_congr rfl (hsum w hw'), sum_add_distrib]
            rw [sum_congr rfl hsumW, sum_add_distrib]; push_cast; omega
          | none, _ => rw [h1] at h; cases h
          | some _, none => rw [h1, h2] at h; cases h
        · cases h

def checkClass (rf rc : ℕ) (t : BspTree) (bound : ℕ) : Bool :=
  let vmax0 : ℤ := ((5179 - 3 * rf - 2 * rc) / 16 : ℕ)
  let wmax : ℤ := (min ((1726 - rf) / 16) ((5179 - 3 * rf - 2 * rc) / 48) : ℕ)
  let Y0 : ℤ := (5179 - 3 * rf - 2 * rc : ℕ)
  match evalBsp rf rc 0 wmax 0 0 (vmax0 + 1) (-3) 0 0 0 (Y0 + 1) (-48) (-16) t with
  | some s => Nat.ble s bound
  | none => false

theorem checkClass_sound (rf rc : ℕ) (t : BspTree) (bound : ℕ)
    (hrf : rf < 16) (hrc : rc < 8) (h : checkClass rf rc t bound = true) :
    rootPrismSum rf rc ≤ (bound : ℤ) := by
  unfold checkClass at h
  dsimp only at h
  match he : evalBsp rf rc 0 (min ((1726 - rf) / 16) ((5179 - 3 * rf - 2 * rc) / 48) : ℕ)
      0 0 (((5179 - 3 * rf - 2 * rc) / 16 : ℕ) + 1) (-3)
      0 0 0 ((5179 - 3 * rf - 2 * rc : ℕ) + 1) (-48) (-16) t with
  | some s =>
    rw [he] at h
    have hs := Nat.le_of_ble_eq_true h
    have hb := evalBsp_sound rf rc hrf hrc t _ _ _ _ _ _ _ _ _ _ _ _ s he
    exact hb.trans (by exact_mod_cast hs)
  | none => rw [he] at h; cases h

-- Batch verifier for a contiguous list of rf classes (each with 8 rc trees!)
def checkRow8 (rf : ℕ) (trees : List BspTree) (bound : ℕ) : Bool :=
  match trees with
  | [t0, t1, t2, t3, t4, t5, t6, t7] =>
    let ev (rc : ℕ) (t : BspTree) : Option ℕ :=
      let vmax0 : ℤ := ((5179 - 3 * rf - 2 * rc) / 16 : ℕ)
      let wmax : ℤ := (min ((1726 - rf) / 16) ((5179 - 3 * rf - 2 * rc) / 48) : ℕ)
      let Y0 : ℤ := (5179 - 3 * rf - 2 * rc : ℕ)
      evalBsp rf rc 0 wmax 0 0 (vmax0 + 1) (-3) 0 0 0 (Y0 + 1) (-48) (-16) t
    match ev 0 t0, ev 1 t1, ev 2 t2, ev 3 t3, ev 4 t4, ev 5 t5, ev 6 t6, ev 7 t7 with
    | some s0, some s1, some s2, some s3, some s4, some s5, some s6, some s7 =>
        Nat.ble (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7) bound
    | _, _, _, _, _, _, _, _ => false
  | _ => false

theorem checkRow8_sound (rf : ℕ) (trees : List BspTree) (bound : ℕ) (hrf : rf < 16)
    (h : checkRow8 rf trees bound = true) :
    (∑ rc ∈ range 8, rootPrismSum rf rc) ≤ (bound : ℤ) := by
  match trees with
  | [t0, t1, t2, t3, t4, t5, t6, t7] =>
    unfold checkRow8 at h
    dsimp only at h
    set ev := fun (rc : ℕ) (t : BspTree) =>
      evalBsp rf rc 0 (min ((1726 - rf) / 16) ((5179 - 3 * rf - 2 * rc) / 48) : ℕ)
        0 0 (((5179 - 3 * rf - 2 * rc) / 16 : ℕ) + 1) (-3)
        0 0 0 ((5179 - 3 * rf - 2 * rc : ℕ) + 1) (-48) (-16) t
    change (match ev 0 t0, ev 1 t1, ev 2 t2, ev 3 t3, ev 4 t4, ev 5 t5, ev 6 t6, ev 7 t7 with
      | some s0, some s1, some s2, some s3, some s4, some s5, some s6, some s7 =>
          Nat.ble (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7) bound
      | _, _, _, _, _, _, _, _ => false) = true at h
    cases h0 : ev 0 t0 <;> rw [h0] at h
    · cases h
    cases h1 : ev 1 t1 <;> rw [h1] at h
    · cases h
    cases h2 : ev 2 t2 <;> rw [h2] at h
    · cases h
    cases h3 : ev 3 t3 <;> rw [h3] at h
    · cases h
    cases h4 : ev 4 t4 <;> rw [h4] at h
    · cases h
    cases h5 : ev 5 t5 <;> rw [h5] at h
    · cases h
    cases h6 : ev 6 t6 <;> rw [h6] at h
    · cases h
    cases h7 : ev 7 t7 <;> rw [h7] at h
    · cases h
    have hs := Nat.le_of_ble_eq_true h
    have b0 := evalBsp_sound rf 0 hrf (by decide) t0 _ _ _ _ _ _ _ _ _ _ _ _ _ h0
    have b1 := evalBsp_sound rf 1 hrf (by decide) t1 _ _ _ _ _ _ _ _ _ _ _ _ _ h1
    have b2 := evalBsp_sound rf 2 hrf (by decide) t2 _ _ _ _ _ _ _ _ _ _ _ _ _ h2
    have b3 := evalBsp_sound rf 3 hrf (by decide) t3 _ _ _ _ _ _ _ _ _ _ _ _ _ h3
    have b4 := evalBsp_sound rf 4 hrf (by decide) t4 _ _ _ _ _ _ _ _ _ _ _ _ _ h4
    have b5 := evalBsp_sound rf 5 hrf (by decide) t5 _ _ _ _ _ _ _ _ _ _ _ _ _ h5
    have b6 := evalBsp_sound rf 6 hrf (by decide) t6 _ _ _ _ _ _ _ _ _ _ _ _ _ h6
    have b7 := evalBsp_sound rf 7 hrf (by decide) t7 _ _ _ _ _ _ _ _ _ _ _ _ _ h7
    simp only [sum_range_succ, sum_range_zero, zero_add]
    change rootPrismSum rf 0 ≤ _ at b0
    change rootPrismSum rf 1 ≤ _ at b1
    change rootPrismSum rf 2 ≤ _ at b2
    change rootPrismSum rf 3 ≤ _ at b3
    change rootPrismSum rf 4 ≤ _ at b4
    change rootPrismSum rf 5 ≤ _ at b5
    change rootPrismSum rf 6 ≤ _ at b6
    change rootPrismSum rf 7 ≤ _ at b7
    omega
  | [] => simp [checkRow8] at h
  | [_] => simp [checkRow8] at h
  | [_, _] => simp [checkRow8] at h
  | [_, _, _] => simp [checkRow8] at h
  | [_, _, _, _] => simp [checkRow8] at h
  | [_, _, _, _, _] => simp [checkRow8] at h
  | [_, _, _, _, _, _] => simp [checkRow8] at h
  | [_, _, _, _, _, _, _] => simp [checkRow8] at h
  | _::_::_::_::_::_::_::_::_::_ => simp [checkRow8] at h

end Left2276Bank12072.Plateau
