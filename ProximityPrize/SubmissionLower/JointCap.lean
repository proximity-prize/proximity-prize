import ProximityPrize.SubmissionLower.ShadowSeed
import ProximityPrize.SubmissionLower.PressureCap
import ProximityPrize.SubmissionLower.MotionAGM
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

namespace Iris71.Certificate
variable {n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ}
variable {R Q w : ℚ} {P : Residual4 R} {U : Residual3 R}

/-- A residual cap at the proposed row width. Taking p at least S
recovers the unconditional unit upper bound. -/
def jointLimit (n S t s b v r «X» p p₂ p₃ i : ℕ) : Bool :=
  decide (S ≤ p ∨
    ((s = shadowBase ∧ 100*S + shadowSlope*(shadowHigh+250100) ≤ 100*p+shadowSlope*«X») ∨
    (s = shadowHigh ∧ 100*S + shadowSlope*(shadowTop+250100) ≤ 100*p+shadowSlope*«X»)) ∨
    t ≤ «X» ∧ 0 < v ∧ capTest n S s b v r («X»-t) p p₂ p₃ i)

theorem jointLimit.sound (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s)
    (hb : 0 < b) (hr : 0 < r)
    (h : jointLimit n S t s b v r «X» p p₂ p₃ i = true)
    (hP : rat S t < w → P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
    (hSlope : P.r₁ ≤ 1 - shadowRate (rat S s)*(w-shadowEdge (rat S s)))
    (hQ : rat r v ≤ Q) (hR : strip n i < R) (hw : rat S «X» < w) :
    P.r₁ ≤ rat S p := by
  have hS₀ : 0 < S := by omega
  unfold jointLimit at h
  rcases of_decide_eq_true h with hp | hshade | ⟨ht,hv,hc⟩
  · exact P.bound.trans ((one_le_div (by exact_mod_cast hS₀ : 0 < (S:ℚ))).mpr
      (by exact_mod_cast hp))
  · exact shadowLimit hS hshade hSlope hw
  have htw : rat S t < w := ((rat_le hS₀).mpr ht).trans_lt hw
  exact (capTest.sound hn hS hs hb hr hv hc (hP htw) hQ hR
    (by rw [rat_sub ht]; linarith only [hw])).le

def jointGTest (n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
  decide (z ≤ «X») && jointLimit n S t s b v r «X» p p₂ p₃ i &&
    motionGTest n S a T («X»-z) p u l f i

def jointHTest (n S t s b v r z a T «X» p p₂ p₃ u l i : ℕ) : Bool :=
  decide (z ≤ «X») && jointLimit n S t s b v r «X» p p₂ p₃ i &&
    motionHTest n S a T («X»-z) p u l i

theorem jointGTest.sound (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s)
    (hb : 0 < b) (hr : 0 < r)
    (h : jointGTest n S t s b v r z a T «X» p p₂ p₃ u l f i = true)
    (hP : rat S t < w → P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
    (hSlope : P.r₁ ≤ 1 - shadowRate (rat S s)*(w-shadowEdge (rat S s)))
    (hQ : rat r v ≤ Q) (hR : strip n i < R)
    (hlink : R ≤ min 1 (4*P.r₁-3*U.r₁)*U.r₃)
    (hcost : (max 0 (w-rat S z-rat S a*(1-U.r₁)))^2 ≤
      (rat S T)^2*(U.r₁^2-U.r₂)) :
    w ≤ rat S «X» := by
  by_contra! hw
  simp only [jointGTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hz,hp⟩,hm⟩ := h
  have hS₀ : 0 < S := by omega
  have hR₀ := (strip_nonneg n i).trans_lt hR
  have hcap := jointLimit.sound hn hS hs hb hr hp hP hSlope hQ hR hw
  let y := min 1 (4*P.r₁-3*U.r₁)
  have hy : 0 < y := pos_of_mul_pos_left (hR₀.trans_le hlink) (U.pos₃ hR₀).le
  have hy₁ : y ≤ 1 := min_le_left .. 
  have ha : 3*U.r₁+y ≤ 4*rat S p := by
    have hd : y ≤ 4*P.r₁-3*U.r₁ := min_le_right ..
    linarith only [hd,hcap]
  have hvol : U.r₁*R ≤ y*U.r₂^2 := by
    calc
      U.r₁*R ≤ U.r₁*(y*U.r₃) := mul_le_mul_of_nonneg_left hlink (U.pos₁ hR₀).le
      _ = y*(U.r₁*U.r₃) := by ring
      _ ≤ y*U.r₂^2 := mul_le_mul_of_nonneg_left U.hodge₂ hy.le
  have hlt := motionGTest.sound hS₀ hn hm hR (U.pos₁ hR₀) hy (U.pos₂ hR₀).le
    hy₁ ha hvol hcost
  rw [rat_sub hz] at hlt
  linarith only [hlt,hw]

theorem jointHTest.sound (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s)
    (hb : 0 < b) (hr : 0 < r)
    (h : jointHTest n S t s b v r z a T «X» p p₂ p₃ u l i = true)
    (hP : rat S t < w → P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
    (hSlope : P.r₁ ≤ 1 - shadowRate (rat S s)*(w-shadowEdge (rat S s)))
    (hQ : rat r v ≤ Q) (hR : strip n i < R)
    (hcost : (max 0 (w-rat S z-rat S a*(1-P.r₁)))^2 ≤
      (rat S T)^2*(P.r₁^2-P.r₂)) :
    w ≤ rat S «X» := by
  by_contra! hw
  simp only [jointHTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hz,hp⟩,hm⟩ := h
  have hS₀ : 0 < S := by omega
  have hR₀ := (strip_nonneg n i).trans_lt hR
  have hcap := jointLimit.sound hn hS hs hb hr hp hP hSlope hQ hR hw
  have hlt := motionHTest.sound hS₀ hn hm hR (P.toResidual3.pos₁ hR₀)
    (P.toResidual3.pos₂ hR₀).le hcap (P.rank₂ hR₀) hcost
  rw [rat_sub hz] at hlt
  linarith only [hlt,hw]

end Iris71.Certificate
