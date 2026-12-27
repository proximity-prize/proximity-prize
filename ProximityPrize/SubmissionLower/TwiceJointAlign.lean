import ProximityPrize.SubmissionLower.TwiceJointMotion
import ProximityPrize.SubmissionLower.TwiceJointCap
import ProximityPrize.SubmissionLower.TwiceMotionJ
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

namespace Iris71.Certificate
variable {mode n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ}
variable {R Q w : ℚ} {P : Residual4 R} {U : Residual3 R}

def jointJTest (n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
  decide (z ≤ «X») && jointLimit n S t s b v r «X» p p₂ p₃ i &&
    motionJTest n S a T («X»-z) p u l f i

theorem jointJTest.sound {V : Residual4 R} (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s)
    (hb : 0 < b) (hr : 0 < r)
    (h : jointJTest n S t s b v r z a T «X» p p₂ p₃ u l f i = true)
    (hP : rat S t < w → P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
    (hSlope : P.r₁ ≤ 1 - shadowRate (rat S s)*(w-shadowGate))
    (hQ : rat r v ≤ Q) (hR : strip n i < R)
    (hlink : R ≤ min 1 (1+4*P.r₁-4*V.r₁)*V.r₄)
    (hcost : (max 0 (w-rat S z-rat S a*(1-V.r₁)))^2 ≤
      (rat S T)^2*(V.r₁^2-V.r₂)) :
    w ≤ rat S «X» := by
  by_contra! hw
  simp only [jointJTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hz,hp⟩,hm⟩ := h
  have hS₀ : 0 < S := by omega
  have hR₀ := (strip_nonneg n i).trans_lt hR
  have hcap := jointLimit.sound hn hS hs hb hr hp hP hSlope hQ hR hw
  let y := min 1 (1+4*P.r₁-4*V.r₁)
  have hy : 0 < y := pos_of_mul_pos_left (hR₀.trans_le hlink) (hR₀.le.trans V.rank₄)
  have hy₁ : y ≤ 1 := min_le_left ..
  have ha : 4*V.r₁+y ≤ 1+4*rat S p := by
    have hd : y ≤ 1+4*P.r₁-4*V.r₁ := min_le_right ..
    linarith only [hd,hcap]
  have h₁ := V.toResidual3.pos₁ hR₀
  have h₂ := V.toResidual3.pos₂ hR₀
  have h₃ := V.toResidual3.pos₃ hR₀
  have hvol : V.r₁^2*R ≤ y*V.r₂^3 := by
    calc
      _ ≤ V.r₁^2*(y*V.r₄) := mul_le_mul_of_nonneg_left hlink (sq_nonneg _)
      _ = y*(V.r₁^2*V.r₄) := by ring
      _ ≤ y*V.r₂^3 := by
        apply mul_le_mul_of_nonneg_left _ hy.le
        apply le_of_mul_le_mul_left _ h₂
        calc
          _ = V.r₁^2*(V.r₂*V.r₄) := by ring
          _ ≤ V.r₁^2*V.r₃^2 := mul_le_mul_of_nonneg_left V.hodge₃ (sq_nonneg _)
          _ = (V.r₁*V.r₃)^2 := by ring
          _ ≤ (V.r₂^2)^2 := pow_le_pow_left₀ (mul_nonneg h₁.le h₃.le) V.hodge₂ _
          _ = _ := by ring
  have hlt := motionJTest.sound hS₀ hn hm hR h₁ hy h₂.le hy₁ ha hvol hcost
  rw [rat_sub hz] at hlt
  linarith only [hlt,hw]

def jointTest (mode n S t s b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
  if mode = 3 then jointGTest n S t s b v r z a T «X» p p₂ p₃ u l f i
  else if mode = 4 then jointHTest n S t s b v r z a T «X» p p₂ p₃ u l i
  else jointJTest n S t s b v r z a T «X» p p₂ p₃ u l f i

theorem jointTest.sound {a₀ z₀ : ℚ}
    (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s) (hb : 0 < b) (hr : 0 < r)
    (h : jointTest mode n S t s b v r z a T «X» p p₂ p₃ u l f i = true)
    (hP : rat S t < w → P.pressureAt (w-rat S t) (rat S s) (rat S b) Q)
    (hSlope : P.r₁ ≤ 1 - shadowRate (rat S s)*(w-shadowGate))
    (hQ : rat r v ≤ Q) (hR : strip n i < R)
    (hlink : Motion.Alignment P mode U)
    (ha : a₀ ≤ rat S a) (hz : z₀ ≤ rat S z)
    (hcost : (max 0 (w-z₀-a₀*(1-U.r₁)))^2 ≤ (rat S T)^2*(U.r₁^2-U.r₂)) :
    w ≤ rat S «X» := by
  have hc : (max 0 (w-rat S z-rat S a*(1-U.r₁)))^2 ≤ (rat S T)^2*(U.r₁^2-U.r₂) := by
    exact le_trans (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
      (sub_le_sub (sub_le_sub_left hz _) (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr U.bound)))) 2)
      hcost
  cases hlink with
  | base V hv => exact jointGTest.sound hn hS hs hb hr h hP hSlope hQ hR hv hc
  | left => exact jointHTest.sound hn hS hs hb hr h hP hSlope hQ hR hc
  | right V hv => exact jointJTest.sound hn hS hs hb hr h hP hSlope hQ hR hv hc

end Iris71.Certificate
end Twice
