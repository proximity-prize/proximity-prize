import ProximityPrize.SubmissionLower.TwiceLiftSupply
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Atlas71.Lift
open _root_.Atlas71.Lift
open _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Iris71.Geo
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {g : Decoders} {w : K} {t : Finset K} {h A B : ℕ}

theorem simple_supply964
    (pk : Packet g w t h) (hlift : HasLift g w t h (45478+h) (3*h))
    (lo : 980 ≤ h) (hi : h ≤ 5433)
    (ha : 0 < A) (ha' : A < p7000) (hb : 0 < B) (hb' : B < p7000) :
    ((57711357/100000000:ℚ) - 162749920/(1000000*h) -
      (12814346/100000000)*(88021/A+88021/B)) * (h*88021) * (A*B*15356474362984) ≤
      ∑ i ∈ Finset.range (horizon h),
        (Module.finrank Ω (liftLayers g w t h A B i (45478+h) (3*h)) : ℚ) :=
  lift_supply pk hlift (by omega) hi ha ha' hb hb'


private theorem repeat_rate964 (lo : 961 ≤ h) (ha : 0 < A) (hb : 0 < B) :
    ((57711357/100000000:ℚ) - 151784763/(1000000*h) -
      (13067700/100000000)*(88021/A+88021/B)) * h ≤
    ((57711357/100000000:ℚ) - 162749920/(1000000*(h+19)) -
      (12814346/100000000)*(88021/A+88021/B)) * (h+19) := by
  let x : ℚ := 88021/A+88021/B
  have hh : (961:ℚ) ≤ h := by exact_mod_cast lo
  have hx : 0 ≤ x := by unfold x; positivity
  have hz := mul_le_mul_of_nonneg_right hh hx
  change ((57711357/100000000:ℚ) - 151784763/(1000000*h) -
      (13067700/100000000)*x) * h ≤
    ((57711357/100000000:ℚ) - 162749920/(1000000*(h+19)) -
      (12814346/100000000)*x) * (h+19)
  have h0 : (h:ℚ) ≠ 0 := by linarith
  have h1 : (h:ℚ)+19 ≠ 0 := by positivity
  rw [sub_mul,sub_mul,sub_mul,sub_mul,div_mul_eq_div_div,div_mul_eq_div_div,
    div_mul_cancel₀ _ h0,div_mul_cancel₀ _ h1]
  linarith only [hx,hz]

theorem repeat_supply964
    (pk : Packet g w t (h+19)) (hlift : HasLift g w t (h+19) (47313+h) (3*h))
    (lo : 961 ≤ h) (hi : h+19 ≤ 5433)
    (ha : 0 < A) (ha' : A < p7000) (hb : 0 < B) (hb' : B < p7000) :
    ((57711357/100000000:ℚ) - 151784763/(1000000*h) -
      (13067700/100000000)*(88021/A+88021/B)) * (h*88021) * (A*B*15356474362984) ≤
      ∑ i ∈ Finset.range (horizon (h+19)),
        (Module.finrank Ω (liftLayers g w t (h+19) A B i (47313+h) (3*h)) : ℚ) := by
  apply le_trans _ (lift_supply pk hlift (by omega) hi ha ha' hb hb')
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← mul_assoc,← mul_assoc _ ((h:ℚ)+19)]
  exact mul_le_mul_of_nonneg_right (repeat_rate964 lo ha hb) (by norm_num)

end Atlas71.Lift
end
end Twice
