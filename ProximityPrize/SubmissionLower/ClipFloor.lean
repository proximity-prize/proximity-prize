import ProximityPrize.SubmissionLower.ClipPhysical
import ProximityPrize.SubmissionLower.ClipPole
-- Adapted from the rectangle rank floor in Mahmoud514 #789.
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace KoalaRect.Clip82
noncomputable section
open Finset Polynomial K1_14 K1_14_1
open K1 (I)
open K1_14_1_5 (trueWidth trueWidth_eq_add)
open P1_7_1 (poleRows nodeRows groupedPoleMoment)
open scoped BigOperators
theorem rectAmbient_volume (h : ℕ) (s : Shape) (W : ℕ) (U : Fin 2 → ℕ)
    (hraw : h ≤ 131071) (hw : rawWidthCond h s W) :
    Module.finrank L (rectAmbient h s W U) =
      Fintype.card (Slice U s.U) * shapeSum s (fun q j => W+1+j - q*(131071-h)) +
        2*h*Fintype.card (Slice U s.U)*P1_7_1.poleRows s := by
  rw [KoalaRect.Clip82.rectAmbient_finrank _ _ _ _]
  have hsum : shapeSum s (trueWidth h s W) =
      shapeSum s (fun q j => W+1+j - q*(131071-h)) + 2*h*P1_7_1.poleRows s := by
    unfold P1_7_1.poleRows shapeSum
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro j hj
    exact trueWidth_eq_add hraw hw (by simpa using hq) (by simpa using hj)
  rw [hsum]
  ring
theorem rectRankFloor {h : ℕ} (hpos : 0 < h) (hraw : h ≤ 131070) (hchar : h < K1.p)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) (s : Shape) (W : ℕ)
    (U : Fin 2 → ℕ) (hu : ∀ z, U z ≤ s.U) (hs : s.B < K1.p) (hw : rawWidthCond h s W)
    {nodes moment : ℕ} (hnodes : nodeRows s ≤ nodes) (hmoment : groupedPoleMoment s.B s.J ≤ moment) :
    Fintype.card (Slice U s.U) * shapeSum s (fun q j => W+1+j-q*(131071-h)) ≤
      Fintype.card (Slice U s.U)*nodes + h*(U 0 + U 1 + 2)*moment + ∑ t ∈ range (W+1), Module.finrank FX (rectEvaluated Crt word s t U) := by
  have hvol := KoalaRect.Clip82.rectAmbient_volume h s W U (hraw.trans (by decide)) hw
  have hphys := KoalaRect.Clip82.rectPhysical_bound h word s W U
  have hpole := KoalaRectPole.Clip82.pole_bound hpos hchar Crt word s hs W U hu (seedSupport U) (fun _ hp => hp)
  unfold KoalaRectPole.Clip82.poleDebit at hpole
  have hsum := rectTelescope hraw Crt word s W U
  have hm := Nat.mul_le_mul_left (h*(U 0+U 1+2)) hmoment
  have hn := Nat.mul_le_mul_left (Fintype.card (Slice U s.U)) hnodes
  rw [show 2*h*poleRows s*Fintype.card (Slice U s.U) = 2*h*Fintype.card (Slice U s.U)*poleRows s by ring] at hpole
  unfold rectContacted at hphys
  unfold rectComplete at hsum
  omega
#print axioms rectRankFloor
end
end KoalaRect.Clip82
