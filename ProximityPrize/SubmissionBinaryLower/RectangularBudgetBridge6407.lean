import ProximityPrize.SubmissionBinaryLower.RectangularRegular6407
import ProximityPrize.SubmissionBinaryLower.RectangularOrdinateGraded6407
import ProximityPrize.SubmissionBinaryLower.OrderProfile
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407RectangularBudgetBridge

open B6401ContactKerD B6401QuotInterp B6402MixedDegree B6402PrimarySystem B6402RegularSystem
open B6407RectangularOrdinate B6407RectangularOrdinateCount B6407RectangularOrdinateGraded
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

private theorem seeds0 (m s : ℕ) : Fintype.card (Seeds m s 0 0)=rankKerD m s := by
  simpa only [zero_mul,add_zero,zero_add,mul_one] using
    B6402Moments.local_dim m s 0 0 (by simp)

theorem seedfree {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I]
    (F : ContactPoly (Polynomial K)) (w W s m b J : ℕ) (pos : 0<w)
    (size : 2*m≤J+s) (bm : b≤m) (seed : mixed 0 F=0)
    (budget : Fintype.card I*(rankKerD m s+(b*(J+s-2*m+1)+b*(b-1)))+
      rectCount w (W-wdeg w F) (s-1) (J-ydeg F) <
      rectCount w W s J+Fintype.card I*rankKerD (m-2) (s-1)) :
    B6407RectangularRegular.Surplus (I:=I) F w W s 0 0 0 m b J := by
  unfold B6407RectangularRegular.Surplus
  simp only [seeds0,seed,Nat.sub_zero,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
  rw [slot_card _ _ _ _ pos,slot_card _ _ _ _ pos,card_tests m s b J 0 size bm]
  simpa only [Nat.zero_add,Nat.mul_one] using budget

theorem graded {K : Type} [Field K] [CharP K 2] {I : Type*} [Fintype I]
    (F : ContactPoly (Polynomial K)) (w W s m b J q T H : ℕ) (pos : 0<w)
    (size : 2*m≤J+s) (bm : b≤m)
    (budget : Fintype.card I*(rankKerD m s*(T+1)+(b*(J+s-2*m+1)+b*(b-1))*(T+s*H+1))+
      rectCount w (W-wdeg w F) (s-1) (J-ydeg F)*(T+1) <
      rectCount w W s J*(T+1-q*(J+s))+
        Fintype.card I*(rankKerD (m-2) (s-1)*(T-H+1-q*((s-1)+2*(m-2))))) :
    B6407RectangularRegular.Surplus (I:=I) F w W s q T H m b J := by
  unfold B6407RectangularRegular.Surplus
  rw [card_tests m s b J (T+s*H) size bm]
  have co := source_upper w (W-wdeg w F) (s-1) q (T-mixed q F) (J-ydeg F) pos
  have co' := co.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sub_le _ _) _))
  have src := source_lower w W s q T J pos
  have pri := (seeds_bounds m s q T).2
  have aux := (seeds_bounds (m-2) (s-1) q (T-H)).1
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right pri _)) co').trans_lt
    (budget.trans_le (Nat.add_le_add src (Nat.mul_le_mul_left _ aux)))

end ProximityPrize.SubmissionBinaryLower.B6407RectangularBudgetBridge
