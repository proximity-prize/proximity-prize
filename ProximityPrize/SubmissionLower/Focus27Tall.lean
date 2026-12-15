import ProximityPrize.SubmissionLower.Focus27Small
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxSynthPendingDepth 24
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Rise09
noncomputable section
open Finset Polynomial
open scoped Polynomial Classical BigOperators
open K1 (K I p)
open K1_14 (Shape L Jet FX Seeds Equation atX graphEval jetAt liftPoly)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2 (mass Fits dot)
open K1_14_3 (SeedClosure SeedField Surface Parent ProjectedProduct)
open Research6966 Research6969
open Pade.Native (Sep sheets)
open Part31 (hits degreeCap terminal)
variable {u:P1.Words} {del:Finset I} {M:P1.ModelAt 33949 u del}
  {Γ T:Finset K}
open K1_14_2_2_2_1 (seedDegree seedDegree_le)
open Koala6978.NativeAffineShave (tightAffineFee price_floor_tight)
open K1 (node)
open Part31 (nodes Box Ideals Genuine incident MarkContact cutPrice PairTest losses)
open K1_14_2 (Ambient OnJet toJet eval_toJet ODE fixedAt)
open K1_14_2_2 (Active RowCaps FixedPart ODECaps fixedOn sectionDegree weight sum_dot fits_mono)
open K1_14_2_2_4 (pairCap)
open Lower6960.DifferentialContact (Native)
open Lower6960.HelperPrefix (dual_order_of_tests exceptional_history timesShape)
open Lower6960.PrefixRows (power_caps)
open K1_14_2_2_2_3 (jetEquiv jetEquiv_apply)
open K1_14_3 (NoMovingCommon)

open P1_7 (Bank debit)
open P3_7_1 (BankOK)
open K1_14 (triangle)
open K1_14_1 (evaluated evaluated_shape)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree rowCaps_iff)
open Lower6960.HelperSource (cutoffCount WidthGuard)
open Source (fullVolume Surplus layerLoss avoidLoss)
open Lower6960.PrefixRows (Common Prepared)

section Supply
set_option maxRecDepth 48000
set_option maxHeartbeats 18000000

def small3:Bank:= ⟨⟨4100,5707,1214,179022⟩,2041558719528960,28707652050999⟩

private theorem small3_pole:P1_7_1.groupedPoleMoment 5707 1214 ≤ 28707652050999:=by
  have partial0:MiscMom.lp (fun i => ZPoleFast.tailTermF 5707 1214 (Nat.add i 1)) 0 = 0:=rfl
  have partial1:=Source.block_sum 192 3391543696 partial0 (by decide +kernel)
  have partial2:=Source.block_sum 192 26389362464 partial1 (by decide +kernel)
  have partial3:=Source.block_sum 192 87274092720 partial2 (by decide +kernel)
  have partial4:=Source.block_sum 192 203052351040 partial3 (by decide +kernel)
  have partial5:=Source.block_sum 192 389456734160 partial4 (by decide +kernel)
  have partial6:=Source.block_sum 192 660945818976 partial5 (by decide +kernel)
  have partial7:=Source.block_sum 192 1030226646087 partial6 (by decide +kernel)
  have partial8:=Source.block_sum 192 1506717448918 partial7 (by decide +kernel)
  have partial9:=Source.block_sum 192 2098327329160 partial8 (by decide +kernel)
  have partial10:=Source.block_sum 192 2810737879728 partial9 (by decide +kernel)
  have partial11:=Source.block_sum 192 3647160668757 partial10 (by decide +kernel)
  have partial12:=Source.block_sum 192 4608176176473 partial11 (by decide +kernel)
  have partial13:=Source.block_sum 124 5294133037509 partial12 (by decide +kernel)
  exact Source.budget_from_sum 5707 1214 28707652050999 5294133037509 (by decide) partial13 (by decide +kernel)

theorem small3_ok:BankOK small3:=by
  have six:=P1_7_1_2.six_nodeRows small3.shape (by decide) (by decide)
  have num:262144 * P1_7_1_2.sixPerNode (4100-2*1214) 1214 = 6*2041558719528960:=by decide
  change 6 * P1_7_1.nodeRows small3.shape =
    262144 * P1_7_1_2.sixPerNode (4100-2*1214) 1214 at six
  exact ⟨Nat.eq_of_mul_eq_mul_left (by decide:0 < 6) (six.trans num),
    small3_pole,by decide⟩

theorem small3_width {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    small3.shape.J < 131071-h ∧ WidthGuard small3 179633 h 52:=by
  change 1214 < 131071-h ∧ 5707*(131071-h) < 4100*179633-2*h*52
  omega

theorem small3_margin2 {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    Surplus small3 h (entry small3 h 52) 2 1 1:=by
  have partial0:MiscMom.lp (fun i => layerLoss small3.shape 2 1 1 (i+1)) 0 = 0:=rfl
  have partial1:=Source.block_sum 192 17052611568734595792 partial0 (by decide +kernel)
  have partial2:=Source.block_sum 192 30331855209517588896 partial1 (by decide +kernel)
  have partial3:=Source.block_sum 192 40192257106480243824 partial2 (by decide +kernel)
  have partial4:=Source.block_sum 192 46986135059801600832 partial3 (by decide +kernel)
  have partial5:=Source.block_sum 192 51063603182255214096 partial4 (by decide +kernel)
  have partial6:=Source.block_sum 192 52772576595755889888 partial5 (by decide +kernel)
  have partial7:=Source.block_sum 62 52875771381765762984 partial6 (by decide +kernel)
  have loss:=loss_value small3.shape 2 1 1 52875771381765762984 partial7
  unfold Surplus
  rw [loss]
  norm_num [entry,debit,fullVolume,cutoffCount,triangle,small3] <;> omega


end Supply

end
end Koala6980.Rise09
