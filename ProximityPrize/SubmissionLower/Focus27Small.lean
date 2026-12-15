import ProximityPrize.SubmissionLower.Focus27Start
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

def small0:Bank:= ⟨⟨525,731,155,27532⟩,4311162552320,7786487689⟩

private theorem small0_pole:P1_7_1.groupedPoleMoment 731 155 ≤ 7786487689:=by
  have partial0:MiscMom.lp (fun i => ZPoleFast.tailTermF 731 155 (Nat.add i 1)) 0 = 0:=rfl
  have partial1:=Source.block_sum 192 386588004 partial0 (by decide +kernel)
  have partial2:=Source.block_sum 118 1432294688 partial1 (by decide +kernel)
  exact Source.budget_from_sum 731 155 7786487689 1432294688 (by decide) partial2 (by decide +kernel)

theorem small0_ok:BankOK small0:=by
  have six:=P1_7_1_2.six_nodeRows small0.shape (by decide) (by decide)
  have num:262144 * P1_7_1_2.sixPerNode (525-2*155) 155 = 6*4311162552320:=by decide
  change 6 * P1_7_1.nodeRows small0.shape =
    262144 * P1_7_1_2.sixPerNode (525-2*155) 155 at six
  exact ⟨Nat.eq_of_mul_eq_mul_left (by decide:0 < 6) (six.trans num),
    small0_pole,by decide⟩

theorem small0_width {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    small0.shape.J < 131071-h ∧ WidthGuard small0 179633 h 0:=by
  change 155 < 131071-h ∧ 731*(131071-h) < 525*179633-2*h*0
  omega

theorem small0_margin2 {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    Surplus small0 h (entry small0 h 0) 2 1 1:=by
  have loss:=loss_value small0.shape 2 1 1 2630270392759438 (by decide +kernel)
  unfold Surplus
  rw [loss]
  norm_num [entry,debit,fullVolume,cutoffCount,triangle,small0] <;> omega

def small1:Bank:= ⟨⟨700,974,207,36948⟩,10208212418560,24514767666⟩

private theorem small1_pole:P1_7_1.groupedPoleMoment 974 207 ≤ 24514767666:=by
  have partial0:MiscMom.lp (fun i => ZPoleFast.tailTermF 974 207 (Nat.add i 1)) 0 = 0:=rfl
  have partial1:=Source.block_sum 192 534099072 partial0 (by decide +kernel)
  have partial2:=Source.block_sum 192 3708092097 partial1 (by decide +kernel)
  have partial3:=Source.block_sum 30 4524639638 partial2 (by decide +kernel)
  exact Source.budget_from_sum 974 207 24514767666 4524639638 (by decide) partial3 (by decide +kernel)

theorem small1_ok:BankOK small1:=by
  have six:=P1_7_1_2.six_nodeRows small1.shape (by decide) (by decide)
  have num:262144 * P1_7_1_2.sixPerNode (700-2*207) 207 = 6*10208212418560:=by decide
  change 6 * P1_7_1.nodeRows small1.shape =
    262144 * P1_7_1_2.sixPerNode (700-2*207) 207 at six
  exact ⟨Nat.eq_of_mul_eq_mul_left (by decide:0 < 6) (six.trans num),
    small1_pole,by decide⟩

theorem small1_width {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    small1.shape.J < 131071-h ∧ WidthGuard small1 179633 h 3:=by
  change 207 < 131071-h ∧ 974*(131071-h) < 700*179633-2*h*3
  omega

theorem small1_margin2 {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    Surplus small1 h (entry small1 h 3) 2 1 1:=by
  have partial0:MiscMom.lp (fun i => layerLoss small1.shape 2 1 1 (i+1)) 0 = 0:=rfl
  have partial1:=Source.block_sum 192 11185419881993232 partial0 (by decide +kernel)
  have partial2:=Source.block_sum 15 11232019025148636 partial1 (by decide +kernel)
  have loss:=loss_value small1.shape 2 1 1 11232019025148636 partial2
  unfold Surplus
  rw [loss]
  norm_num [entry,debit,fullVolume,cutoffCount,triangle,small1] <;> omega

def small2:Bank:= ⟨⟨1700,2366,503,85116⟩,145692023586816,849447480227⟩

private theorem small2_pole:P1_7_1.groupedPoleMoment 2366 503 ≤ 849447480227:=by
  have partial0:MiscMom.lp (fun i => ZPoleFast.tailTermF 2366 503 (Nat.add i 1)) 0 = 0:=rfl
  have partial1:=Source.block_sum 192 1374488448 partial0 (by decide +kernel)
  have partial2:=Source.block_sum 192 10439268096 partial1 (by decide +kernel)
  have partial3:=Source.block_sum 192 33623629009 partial2 (by decide +kernel)
  have partial4:=Source.block_sum 192 75489842780 partial3 (by decide +kernel)
  have partial5:=Source.block_sum 192 138369211184 partial4 (by decide +kernel)
  have partial6:=Source.block_sum 46 156590696657 partial5 (by decide +kernel)
  exact Source.budget_from_sum 2366 503 849447480227 156590696657 (by decide) partial6 (by decide +kernel)

theorem small2_ok:BankOK small2:=by
  have six:=P1_7_1_2.six_nodeRows small2.shape (by decide) (by decide)
  have num:262144 * P1_7_1_2.sixPerNode (1700-2*503) 503 = 6*145692023586816:=by decide
  change 6 * P1_7_1.nodeRows small2.shape =
    262144 * P1_7_1_2.sixPerNode (1700-2*503) 503 at six
  exact ⟨Nat.eq_of_mul_eq_mul_left (by decide:0 < 6) (six.trans num),
    small2_pole,by decide⟩

theorem small2_width {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    small2.shape.J < 131071-h ∧ WidthGuard small2 179633 h 19:=by
  change 503 < 131071-h ∧ 2366*(131071-h) < 1700*179633-2*h*19
  omega

theorem small2_margin2 {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    Surplus small2 h (entry small2 h 19) 2 1 1:=by
  have partial0:MiscMom.lp (fun i => layerLoss small2.shape 2 1 1 (i+1)) 0 = 0:=rfl
  have partial1:=Source.block_sum 192 560619305197550736 partial0 (by decide +kernel)
  have partial2:=Source.block_sum 192 814413956704914720 partial1 (by decide +kernel)
  have partial3:=Source.block_sum 119 852287979009847842 partial2 (by decide +kernel)
  have loss:=loss_value small2.shape 2 1 1 852287979009847842 partial3
  unfold Surplus
  rw [loss]
  norm_num [entry,debit,fullVolume,cutoffCount,triangle,small2] <;> omega


end Supply

end
end Koala6980.Rise09
