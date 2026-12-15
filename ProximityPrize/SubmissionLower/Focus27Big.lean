import ProximityPrize.SubmissionLower.Focus27Tall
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

def big0:Bank:= ⟨⟨525,731,155,18887⟩,4311162552320,7786487689⟩

theorem big0_ok:BankOK big0:=Source.withSeeds_ok small0_ok 18887

theorem big0_width {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    big0.shape.J < 131071-h ∧ WidthGuard big0 179633 h 0:=by
  change 155 < 131071-h ∧ 731*(131071-h) < 525*179633-2*h*0
  omega

theorem big0_margin2 {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    Surplus big0 h (entry big0 h 0) 2 1 8:=by
  have loss:=loss_value big0.shape 2 1 8 1191686353495612 (by decide +kernel)
  unfold Surplus
  rw [loss]
  norm_num [entry,debit,fullVolume,cutoffCount,triangle,big0] <;> omega

def big1:Bank:= ⟨⟨700,974,207,25318⟩,10208212418560,24514767666⟩

theorem big1_ok:BankOK big1:=Source.withSeeds_ok small1_ok 25318

theorem big1_width {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    big1.shape.J < 131071-h ∧ WidthGuard big1 179633 h 3:=by
  change 207 < 131071-h ∧ 974*(131071-h) < 700*179633-2*h*3
  omega

theorem big1_margin2 {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    Surplus big1 h (entry big1 h 3) 2 1 8:=by
  have partial0:MiscMom.lp (fun i => layerLoss big1.shape 2 1 8 (i+1)) 0 = 0:=rfl
  have partial1:=Source.block_sum 192 5059337055060672 partial0 (by decide +kernel)
  have partial2:=Source.block_sum 15 5078778305269968 partial1 (by decide +kernel)
  have loss:=loss_value big1.shape 2 1 8 5078778305269968 partial2
  unfold Surplus
  rw [loss]
  norm_num [entry,debit,fullVolume,cutoffCount,triangle,big1] <;> omega

def big2:Bank:= ⟨⟨1700,2366,503,58434⟩,145692023586816,849447480227⟩

theorem big2_ok:BankOK big2:=Source.withSeeds_ok small2_ok 58434

theorem big2_width {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    big2.shape.J < 131071-h ∧ WidthGuard big2 179633 h 19:=by
  change 503 < 131071-h ∧ 2366*(131071-h) < 1700*179633-2*h*19
  omega

theorem big2_margin2 {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    Surplus big2 h (entry big2 h 19) 2 1 8:=by
  have partial0:MiscMom.lp (fun i => layerLoss big2.shape 2 1 8 (i+1)) 0 = 0:=rfl
  have partial1:=Source.block_sum 192 258538145154264192 partial0 (by decide +kernel)
  have partial2:=Source.block_sum 192 370140377888811264 partial1 (by decide +kernel)
  have partial3:=Source.block_sum 119 386140198047175152 partial2 (by decide +kernel)
  have loss:=loss_value big2.shape 2 1 8 386140198047175152 partial3
  unfold Surplus
  rw [loss]
  norm_num [entry,debit,fullVolume,cutoffCount,triangle,big2] <;> omega

def big3:Bank:= ⟨⟨4100,5707,1214,150163⟩,2041558719528960,28707652050999⟩

theorem big3_ok:BankOK big3:=Source.withSeeds_ok small3_ok 150163

theorem big3_width {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    big3.shape.J < 131071-h ∧ WidthGuard big3 179633 h 61:=by
  change 1214 < 131071-h ∧ 5707*(131071-h) < 4100*179633-2*h*61
  omega

theorem big3_margin2 {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    Surplus big3 h (entry big3 h 61) 2 1 8:=by
  have partial0:MiscMom.lp (fun i => layerLoss big3.shape 2 1 8 (i+1)) 0 = 0:=rfl
  have partial1:=Source.block_sum 192 11891961597150898048 partial0 (by decide +kernel)
  have partial2:=Source.block_sum 192 20983134123007180544 partial1 (by decide +kernel)
  have partial3:=Source.block_sum 192 27609051006345479808 partial2 (by decide +kernel)
  have partial4:=Source.block_sum 192 32089348338149867008 partial3 (by decide +kernel)
  have partial5:=Source.block_sum 192 34728065450603095424 partial4 (by decide +kernel)
  have partial6:=Source.block_sum 192 35813945496077843712 partial5 (by decide +kernel)
  have partial7:=Source.block_sum 62 35878603513863347946 partial6 (by decide +kernel)
  have loss:=loss_value big3.shape 2 1 8 35878603513863347946 partial7
  unfold Surplus
  rw [loss]
  norm_num [entry,debit,fullVolume,cutoffCount,triangle,big3] <;> omega

end Supply



end
end Koala6980.Rise09
