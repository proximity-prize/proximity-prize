import ProximityPrize.SubmissionLower.Focus27Fixed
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

theorem loss_value (s:Shape) (a d v m:ℕ)
    (test:MiscMom.lp (fun i => layerLoss s a d v (i+1)) s.J = m) :
    avoidLoss s a d v = m:=by
  rw [MiscMom.lp_eq (fun i => layerLoss s a d v (i+1)) (fun i => layerLoss s a d v (i+1))
    (fun _ => rfl),P1_7_1_3.evaluate_eq] at test
  exact test

def entry (b:Bank) (h r:ℕ):=cutoffCount b.shape 179633 h r

def start:Bank:= ⟨⟨80,111,24,949⟩,16226713600,4477423⟩

private theorem start_pole:P1_7_1.groupedPoleMoment 111 24 ≤ 4477423:=
  ZPoleFast.certified_of_fast 111 24 4477423 (by decide) (by decide +kernel)

theorem start_ok:BankOK start:=by
  have six:=P1_7_1_2.six_nodeRows start.shape (by decide) (by decide)
  have num:262144 * P1_7_1_2.sixPerNode (80-2*24) 24 = 6*16226713600:=by decide
  change 6 * P1_7_1.nodeRows start.shape =
    262144 * P1_7_1_2.sixPerNode (80-2*24) 24 at six
  exact ⟨Nat.eq_of_mul_eq_mul_left (by decide:0 < 6) (six.trans num),
    start_pole,by decide⟩

theorem start_width {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    start.shape.J < 131071-h ∧ WidthGuard start 179633 h 0:=by
  change 24 < 131071-h ∧ 111*(131071-h) < 80*179633-2*h*0
  omega

theorem start_margin {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    debit h start < triangle start.shape.U * fullVolume start.shape.B start.shape.J
      (entry start h 0) (131071-h):=by
  norm_num [entry,debit,fullVolume,cutoffCount,triangle,start] <;> omega

def early:Bank:= ⟨⟨110,152,34,1473⟩,42443735040,15833621⟩

private theorem early_pole:P1_7_1.groupedPoleMoment 152 34 ≤ 15833621:=
  ZPoleFast.certified_of_fast 152 34 15833621 (by decide) (by decide +kernel)

theorem early_ok:BankOK early:=by
  have six:=P1_7_1_2.six_nodeRows early.shape (by decide) (by decide)
  have num:262144 * P1_7_1_2.sixPerNode (110-2*34) 34 = 6*42443735040:=by decide
  change 6 * P1_7_1.nodeRows early.shape =
    262144 * P1_7_1_2.sixPerNode (110-2*34) 34 at six
  exact ⟨Nat.eq_of_mul_eq_mul_left (by decide:0 < 6) (six.trans num),
    early_pole,by decide⟩

theorem early_width {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    early.shape.J < 131071-h ∧ WidthGuard early 179633 h 4:=by
  change 34 < 131071-h ∧ 152*(131071-h) < 110*179633-2*h*4
  omega

theorem early_margin {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    debit h early < triangle early.shape.U * fullVolume early.shape.B early.shape.J
      (entry early h 4) (131071-h):=by
  norm_num [entry,debit,fullVolume,cutoffCount,triangle,early] <;> omega

def late:Bank:= ⟨⟨650,901,202,12004⟩,8491022417920,18724278465⟩

private theorem late_pole:P1_7_1.groupedPoleMoment 901 202 ≤ 18724278465:=by
  have partial0:MiscMom.lp (fun i => ZPoleFast.tailTermF 901 202 (Nat.add i 1)) 0 = 0:=rfl
  have partial1:=Source.block_sum 192 490026928 partial0 (by decide +kernel)
  have partial2:=Source.block_sum 192 3353563588 partial1 (by decide +kernel)
  have partial3:=Source.block_sum 20 3829372908 partial2 (by decide +kernel)
  exact Source.budget_from_sum 901 202 18724278465 3829372908 (by decide) partial3 (by decide +kernel)

theorem late_ok:BankOK late:=by
  have six:=P1_7_1_2.six_nodeRows late.shape (by decide) (by decide)
  have num:262144 * P1_7_1_2.sixPerNode (650-2*202) 202 = 6*8491022417920:=by decide
  change 6 * P1_7_1.nodeRows late.shape =
    262144 * P1_7_1_2.sixPerNode (650-2*202) 202 at six
  exact ⟨Nat.eq_of_mul_eq_mul_left (by decide:0 < 6) (six.trans num),
    late_pole,by decide⟩

theorem late_width {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    late.shape.J < 131071-h ∧ WidthGuard late 179633 h 76:=by
  change 202 < 131071-h ∧ 901*(131071-h) < 650*179633-2*h*76
  omega

theorem late_margin {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    debit h late < triangle late.shape.U * fullVolume late.shape.B late.shape.J
      (entry late h 76) (131071-h):=by
  norm_num [entry,debit,fullVolume,cutoffCount,triangle,late] <;> omega

def helper:Bank:= ⟨⟨355,493,107,5685⟩,1359851028480,1649370788⟩

private theorem helper_pole:P1_7_1.groupedPoleMoment 493 107 ≤ 1649370788:=by
  have partial0:MiscMom.lp (fun i => ZPoleFast.tailTermF 493 107 (Nat.add i 1)) 0 = 0:=rfl
  have partial1:=Source.block_sum 192 238810452 partial0 (by decide +kernel)
  have partial2:=Source.block_sum 22 317875445 partial1 (by decide +kernel)
  exact Source.budget_from_sum 493 107 1649370788 317875445 (by decide) partial2 (by decide +kernel)

theorem helper_ok:BankOK helper:=by
  have six:=P1_7_1_2.six_nodeRows helper.shape (by decide) (by decide)
  have num:262144 * P1_7_1_2.sixPerNode (355-2*107) 107 = 6*1359851028480:=by decide
  change 6 * P1_7_1.nodeRows helper.shape =
    262144 * P1_7_1_2.sixPerNode (355-2*107) 107 at six
  exact ⟨Nat.eq_of_mul_eq_mul_left (by decide:0 < 6) (six.trans num),
    helper_pole,by decide⟩

theorem helper_width {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    helper.shape.J < 131071-h ∧ WidthGuard helper 179633 h 10:=by
  change 107 < 131071-h ∧ 493*(131071-h) < 355*179633-2*h*10
  omega

theorem helper_margin2 {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    Surplus helper h (entry helper h 10) 2 2 1:=by
  have loss:=loss_value helper.shape 2 2 1 19411923664980 (by decide +kernel)
  unfold Surplus
  rw [loss]
  norm_num [entry,debit,fullVolume,cutoffCount,triangle,helper] <;> omega

theorem helper_margin8 {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    Surplus helper h (entry helper h 10) 8 1 1:=by
  have loss:=loss_value helper.shape 8 1 1 18008338752924 (by decide +kernel)
  unfold Surplus
  rw [loss]
  norm_num [entry,debit,fullVolume,cutoffCount,triangle,helper] <;> omega

theorem helper_margin1 {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    Surplus helper h (entry helper h 10) 1 1 55:=by
  have loss:=loss_value helper.shape 1 1 55 19301854692912 (by decide +kernel)
  unfold Surplus
  rw [loss]
  norm_num [entry,debit,fullVolume,cutoffCount,triangle,helper] <;> omega


end Supply

end
end Koala6980.Rise09
