import ProximityPrize.SubmissionBinaryLower.TransportLossCutsNative6412
import ProximityPrize.SubmissionBinaryLower.R3HigherJointYBoundStrong6416
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalTransportSmallRowsNative6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalTransportSmallRowsJoint6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalTransportLogRows6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalTransportLogRowsJoint6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalPhysical
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalTransportSmallRows
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalTransportLogRows
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalTransportLossRows
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

theorem TerminalComparisonRows.exclude_transport_small {x : ℕ→ℚ}
    (z : TerminalComparisonRows x) (row : terminalTransportSmall.Predicate18 x)
    (rowTight : terminalTransportSmall.Predicate30 x)
    (combined : terminalTransportSmallNative6412.Winner x)
    (strong : terminalTransportSmallNative6412.ExtraCost6416 x) : False := by
  rcases z.scope with ⟨w,hi,hc,np,_⟩|⟨gate,fit,hi,lo,jp⟩
  · exact terminalTransportSmallNative6412.exclude_rows x ⟨z.base0,z.base1,z.base2,z.base3,z.base4,z.base5,z.base6,z.base7,z.base8,z.base9,z.base10,z.base11,z.base12,z.base13,z.base14,z.base15,z.base16,z.base17, row, rowTight, z.dyNonneg⟩
      (by unfold terminalTransportSmallNative6412.P100; linarith)
      (by unfold terminalTransportSmallNative6412.P101; linarith)
      (by unfold terminalTransportSmallNative6412.P106; linarith)
      np z.first z.fourth z.shifted z.polar combined z.price strong
  · exact terminalTransportSmallJoint6412.exclude_rows x ⟨z.base0,z.base1,z.base2,z.base3,z.base4,z.base5,z.base6,z.base7,z.base8,z.base9,z.base10,z.base11,z.base12,z.base13,z.base14,z.base15,z.base16,z.base17, row, rowTight, z.dyNonneg⟩
      (by unfold terminalTransportSmallJoint6412.P102; linarith)
      (by unfold terminalTransportSmallJoint6412.P105; linarith)
      (by unfold terminalTransportSmallJoint6412.P107; linarith)
      (by unfold terminalTransportSmallJoint6412.P109; linarith)
      jp z.first z.fourth z.shifted z.polar combined strong

theorem TerminalComparisonRows.exclude_transport_log {x : ℕ→ℚ}
    (z : TerminalComparisonRows x) (row : terminalTransportLog.Predicate18 x)
    (rowTight : terminalTransportLog.Predicate18Tight x) : False := by
  rcases z.scope with ⟨w,hi,hc,np,_⟩|⟨gate,fit,hi,lo,jp⟩
  · exact terminalTransportLog6412.exclude_rows x z.intercept ⟨z.base0,z.base1,z.base2,z.base3,z.base4,z.base5,z.base6,z.base7,z.base8,z.base9,z.base10,z.base11,z.base12,z.base13,z.base14,z.base15,z.base16,z.base17,row⟩
      rowTight (by unfold terminalTransportLog6412.P100; linarith)
      (by unfold terminalTransportLog6412.P101; linarith)
      (by unfold terminalTransportLog6412.P106; linarith) np z.second z.shifted
  · exact terminalTransportLogJoint6412.exclude_rows x z.intercept ⟨z.base0,z.base1,z.base2,z.base3,z.base4,z.base5,z.base6,z.base7,z.base8,z.base9,z.base10,z.base11,z.base12,z.base13,z.base14,z.base15,z.base16,z.base17,row⟩
      rowTight (by unfold terminalTransportLogJoint6412.P102; linarith)
      (by unfold terminalTransportLogJoint6412.P105; linarith)
      (by unfold terminalTransportLogJoint6412.P107; linarith)
      (by unfold terminalTransportLogJoint6412.P109; linarith) jp z.second z.shifted z.first

structure JointHigherRows6416 (x : ℕ→ℚ) : Prop where
  rd : terminalTransportLoss.Predicate17 x
  re : terminalTransportLoss.Predicate26 x
  rf : terminalTransportLoss.Predicate28 x
  rg : terminalTransportLoss.Predicate1350 x
  rh : terminalTransportLoss.Predicate1351 x
  ri : terminalTransportLoss.Predicate1352 x
  cost0 : transportLossCutsNative6412.HighCost0 x
  cost1 : transportLossCutsNative6412.HighCost1 x
  gate : PXLJointLocatorRowsStrong.Aux102 x
  fit : PXLJointLocatorRowsStrong.Aux105 x
  lo : PXLJointLocatorRowsStrong.Aux107 x
  hi : PXLJointLocatorRowsStrong.Aux109 x
  price : flatWronskianJoint6412.PriceFailure x

theorem TerminalComparisonRows.joint_higher_rows6416 {x : ℕ→ℚ} (z : TerminalComparisonRows x)
    (rd : terminalTransportLoss.Predicate17 x) (re : terminalTransportLoss.Predicate26 x)
    (rf : terminalTransportLoss.Predicate28 x) (rg : terminalTransportLoss.Predicate1350 x)
    (rh : terminalTransportLoss.Predicate1351 x) (ri : terminalTransportLoss.Predicate1352 x)
    (high0 : transportLossCutsNative6412.HighCost0 x)
    (high1 : transportLossCutsNative6412.HighCost1 x) : JointHigherRows6416 x := by
  rcases z.scope with ⟨w,hi,hc,np,_⟩|⟨gate,fit,hi,lo,jp⟩
  · exact (transportLossCutsNative6412.exclude x z rd re rf rg rh ri w hi hc np high0 high1).elim
  · exact ⟨rd,re,rf,rg,rh,ri,high0,high1,gate,fit,lo,hi,jp⟩

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
