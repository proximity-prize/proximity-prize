import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

def TerminalSiteKind.bandOne : TerminalSiteKind → ℤ
  | .one => 1 | _ => 0

def TerminalPointNumbers.bandContact (n : TerminalPointNumbers) (k : TerminalSiteKind) : ℤ :=
  4*n.poleV+4*k.lowAllowance+
    min (n.secondDenominator+n.leading+2*(n.secondNumerator-3*n.terminalDenominator)+2*n.resultantDirection-n.terminalVOrder)
      (n.secondNumerator-n.terminalDenominator+n.resultantDirection+n.finalSource+n.firstDenominator+n.secondCoefficient+n.terminalVOrder)

def TerminalPointNumbers.bandBlock (n : TerminalPointNumbers) (k : TerminalSiteKind) : ℤ :=
  if n.secondNumerator>3*n.terminalDenominator then 4*(max (n.bandContact k) 0 / 4) else 0

def TerminalPointNumbers.bandEstimate (n : TerminalPointNumbers) (k : TerminalSiteKind) : Prop :=
  29*n.secondNumerator+40*n.poleV ≤ 109*n.terminalDenominator+16*n.finalSource+19*n.firstDirection+
    10*n.bandBlock k + (59*k.lowAllowance-10*k.bandOne-63*k.threeCredit)

def TerminalPointNumbers.bandDenominator (n : TerminalPointNumbers) (k : TerminalSiteKind) : Prop :=
  2*n.poleV-2*n.terminalDenominator+n.shiftedLoss-n.determinant≤6*k.lowAllowance-k.bandOne-5*k.threeCredit

def TerminalPointNumbers.bandCombined (n : TerminalPointNumbers) (k : TerminalSiteKind) : Prop :=
  4*n.poleV-n.bandBlock k≤7*n.terminalDenominator-n.secondNumerator-2*(n.shiftedLoss-n.determinant)+
    12*k.lowAllowance-2*k.bandOne-10*k.threeCredit

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
