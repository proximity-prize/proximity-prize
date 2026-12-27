import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.BranchF32lowi0b068
set_option linter.all false
set_option Elab.async false
section ProofsHighH74G128
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 2200000
set_option maxRecDepth 7200

/-- The middle range is constrained by the high-multiplicity branch or the total mass bound. -/
theorem highBands128 {z y j c x : ℚ} (band : Band53 128 z y j c x) (lo : 2304 ≤ y)
    (hi : y < 8448) : 2*j+1370 ≤ y := by
 rcases band.strong128 rfl with a|⟨a,_,_⟩|⟨a,_,_⟩|⟨a,_,_⟩|⟨a,_,_⟩|⟨a,_,_⟩|⟨a,_,_⟩|⟨_,a,_⟩|a
 all_goals first | exact a | linarith only[lo,a] | skip
 rcases (band.envelope128 rfl).2.2 with h|h|h <;> linarith only[a,h,hi]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end ProofsHighH74G128

section ProofsWideH74G128
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 2200000
set_option maxRecDepth 7200


end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end ProofsWideH74G128
