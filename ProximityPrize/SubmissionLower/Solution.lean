import ProximityPrize.SubmissionLower.MiddleThrough33497045
import ProximityPrize.SubmissionLower.OuterProtocol7045
import ProximityPrize.SubmissionLower.W23Mounted7045
import ProximityPrize.SubmissionLower.W23JointNumerics7045

set_option autoImplicit false
set_option Elab.async false

namespace ProximityPrize.Benchmark

theorem candidate : ProtocolClaim 7045 1007 3175 := by
  apply protocol_7045_of_middle
  intro u d M Γ F hlo hhi
  by_cases hEarly : M.overhead ≤ 3349
  · exact Koala7039.middle_122_3349_7045 u d M Γ F hlo hEarly
  exact Koala7039.middle_3350_3439_7045 ⟨Koala7039.w23_joint_numeric, Koala7039.w23_double_pencil⟩
    u d M Γ F (by omega) hhi

#print axioms candidate

end ProximityPrize.Benchmark
