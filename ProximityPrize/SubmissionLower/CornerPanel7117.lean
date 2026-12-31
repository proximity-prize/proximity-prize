import ProximityPrize.SubmissionLower.FlexPanel7117
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 24000

namespace Atlas71.Physical.Mixed.Numeric
def peakCorner16 : Panel := ⟨x88021_64474,4796,1043,1081,978,0,11130545,14977⟩

theorem peakCorner16_ok : peakCorner16.Conditions := by
  decide +kernel

namespace Flex
def ridgeCorner16 : Panel := ⟨x88021_64474,4808,1032,1042,951,0,11130545,14977⟩

theorem ridgeCorner16_ok : ridgeCorner16.Conditions := by
  decide +kernel
end Flex
end Atlas71.Physical.Mixed.Numeric
