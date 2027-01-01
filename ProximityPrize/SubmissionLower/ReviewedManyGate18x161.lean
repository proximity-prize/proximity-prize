import ProximityPrize.SubmissionLower.Schedule18
import ProximityPrize.SubmissionLower.ReviewedManyGate18x126
import ProximityPrize.SubmissionLower.ManyGate18x164
import ProximityPrize.SubmissionLower.ManyGate18x164
import ProximityPrize.SubmissionLower.ManyGate18x164
import ProximityPrize.SubmissionLower.ManyGate18x164
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers
theorem ng1r:CorrectRows (multiCheck feeRule claims) na8U:=
 auditRows (f:=multiCheck feeRule claims) (xs:=na8U) (by decide+kernel)
theorem ng1s:CorrectRows (multiCheck feeRule claims) na8V:=
 auditRows (f:=multiCheck feeRule claims) (xs:=na8V) (by decide+kernel)
theorem ng1t:CorrectRows (multiCheck feeRule claims) na8W:=
 auditRows (f:=multiCheck feeRule claims) (xs:=na8W) (by decide+kernel)
theorem ng1u:CorrectRows (multiCheck feeRule claims) na8X:=
 auditRows (f:=multiCheck feeRule claims) (xs:=na8X) (by decide+kernel)
end Aster71.Contact.Window18
end
