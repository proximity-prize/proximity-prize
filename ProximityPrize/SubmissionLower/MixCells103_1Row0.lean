import ProximityPrize.SubmissionLower.MixCells103_0Row2
/- Mixed interpolation adapted from espitau's Proximity Prize submission #1015,
a12a547da9757db47b87bd1545a094bec36fa519, P17MixBaseGroup, P17MixExtra2Group,
P17MixQuartic1Group and the ramp identity from P16JointBridge.
The orders, physical heights, fourth equation support and cost certificates
are recomputed for 71.18. -/
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 24000
open Finset
namespace Aster71.Contact.Mix.Quota.quartic
theorem portion_1_0:good1 0:=by decide+kernel
theorem portion_1_1:good1 1:=by decide+kernel
theorem portion_1_2:good1 2:=by decide+kernel
end Aster71.Contact.Mix.Quota.quartic
