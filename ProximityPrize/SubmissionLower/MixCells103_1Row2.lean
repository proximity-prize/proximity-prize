import ProximityPrize.SubmissionLower.MixCells103_0Row2
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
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
theorem portion_1_8:good1 8 :=Kq
theorem portion_1_9:good1 9 :=Kq
theorem portion_1_10:good1 10 :=Kq
theorem portion_1_11:good1 11 :=Kq
theorem portion_1_12:good1 12 :=Kq
theorem portion_1_13:good1 13 :=Kq
theorem portion_1_14:good1 14 :=Kq
end Aster71.Contact.Mix.Quota.quartic
