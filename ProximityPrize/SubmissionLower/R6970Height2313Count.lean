import ProximityPrize.SubmissionLower.R6970Height2311EndpointCore
import ProximityPrize.SubmissionLower.R6970Height2313HighTerminal
import ProximityPrize.SubmissionLower.R6970Height2313Normal
set_option Elab.async false

namespace Research6970.Height2313

set_option autoImplicit true in
theorem count {u del} (M : _root_.Lower6960.Far6969RescueGeometry.Model u del) {Γ}
    (F : _root_.Lower6960.Far6969RescueGeometry.Family M Γ)
    (lo : 2308 ≤ M.overhead) (hi : M.overhead ≤ 2313) : Γ.card ≤ 274779381266040419 :=
  Research6970.Height2313.Research6969.HighEndpoint.count
    Research6970.Height2313.Research6969.HighTerminal.count
    Research6970.Height2313.Research6969.TransitionPacket.NormalCatalogue.reduce M F lo hi

end Research6970.Height2313
