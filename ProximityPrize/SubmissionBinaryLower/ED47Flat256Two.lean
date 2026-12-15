import ProximityPrize.SubmissionBinaryLower.ED47Flat256One

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39

theorem Point39.validED47Flat256Two : ValidED47 256 0 (dSpec47 0) ⟨175634,195467,89346,122749,370500,9480,12335,6928,0,0,442747,971310,485355,741000,631⟩ := by
  exact validED47Flat256One

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
