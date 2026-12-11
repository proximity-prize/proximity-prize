import ProximityPrize.SubmissionLower.Band2351_RescueDataB0

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala6976.Band2351.RescueTables
open B2351

theorem heavy_all_ok_2a :
    ((List.range 8).map (· + 16)).all (fun am =>
      [0, 1, 2].all (fun wm =>
        [0, 1, 2].all (fun dm =>
          [false, true].all (fun hh1p =>
            [false, true].all (fun idp =>
              if (heavyIvls am wm dm hh1p idp).isEmpty then true
              else heavyKeyOk am wm dm hh1p idp))))) = true := by
  decide +kernel

theorem heavy_all_ok_2b :
    ((List.range 7).map (· + 24)).all (fun am =>
      [0, 1, 2].all (fun wm =>
        [0, 1, 2].all (fun dm =>
          [false, true].all (fun hh1p =>
            [false, true].all (fun idp =>
              if (heavyIvls am wm dm hh1p idp).isEmpty then true
              else heavyKeyOk am wm dm hh1p idp))))) = true := by
  decide +kernel

end Koala6976.Band2351.RescueTables
