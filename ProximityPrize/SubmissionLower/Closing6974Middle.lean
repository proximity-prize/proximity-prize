import ProximityPrize.SubmissionLower.MasterBridge6974
import ProximityPrize.SubmissionLower.Low6974Below2255
import ProximityPrize.SubmissionLower.Band74U_Unified

set_option autoImplicit false
set_option Elab.async false

/-!
# Closing Reduction for `ProtocolClaim 6974 251 798` (`Band74U_Unified` Discharged)

Discharges:
- Scalar list bound (`ScalarList6974`, zero-receipt `(74, 101, 30, 15)`),
- Rank 1-4 direction step (`RankStep6974`, `A = 179,691`, `H = 33,833`),
- Anchor reserve reduction (`RefinedThin6974`, `Anchor6974`),
- Low window `[1, 2255]` (`Low6974Below2255`, reusing C7 tables verbatim, `+1.997T` slack),
- Unified upper transition band `[2291, 2645]` (`Band74U_Unified`, `355` heights, `ExactPeelRankD2`),
- Far window `[2646, 33833]` (`Far6974Geometry`, `+2.811P` slack),

exposing the Route A bridge `protocol_of_low2290_band74U` needing ONLY `WindowBound 1 2290 (windowBudget 1)`
(or flexible `BandCover 1 2290`, or just `WindowBound 2256 2290 bandLBudget74`).
-/

namespace Koala6974.Closing

open ProximityPrize.Benchmark

noncomputable section

/-- Discharged low-height window `[1, 2255]` (`Γ.card ≤ 274,806,327,334,922,667 ≤ lowBudget74`). -/
theorem low_window_2255 : LowWindow2255 := by
  intro _ _ M _ hFam hlo hhi
  exact Koala6974.LowBelow2255.below_2255 M hFam hlo hhi (by decide)

/-- End-to-end `ProtocolClaim 6974 251 798` from the single middle window `MiddleWindow6974 [2256, 2645]`. -/
theorem protocol_of_middle6974 (hMid : MiddleWindow6974) :
    ProtocolClaim 6974 251 798 :=
  protocol_of_low_middle low_window_2255 hMid

/-- End-to-end `ProtocolClaim 6974 251 798` from separate `Band74L [2256, 2290]` and `Band74U [2291, 2645]` covers. -/
theorem protocol_of_band74_covers
    (hL : BandCover 2256 2290)
    (hU : BandCover 2291 2645) :
    ProtocolClaim 6974 251 798 :=
  protocol_of_middle6974 (bandCover_split 2256 2291 2645 hL hU)

/-- End-to-end `ProtocolClaim 6974 251 798` from uniform `Band74L` and `Band74U` window bounds. -/
theorem protocol_of_band74L_band74U
    (hL : WindowBound 2256 2290 bandLBudget74)
    (hU : WindowBound 2291 2645 bandUBudget74) :
    ProtocolClaim 6974 251 798 :=
  protocol_of_band74_covers
    (bandCover_of_window 2256 2290 (windowBudget_2256_eq.symm ▸ hL))
    (bandCover_of_window 2291 2645 (windowBudget_2291_eq.symm ▸ hU))

/-- Route A bridge (uniform low budget): `ProtocolClaim 6974 251 798` from `WindowBound 1 2290 (windowBudget 1)`,
combining `Band74U_Unified.band74U_window` (`[2291, 2645]`) and `Far6974` (`[2646, 33833]`). -/
theorem protocol_of_low2290_band74U
    (hLow : WindowBound 1 2290 (windowBudget 1)) :
    ProtocolClaim 6974 251 798 :=
  protocol_of_positive_cover
    (bandCover_split 1 2291 2645
      (bandCover_of_window 1 2290 hLow)
      (bandCover_of_window 2291 2645 band74U_window))

/-- Route A bridge (flexible subband cover): `ProtocolClaim 6974 251 798` from any `BandCover 1 2290`. -/
theorem protocol_of_low2290_band74U_cover
    (hLow : BandCover 1 2290) :
    ProtocolClaim 6974 251 798 :=
  protocol_of_positive_cover
    (bandCover_split 1 2291 2645 hLow (bandCover_of_window 2291 2645 band74U_window))

/-- Bridge needing only `[2256, 2290]` given already-discharged `Low6974Below2255` and `Band74U_Unified`. -/
theorem protocol_of_band74L_only
    (hL : WindowBound 2256 2290 bandLBudget74) :
    ProtocolClaim 6974 251 798 :=
  protocol_of_band74L_band74U hL (windowBudget_2291_eq ▸ band74U_window)

end
end Koala6974.Closing
