import ProximityPrize.SubmissionBinaryLower.AlphaWallWindow6436

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false

def Window6436.row (t : Window6436) (degR zDen degK degU degY nLow nOne nThree even : ℚ) : Prop :=
  match t with
  | .low =>
      928*zDen+390*degY+680*nOne+2800*nThree+696257536 ≤ 680*degR+626*degK+1120*degU+3828*nLow
  | .high =>
      1472*zDen+3649*degY+4412*nThree+1092769792 ≤ 1072*degR+978*degK+1788*degU+4956*nLow
  | .special =>
      zDen=0 → degY=1024 → 1612*zDen+2884*degY+3400*nThree+844081152 ≤ 828*degR+754*degK+1376*degU+2336*nLow
  | .sharp =>
      4308*zDen+3003*degY+12920*nThree+3198381056 ≤ 3136*degR+2832*degK+5240*degU+14188*nLow+592*even ∧
      (zDen = 0 → degY = 512 → 5972*zDen+3284*degY+12920*nThree+3198381056 ≤ 3136*degR+2832*degK+5240*degU+14188*nLow+592*even)
  | .fallback =>
      1040*zDen+443*degY+4620*nThree+776000512 ≤ 764*degR+690*degK+1268*degU+2648*nLow

def WallRows6436 (degR zDen degK degU degY nLow nOne nThree even : ℚ) : Prop :=
  (4*zDen+32 ≤ degY ∧ Window6436.low.row degR zDen degK degU degY nLow nOne nThree even) ∨
  (4*zDen+1024 ≤ degY ∧ 2048 ≤ degY ∧ Window6436.high.row degR zDen degK degU degY nLow nOne nThree even) ∨
  (zDen=0 ∧ degY=1024 ∧ Window6436.special.row degR zDen degK degU degY nLow nOne nThree even) ∨
  (4*zDen+512 ≤ degY ∧ ((zDen=0 ∧ degY=512) ∨ 1024 ≤ degY) ∧
    Window6436.fallback.row degR zDen degK degU degY nLow nOne nThree even ∧
    Window6436.sharp.row degR zDen degK degU degY nLow nOne nThree even)

def WallRows_x36 (x : ℕ → ℚ) (z : ℚ) : Prop :=
  WallRows6436 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
    (x 4 + x 5) (x 5) (x 6) (x 8 - z)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
