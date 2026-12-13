import ProximityPrize.SubmissionBinaryLower.AlphaWallWindow6436

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false

def Window6436.row (t : Window6436) (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop :=
  match t with
  | .low =>
      552*524288+392*zDen+171*degY+1152*nThree+208*nOne ≤
      256*degK+476*degU+280*degR+1520*nLow
  | .high =>
      400*524288+280*zDen+693*degY+848*nThree ≤
      190*degK+340*degU+212*degR+808*nLow
  | .special =>
      1620*524288+1180*zDen+2826*degY+3416*nThree ≤
      762*degK+1376*degU+836*degR+2360*nLow+4676*512

def WallRows6436 (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop :=
  (4*zDen+32 ≤ degY ∧ Window6436.low.row degR zDen degK degU degY nLow nOne nThree) ∨
  (4*zDen+1024 ≤ degY ∧ 2048 ≤ degY ∧ Window6436.high.row degR zDen degK degU degY nLow nOne nThree) ∨
  (zDen=0 ∧ degY=1024 ∧ Window6436.special.row degR zDen degK degU degY nLow nOne nThree)

def WallRows_x36 (x : ℕ → ℚ) : Prop :=
  WallRows6436 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
    (x 4 + x 5) (x 5) (x 6)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
