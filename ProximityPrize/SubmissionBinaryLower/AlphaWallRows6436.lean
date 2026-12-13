import ProximityPrize.SubmissionBinaryLower.AlphaWallWindow6436

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false

def Window6436.row (t : Window6436) (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop :=
  match t with
  | .low =>
      (1092*524288+532*zDen+324*degY+2308*nThree+344*nOne ≤
       506*degK+936*degU+548*degR+2936*nLow+0*512) ∨
      (1100*524288+656*zDen+275*degY+2308*nThree+344*nOne ≤
       574*degK+816*degU+536*degR+2952*nLow+0*512) ∨
      (1092*524288+772*zDen+374*degY+2308*nThree+0*nOne ≤
       492*degK+948*degU+376*degR+1592*nLow+0*512)
  | .high =>
      (1100*524288+440*zDen+1871*degY+2312*nThree+1200*nOne ≤
       514*degK+944*degU+552*degR+2920*nLow+0*512) ∨
      (1092*524288+652*zDen+1904*degY+2320*nThree+0*nOne ≤
       576*degK+808*degU+528*degR+2180*nLow+0*512) ∨
      (1104*524288+64*zDen+1826*degY+2308*nThree+0*nOne ≤
       364*degK+1228*degU+44*degR+772*nLow+0*512)
  | .special =>
      (452*524288+220*zDen+638*degY+956*nThree+0*nOne ≤
       210*degK+388*degU+228*degR+648*nLow+488*512) ∨
      (1100*524288+556*zDen+1903*degY+2312*nThree+0*nOne ≤
       576*degK+812*degU+536*degR+1692*nLow+3300*512) ∨
      (1104*524288+64*zDen+1826*degY+2308*nThree+0*nOne ≤
       364*degK+1228*degU+44*degR+772*nLow+2396*512)

def WallRows6436 (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop :=
  (4*zDen+32 ≤ degY ∧ Window6436.low.row degR zDen degK degU degY nLow nOne nThree) ∨
  (4*zDen+1024 ≤ degY ∧ 2048 ≤ degY ∧ Window6436.high.row degR zDen degK degU degY nLow nOne nThree) ∨
  (zDen=0 ∧ degY=1024 ∧ Window6436.special.row degR zDen degK degU degY nLow nOne nThree)

def WallRows_x36 (x : ℕ → ℚ) : Prop :=
  WallRows6436 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
    (x 4 + x 5) (x 5) (x 6)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
