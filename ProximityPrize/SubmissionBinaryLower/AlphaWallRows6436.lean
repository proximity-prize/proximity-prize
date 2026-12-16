import ProximityPrize.SubmissionBinaryLower.AlphaWallWindow6436

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false

def Window6436.row (t : Window6436) (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop :=
  match t with
  | .low =>
      (804*524288+384*zDen+242*degY+1684*nThree+356*nOne ≤
       376*degK+680*degU+400*degR+2256*nLow) ∨
      (2048 ≤ degY ∧ 228*524288+96*zDen+331*degY+484*nThree+0*nOne ≤
       106*degK+196*degU+116*degR+444*nLow) ∨
      (512+4*zDen ≤ degY ∧ 424*524288+164*zDen+202*degY+892*nThree+0*nOne+452*254 ≤
       192*degK+372*degU+212*degR+916*nLow) ∨
      (788*524288+472*zDen+198*degY+1660*nThree+444*nOne ≤
       408*degK+588*degU+380*degR+2308*nLow) ∨
      (2048 ≤ degY ∧ 704*524288+416*zDen+978*degY+1488*nThree ≤
       368*degK+524*degU+336*degR+1376*nLow) ∨
      (512+4*zDen ≤ degY ∧ 1364*524288+800*zDen+381*degY+2868*nThree+1600*254 ≤
       712*degK+1008*degU+656*degR+2784*nLow) ∨
      (1092*524288+772*zDen+374*degY+2308*nThree+0*nOne ≤
       492*degK+948*degU+376*degR+1592*nLow+0*512)
  | .high =>
      (536*524288+252*zDen+871*degY+1132*nThree+0*nOne ≤
       250*degK+460*degU+272*degR+1208*nLow) ∨
      (1232*524288+712*zDen+2131*degY+2604*nThree+32*nOne ≤
       648*degK+912*degU+592*degR+2960*nLow+0*512) ∨
      (1104*524288+64*zDen+1826*degY+2308*nThree+0*nOne ≤
       364*degK+1228*degU+44*degR+772*nLow+0*512)
  | .special =>
      (224*524288+108*zDen+331*degY+472*nThree+0*nOne ≤
       104*degK+192*degU+112*degR+320*nLow+460*1) ∨
      (1100*524288+556*zDen+1903*degY+2312*nThree+0*nOne ≤
       576*degK+812*degU+536*degR+1692*nLow+3300*1) ∨
      (1104*524288+64*zDen+1826*degY+2308*nThree+0*nOne ≤
       364*degK+1228*degU+44*degR+772*nLow+2396*1)

def WallRows6436 (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop :=
  (4*zDen+32 ≤ degY ∧ Window6436.low.row degR zDen degK degU degY nLow nOne nThree) ∨
  (4*zDen+1024 ≤ degY ∧ 2048 ≤ degY ∧ Window6436.high.row degR zDen degK degU degY nLow nOne nThree) ∨
  (zDen=0 ∧ degY=1024 ∧ Window6436.special.row degR zDen degK degU degY nLow nOne nThree)

def WallRows_x36 (x : ℕ → ℚ) : Prop :=
  WallRows6436 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
    (x 4 + x 5) (x 5) (x 6)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
