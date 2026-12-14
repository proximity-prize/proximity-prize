import ProximityPrize.SubmissionBinaryLower.AlphaTable39

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false

def Point39.Window.row (t : Point39.Window) (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop :=
  match t with
  | .h16 =>
      (580*524288+332*zDen+154*degY+1164*nThree+1324*nOne ≤
       240*degK+516*degU+292*degR+2608*nLow+0*256) ∨
      (568*524288+432*zDen+176*degY+1164*nThree+1324*nOne ≤
       240*degK+508*degU+304*degR+2608*nLow+0*256) ∨
      (1096*524288+760*zDen+373*degY+2308*nThree+0*nOne ≤ 492*degK+948*degU+376*degR+2104*nLow+0*256)
  | .h32 =>
      (55972*524288+41168*zDen+19387*degY+117176*nThree+129820*nOne ≤
       22802*degK+53252*degU+28868*degR+259704*nLow+0*256) ∨
      (55972*524288+17104*zDen+19387*degY+117176*nThree+129820*nOne ≤
       28818*degK+41220*degU+16836*degR+259704*nLow+0*256) ∨
      (28036*524288+13156*zDen+7689*degY+58588*nThree+64908*nOne ≤
       14430*degK+20592*degU+10360*degR+129872*nLow+0*256) ∨
      (572*524288-32*zDen+300*degY+1164*nThree+0*nOne ≤
       194*degK+600*degU+444*degR+1312*nLow+0*256) ∨
      (1096*524288+760*zDen+373*degY+2308*nThree+0*nOne ≤ 492*degK+948*degU+376*degR+2104*nLow+0*256)
  | .h64 =>
      (279916*524288+211148*zDen+97270*degY+585884*nThree+649116*nOne ≤
       115138*degK+263776*degU+138380*degR+1298280*nLow+0*256) ∨
      (279916*524288+93804*zDen+97270*degY+585884*nThree+649116*nOne ≤
       144474*degK+205104*degU+79708*degR+1298280*nLow+0*256) ∨
      (280336*524288+133764*zDen+77787*degY+585884*nThree+649116*nOne ≤
       144264*degK+205508*degU+99824*degR+1298264*nLow+0*256) ∨
      (572*524288-32*zDen+300*degY+1164*nThree+0*nOne ≤
       194*degK+600*degU+444*degR+1312*nLow+0*256) ∨
      (1096*524288+760*zDen+373*degY+2308*nThree+0*nOne ≤ 492*degK+948*degU+376*degR+2104*nLow+0*256)
  | .h128 =>
      (559572*524288+428860*zDen+197188*degY+1171768*nThree+1298232*nOne ≤
       228410*degK+531196*degU+273612*degR+2596480*nLow+0*256) ∨
      (559572*524288+201692*zDen+197188*degY+1171768*nThree+1298232*nOne ≤
       285202*degK+417612*degU+160028*degR+2596480*nLow+0*256) ∨
      (55984*524288+22252*zDen+17673*degY+117176*nThree+129820*nOne ≤
       27080*degK+44648*degU+18580*degR+259656*nLow+0*256) ∨
      (572*524288-32*zDen+300*degY+1164*nThree+0*nOne ≤
       194*degK+600*degU+444*degR+1312*nLow+0*256) ∨
      (1096*524288+760*zDen+373*degY+2308*nThree+0*nOne ≤ 492*degK+948*degU+376*degR+2104*nLow+0*256)
  | .h512 =>
      (278548*524288+214024*zDen+456401*degY+585884*nThree+649116*nOne ≤
       115036*degK+263984*degU+137268*degR+1298288*nLow+0*256) ∨
      (278548*524288+99528*zDen+456401*degY+585884*nThree+649116*nOne ≤
       143660*degK+206736*degU+80020*degR+1298288*nLow+0*256) ∨
      (557748*524288+11528*zDen+872057*degY+1171768*nThree+1298232*nOne ≤
       217998*degK+552036*degU+146952*degR+2596496*nLow+0*256) ∨
      (572*524288-32*zDen+300*degY+1164*nThree+0*nOne ≤
       194*degK+600*degU+444*degR+1312*nLow+0*256) ∨
      (1104*524288+64*zDen+1826*degY+2308*nThree+0*nOne ≤
       364*degK+1228*degU+44*degR+772*nLow+0*256)
  | .sp =>
      (279620*524288-1298208*zDen+456303*degY+585884*nThree+649116*nOne ≤
       115246*degK+263580*degU+137428*degR+1298304*nLow+770004*256) ∨
      (279620*524288-1412032*zDen+456303*degY+585884*nThree+649116*nOne ≤
       143702*degK+206668*degU+80516*degR+1298304*nLow+770004*256) ∨
      (559956*524288-2471468*zDen+871833*degY+1171768*nThree+1298232*nOne ≤
       219382*degK+549260*degU+146444*degR+2596488*nLow+1389428*256) ∨
      (572*524288-32*zDen+300*degY+1164*nThree+0*nOne ≤
       194*degK+600*degU+444*degR+1312*nLow+0*256) ∨
      (1096*524288+760*zDen+373*degY+2308*nThree+0*nOne ≤ 492*degK+948*degU+376*degR+2104*nLow+0*256)

def Point39.Window.row40 (t : Point39.Window) (count : ℕ)
    (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop :=
  t.row degR zDen degK degU degY nLow nOne nThree


def WallRows6436 (count : ℕ) (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop :=
  (4*zDen+32 ≤ degY ∧ Point39.Window.h16.row40 count degR zDen degK degU degY nLow nOne nThree) ∨
  (4*zDen+64 ≤ degY ∧ Point39.Window.h32.row40 count degR zDen degK degU degY nLow nOne nThree) ∨
  (4*zDen+128 ≤ degY ∧ Point39.Window.h64.row40 count degR zDen degK degU degY nLow nOne nThree) ∨
  (4*zDen+256 ≤ degY ∧ Point39.Window.h128.row40 count degR zDen degK degU degY nLow nOne nThree) ∨
  (4*zDen+1024 ≤ degY ∧ 2048 ≤ degY ∧ Point39.Window.h512.row40 count degR zDen degK degU degY nLow nOne nThree) ∨
  (zDen=0 ∧ degY=1024 ∧ Point39.Window.sp.row40 count degR zDen degK degU degY nLow nOne nThree)

def WallRows_x36 (count : ℕ) (x : ℕ → ℚ) : Prop :=
  WallRows6436 count (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
    (x 4 + x 5) (x 5) (x 6)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
