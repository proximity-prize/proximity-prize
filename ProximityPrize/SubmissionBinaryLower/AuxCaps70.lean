import ProximityPrize.SubmissionBinaryLower.CapsBilling65
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
def ledgerAux70 (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 0≤261938463*(nLow-nOne)+242830696*nOne-237387451*nThree+100000000*(degK/2)+89415520*degU-53415097*degY-
  20495114*(524288+zDen-degR)+26230133*(zDen+degY/4)-93167253*(524288+zDen)+16312825*zDen+
  7588362*(-16)+4627385*(2*zDen+degY/4)+4077824*(6*zDen+3*degY/2)
inductive DirectCaps70 (degR zDen degK degU degY nLow nOne nThree a65:ℚ):Prop where
 | aux16m0 (b0:4*zDen+32≤degY)
   (row:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne≤24760*degK+49520*degU+11572*degR+259096*nLow)
   (credit65:ledgerAux70 degR zDen degK degU degY nLow nOne nThree):DirectCaps70 degR zDen degK degU degY nLow nOne nThree a65
 | skip (b0:4*zDen+32≤degY)
   (row:171966464+244*zDen+134*degY+640*nThree≤118*degK+304*degU+152*degR+640*nLow):DirectCaps70 degR zDen degK degU degY nLow nOne nThree a65
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
