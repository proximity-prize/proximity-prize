import ProximityPrize.SubmissionBinaryLower.Sum53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 3600000
set_option maxRecDepth 5400
def Early53 (db dt back δ degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 4*zDen+32≤degY ∧ ((8*zDen+2*degK-4*degU-4*degR≤0 ∧
  30591220416+20472*zDen+23851*degY+118064*nThree+129428*nOne≤20416*(degK-4*db-2*dt)+58092*(degU-db-dt)+28456*(degR-db)+257920*nLow) ∨
  (0≤8*zDen+2*degK-4*degU-4*degR ∧
  30591220416-16680*zDen+23851*degY+118064*nThree+129428*nOne≤29704*(degK-4*db-2*dt)+39516*(degU-db-dt)+9880*(degR-db)+257920*nLow))
def Guard53 (P:ℤ) (db dt back δ degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 (P=32 → ((8*zDen+2*degK-4*degU-4*degR≤0 →
  967160957345536+397070560*zDen+2965391547*degY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*nThree+154057772*nOne≤685954954*degK+1954137816*degU+809048932*degR+4000002048*nLow+17890284*back) ∧
  (0≤8*zDen+2*degK-4*degU-4*degR →
  967160957345536-1221866144*zDen+2965391547*degY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*nThree+154057772*nOne≤1090689130*degK+1144669464*degU-419420*degR+4000002048*nLow+17890284*back))) ∧
 (P=64 → ((8*zDen+2*degK-4*degU-4*degR≤0 →
  406219801698944+152509744*zDen+1219448469*degY+2278511324*db+1314132100*dt+439962756*δ+1652782300*nThree+554502292*nOne≤282280080*degK+809711860*degU+339679144*degR+2000001024*nLow+7517490*back) ∧
  (0≤8*zDen+2*degK-4*degU-4*degR →
  406219801698944-528291584*zDen+1219448469*degY+2278511324*db+1314132100*dt+439962756*δ+1652782300*nThree+554502292*nOne≤452480412*degK+469311196*degU-721520*degR+2000001024*nLow+7517490*back))) ∧
 (P=128 → ((8*zDen+2*degK-4*degU-4*degR≤0 →
  819739617974784+340692436*zDen+2447370217*degY+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne≤568298260*degK+1614476876*degU+669871868*degR+4000002048*nLow+15067628*back) ∧
  (0≤8*zDen+2*degK-4*degU-4*degR →
  819739617974784-987934508*zDen+2447370217*degY+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne≤900454996*degK+950163404*degU+5558396*degR+4000002048*nLow+15067628*back)))
def Extra53 (db dt back δ degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 Early53 db dt back δ degR zDen degK degU degY nLow nOne nThree ∨
  (∃ (m:Mode53) (P:ℤ), m≠.even ∧ Levels53 P ∧
  (m=.g → Guard53 P db dt back δ degR zDen degK degU degY nLow nOne nThree) ∧
  Witness53 m P db dt back δ degR zDen degK degU degY nLow nOne nThree 0)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
