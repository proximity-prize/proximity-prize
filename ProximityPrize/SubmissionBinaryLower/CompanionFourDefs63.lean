import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000
def FourPoint63 (flat:Bool) (xr yr uu zz w:ℤ):Prop:=
 xr%4=0 ∧ yr%4=0 ∧ zz%4=0 ∧
 if flat then uu%8=0 ∧ (zz%8≤0 ∨ xr≤zz)
 else uu%4=0 ∧ -(uu%8)≤4*w ∧ (xr-xr%8≤4*w+uu ∨ zz-zz%8≤4*w+uu)

def FourAt63 (flat:Bool) (k o l a g yy R T w:ℤ):Prop:=
 ∀ xr yr uu zz:ℤ, 2*xr=k-2*a-4*R → 2*yr=o+2*g-l-2*a-4*R →
  uu=o+2*g+T-a-2*R → zz=o+g+yy-a-R → FourPoint63 flat xr yr uu zz w

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
