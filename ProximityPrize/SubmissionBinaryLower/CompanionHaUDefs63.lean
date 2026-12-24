import ProximityPrize.SubmissionBinaryLower.B6401Params
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000
def HaUPoint63 (flatU:Bool) (xr yr uu zz W:ℤ):Prop:=
 if flatU then
  uu%4=0 ∧ (xr%4=0 ∨ zz≤xr) ∧ (zz%4=0 ∨ xr≤zz) ∧ (yr%4=0 ∨ zz≤yr) ∧ (zz%4=0 ∨ yr≤zz)
 else
  -((uu/2)%2)≤W ∧
  (xr/2-(xr/2)%2≤W+uu/2 ∨ zz/2-(zz/2)%2≤W+uu/2) ∧
  (yr/2-(yr/2)%2≤W+uu/2 ∨ zz/2-(zz/2)%2≤W+uu/2)

def HaUAt63 (flatU:Bool) (k o l a g yy R T H W:ℤ):Prop:=
 ∀ xr yr uu zz:ℤ, 2*xr=k+4*H-2*a-4*R → 2*yr=o+2*g-l-2*a-4*R →
  uu=o+2*g+T-a-2*R → zz=o+g+yy-a-R → HaUPoint63 flatU xr yr uu zz W

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
