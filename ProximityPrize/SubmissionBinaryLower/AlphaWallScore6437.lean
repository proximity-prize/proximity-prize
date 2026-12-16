import ProximityPrize.SubmissionBinaryLower.JetInterface
import ProximityPrize.SubmissionBinaryLower.AlphaWallWindow6436

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def Window6436.score37 (t : Window6436) (d : FifthJet.Branch)
    (K r w G e c L X V z v i b joint : ℤ) : ℤ :=
  match t, d with
  | .low, .e => 253*K+234*r-137*w-136*G-99*e+20*c+15*L+20*X+4*V+16*z-577*v+734*i-86*b
  | .low, .d => 287*K+204*r-134*w-141*G-82*e+16*c+15*L+25*X+3*V+21*z-577*v+738*i-86*b
  | .low, .z => 246*K+237*r-94*w-179*G-109*e+44*c+23*L+18*X-577*v+398*i
  | .high, .e => 257*K+236*r-138*w-137*G-489*e+26*c+15*L+19*X+5*V+21*z-578*v+730*i-300*b
  | .high, .d => 324*K+228*r-148*w-160*G-548*e+17*c+17*L+28*X+4*V+25*z-651*v+740*i-8*b
  | .high, .z => 182*K+307*r-11*w-265*G-489*e+130*c+45*L+130*z-577*v+193*i
  | .special, .e => 105*K+97*r-57*w-56*G-168*e+10*c+6*L+8*X+2*V-239*v+162*i+122*joint
  | .special, .d => 288*K+203*r-134*w-141*G-489*e+16*c+15*L+25*X+3*V+46*z-578*v+423*i+825*joint
  | .special, .z => 182*K+307*r-11*w-265*G-489*e+130*c+45*L+130*z-577*v+193*i+599*joint

def Window6436.row37 (t : Window6436) (d : FifthJet.Branch)
    (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop :=
  match t, d with
  | .low, .e =>
      1092*524288+532*zDen+324*degY+2308*nThree+344*nOne ≤
      506*degK+936*degU+548*degR+2936*nLow+0*512
  | .low, .d =>
      1100*524288+656*zDen+275*degY+2308*nThree+344*nOne ≤
      574*degK+816*degU+536*degR+2952*nLow+0*512
  | .low, .z =>
      1092*524288+772*zDen+374*degY+2308*nThree+0*nOne ≤
      492*degK+948*degU+376*degR+1592*nLow+0*512
  | .high, .e =>
      1100*524288+440*zDen+1871*degY+2312*nThree+1200*nOne ≤
      514*degK+944*degU+552*degR+2920*nLow+0*512
  | .high, .d =>
      1232*524288+712*zDen+2131*degY+2604*nThree+32*nOne ≤
      648*degK+912*degU+592*degR+2960*nLow+0*512
  | .high, .z =>
      1104*524288+64*zDen+1826*degY+2308*nThree+0*nOne ≤
      364*degK+1228*degU+44*degR+772*nLow+0*512
  | .special, .e =>
      452*524288+220*zDen+638*degY+956*nThree+0*nOne ≤
      210*degK+388*degU+228*degR+648*nLow+488*512
  | .special, .d =>
      1100*524288+556*zDen+1903*degY+2312*nThree+0*nOne ≤
      576*degK+812*degU+536*degR+1692*nLow+3300*512
  | .special, .z =>
      1104*524288+64*zDen+1826*degY+2308*nThree+0*nOne ≤
      364*degK+1228*degU+44*degR+772*nLow+2396*512

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
