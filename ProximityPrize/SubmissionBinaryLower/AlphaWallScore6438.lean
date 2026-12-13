import ProximityPrize.SubmissionBinaryLower.JetInterface
import ProximityPrize.SubmissionBinaryLower.AlphaWallWindow6436

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

inductive Window6438 where
  | low
  | mid
  | high
  | special

def Window6438.bound (t : Window6438) (H : ℤ) : Prop :=
  match t with
  | .low => H = 16 ∨ H = 32 ∨ H = 64 ∨ H = 128
  | .mid => H = 256
  | .high => 512 ≤ H
  | .special => H = 512

def Window6438.score38 (t : Window6438) (d : FifthJet.Branch)
    (K r w G e c L X V z v i b joint : ℤ) : ℤ :=
  match t, d with
  | .low, .e => 1819*K+1639*r-982*w-959*G-697*e+133*c+102*L+149*X+26*V+106*z-4076*v+9179*i-4595*b
  | .low, .d => 1803*K+1161*r-796*w-868*G-467*e+101*c+90*L+154*X+23*V+154*z-3494*v+7868*i-3939*b
  | .low, .z => 246*K+237*r-94*w-179*G-109*e+44*c+23*L+18*X-577*v+398*i
  | .mid, .e => 1790*K+1668*r-974*w-967*G-776*e+172*c+105*L+137*X+34*V+137*z-4076*v+9179*i-4595*b
  | .mid, .d => 5065*K+3333*r-2227*w-2486*G-1355*e+279*c+263*L+432*X+69*V+432*z-9901*v+22298*i-11155*b
  | .mid, .z => 246*K+237*r-94*w-179*G-109*e+44*c+23*L+18*X-577*v+398*i
  | .high, .e => 1290*K+1180*r-699*w-680*G-2470*e+122*c+72*L+99*X+24*V+97*z-2912*v+6556*i-3283*b
  | .high, .d => 1347*K+876*r-592*w-649*G-2054*e+68*c+67*L+115*X+18*V+209*z-2620*v+5900*i-2955*b
  | .high, .z => 182*K+307*r-11*w-265*G-489*e+130*c+45*L+130*z-577*v+193*i
  | .special, .e => 1677*K+1534*r-909*w-891*G-3211*e+160*c+96*L+127*X+32*V-3785*v+8524*i-4267*b+5222*joint
  | .special, .d => 2839*K+1854*r-1253*w-1377*G-4693*e+152*c+145*L+241*X+37*V-5533*v+12459*i-6235*b+7945*joint
  | .special, .z => 182*K+307*r-11*w-265*G-489*e+130*c+45*L+130*z-577*v+193*i+599*joint

def Window6438.row38 (t : Window6438) (d : FifthJet.Branch)
    (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop :=
  match t, d with
  | .low, .e =>
      7764*524288+3952*zDen+2298*degY+16304*nThree+18380*nOne ≤
      3638*degK+6556*degU+3928*degR+36716*nLow+0*256
  | .low, .d =>
      6656*524288+3668*zDen+1521*degY+13976*nThree+15756*nOne ≤
      3606*degK+4644*degU+3184*degR+31472*nLow+0*256
  | .low, .z =>
      1092*524288+772*zDen+374*degY+2308*nThree+0*nOne ≤
      492*degK+948*degU+376*degR+1592*nLow+0*256
  | .mid, .e =>
      7764*524288+3256*zDen+2523*degY+16304*nThree+18380*nOne ≤
      3580*degK+6672*degU+3896*degR+36716*nLow+0*256
  | .mid, .d =>
      18852*524288+10344*zDen+4433*degY+39604*nThree+44620*nOne ≤
      10130*degK+13332*degU+8908*degR+89192*nLow+0*256
  | .mid, .z =>
      1092*524288+772*zDen+374*degY+2308*nThree+0*nOne ≤
      492*degK+948*degU+376*degR+1592*nLow+0*256
  | .high, .e =>
      5516*524288+2312*zDen+9467*degY+11648*nThree+13132*nOne ≤
      2580*degK+4720*degU+2796*degR+26224*nLow+0*256
  | .high, .d =>
      4964*524288+2360*zDen+7961*degY+10480*nThree+11820*nOne ≤
      2694*degK+3504*degU+2368*degR+23600*nLow+0*256
  | .high, .z =>
      1104*524288+64*zDen+1826*degY+2308*nThree+0*nOne ≤
      364*degK+1228*degU+44*degR+772*nLow+0*256
  | .special, .e =>
      7200*524288+3496*zDen+12301*degY+15140*nThree+17068*nOne ≤
      3354*degK+6136*degU+3636*degR+34096*nLow+20888*256
  | .special, .d =>
      10520*524288+6800*zDen+18231*degY+22132*nThree+24940*nOne ≤
      5678*degK+7416*degU+5012*degR+49836*nLow+31780*256
  | .special, .z =>
      1104*524288+64*zDen+1826*degY+2308*nThree+0*nOne ≤
      364*degK+1228*degU+44*degR+772*nLow+2396*256

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
