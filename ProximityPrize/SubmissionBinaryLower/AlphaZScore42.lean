import ProximityPrize.SubmissionBinaryLower.AlphaWallScore6438

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

def Window6438.score42 (t : Window6438) (d : FifthJet.Branch)
    (K r w G e c L X V z v i b joint : ℤ) : ℤ :=
  match t, d with
  | .low, .e => 1819*K+1639*r-982*w-959*G-697*e+133*c+102*L+149*X+26*V+106*z-4076*v+9179*i-4595*b
  | .low, .d => 1803*K+1161*r-796*w-868*G-467*e+101*c+90*L+154*X+23*V+154*z-3494*v+7868*i-3939*b
  | .low, .z => 246*K+237*r-94*w-180*G-109*e+44*c+23*L+19*X+2*z-577*v+526*i
  | .mid, .e => 1790*K+1668*r-974*w-967*G-776*e+172*c+105*L+137*X+34*V+137*z-4076*v+9179*i-4595*b
  | .mid, .d => 5065*K+3333*r-2227*w-2486*G-1355*e+279*c+263*L+432*X+69*V+432*z-9901*v+22298*i-11155*b
  | .mid, .z => 246*K+237*r-94*w-180*G-109*e+44*c+23*L+19*X+2*z-577*v+526*i
  | .high, .e => 1290*K+1180*r-699*w-680*G-2470*e+122*c+72*L+99*X+24*V+97*z-2912*v+6556*i-3283*b
  | .high, .d => 1347*K+876*r-592*w-649*G-2054*e+68*c+67*L+115*X+18*V+209*z-2620*v+5900*i-2955*b
  | .high, .z => 182*K+307*r-11*w-265*G-489*e+130*c+45*L+130*z-577*v+193*i
  | .special, .e => 1677*K+1534*r-909*w-891*G-3211*e+160*c+96*L+127*X+32*V-3785*v+8524*i-4267*b+5222*joint
  | .special, .d => 2839*K+1854*r-1253*w-1377*G-4693*e+152*c+145*L+241*X+37*V-5533*v+12459*i-6235*b+7945*joint
  | .special, .z => 246*K+237*r-94*w-180*G-109*e+44*c+23*L+19*X+2*z-577*v+526*i

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
