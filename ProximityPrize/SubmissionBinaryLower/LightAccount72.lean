import ProximityPrize.SubmissionBinaryLower.AuxCaps70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def K7m (x:ℕ->ℚ):Prop:=
 0<=24*(x 10/2)+18*x_C x-8*xKB x-3*(x_B x-x 14)-23*x_B x+72*(x 4+x 5)-36*x 6
theorem K7n {x:ℕ->ℚ} {z:ℚ} {i b v k t e w g a z0 c d y:ℤ}
 (ac:Account x z i b v k t e w g a z0 c)
 (dn:d<=0) (dy:y<=0)
 (pay:0<=24*k+18*(2*t+e)-8*e-3*(g-w)-23*g+72*i-36*v+10*d+14*y) :
 K7m x:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 have dy:=Int.cast_le (R:=ℚ).mpr dy
 have pay:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at dn dy pay
 unfold K7m
 linarith only[ii,iv,ik,ir,ie,iw,ig,pay,dn,dy]
end ProximityPrize.SubmissionBinaryLower.T60
