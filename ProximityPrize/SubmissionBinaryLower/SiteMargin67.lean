import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39.Frame53
open B6407NativePlace
set_option maxHeartbeats 2000000
variable {k r e w a H G c b v i p T u z L xT:ℤ}

theorem cash67 (h:Frame53 k r e w a H G c b v i p T u z L xT):
 T≤0 ∨ (2≤T ∧ 5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p):=by
 rcases h.fix with t|⟨t,_,_⟩
 ·exact .inl t
 exact .inr ⟨t,h.pay.fixed67 (by omega)⟩

private theorem share67 (q x y z r s t:ℤ)
 (d:0≤q+20*max x (max (min y z) (max r (max (s/6) (t/12))))):
 0≤q+20*x ∨ (0≤q+20*y ∧ 0≤q+20*z) ∨ 0≤q+20*r ∨
 0≤6*q+20*s ∨ 0≤12*q+20*t:=by omega

theorem zero67 (h:Frame53 k r e w a H 0 c b v i p T u z L xT):
 2≤T ∨ k≤a-2*w ∨
 0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*(1-e)+v-2*i) ∨
 (0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(a+3*(1-e)+e-4*w) ∧
  0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(2*(1-e)+r+1-2*w)) ∨
 0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*(3*r-2*a+2*(1-e)-e+1) ∨
 0≤6*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-a-12*w+8*r+10*(1-e)-3*e+i+8) ∨
 0≤12*(2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a)+20*(-4*a-20*w+16*r+19*(1-e)-7*e+16):=by
 rcases h.fix with t|⟨t,_,_⟩
 ·right
  rcases h.pay.litZ67 rfl (le_antisymm t h.pay.pole.1) with l|d
  ·exact .inl l
  right
  apply share67
  change 0≤2*p-5*(8*k-4*w+a+e)-15*(1-e)+42*i+31+15*a+20*Light54.cap67 a w r e i v
  split at d <;> omega
 exact .inl t
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39.Frame53
