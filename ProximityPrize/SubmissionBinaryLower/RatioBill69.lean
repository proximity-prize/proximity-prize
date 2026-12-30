import ProximityPrize.SubmissionBinaryLower.LogAccount72
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def uADN (x:ℕ->ℚ) : Prop :=
 0 <= 24*(x 10/2)+18*uDegree x-8*yDegree x-3*(qDegree x-x 14)-23*qDegree x+72*(x 4+x 5)-12*x 5-36*x 6
theorem uCSS {x:ℕ->ℚ} {z:ℚ} {i b v k t e w g a z0 c d y:ℤ}
 (ac:Account x z i b v k t e w g a z0 c)
 (dn:d<=0) (dy:y<=0)
 (pay:0<=24*k+18*(2*t+e)-8*e-3*(g-w)-23*g+72*i-12*b-36*v+10*d+14*y) :
 uADN x:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 have dy:=Int.cast_le (R:=ℚ).mpr dy
 have pay:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at dn dy pay
 unfold uADN
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pay,dn,dy]
end ProximityPrize.SubmissionBinaryLower.T60
end
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def uAn7 (x:ℕ->ℚ) (db dp dt:ℚ) : Prop :=
 uAQx x db dp dt \/ (uAQq x db dp dt /\ uAYo x) \/ uAQp x db dp dt
def uARB (x:ℕ->ℚ) (z db dp dt:ℚ) : Prop :=
  721*db+373*dp <= 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+
    900*(x 4+x 5)-328*x 5-891*x 6 /\
  0 <= 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+
    6000*(x 4+x 5)-2073*x 5-6000*x 6 /\
  0 <= 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+
    6000*(x 4+x 5)-2179*x 5-6000*x 6 /\
  8700*db+4850*dp <= 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6 /\
  0 <= 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6 /\
  0 <= 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+
    12*(x 4+x 5)-4*x 5-8*x 6+2*x 23 /\
  (106*db+62*dp-49*dt <= 38*(x 10/2)+24*uDegree x-10*yDegree x-6*(qDegree x-x 14)-32*qDegree x+75*(x 4+x 5)-75*x 6 \/
   908*db+481*dp+41*dt <= 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6 /\
      (uADN x \/ uAn7 x db dp dt))
end ProximityPrize.SubmissionBinaryLower.T60
