import ProximityPrize.SubmissionBinaryLower.LogAccount72
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def H9V (x:ℕ->ℚ):Prop:=
 0<=24*(x 10/2)+18*QY x-8*LV x-3*(Nc x-x 14)-23*Nc x+72*(x 4+x 5)-36*x 6∧
 0<=3*(x 10/2)+2*QY x-LV x-3*Nc x+3*(x 4+x 5)-5*x 6
theorem SOA {x:ℕ->ℚ} {z:ℚ} {i b v k t e w g a z0 c d y:ℤ}
 (ac:AZi x z i b v k t e w g a z0 c)
 (dn:d<=0) (dy:y<=0)
 (KX:0<=24*k+18*(2*t+e)-8*e-3*(g-w)-23*g+72*i-36*v+10*d+14*y)
 (second:0<=3*k+2*(2*t+e)-e-3*g+3*i-5*v+d+2*y):
 H9V x:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 have dy:=Int.cast_le (R:=ℚ).mpr dy
 have KX:=Int.cast_le (R:=ℚ).mpr KX
 push_cast at dn dy KX
 have second:=Int.cast_le (R:=ℚ).mpr second
 push_cast at second
 constructor
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,KX,dn,dy]
 .linarith only[ii,iv,ik,ir,ie,ig,second,dn,dy]
end ProximityPrize.SubmissionBinaryLower.T60
end
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def Icj (x:ℕ->ℚ):Prop:=0<=8*(x 4+x 5)-9*x 6+3*(x 10/2)+7*QY x-2*LV x-3*(Nc x-x 14)-2*Nc x+20*(8+LV x/128+(x 18-x 19)/32)-2*x 9
def Mso (x:ℕ->ℚ) (db dp dt:ℚ):Prop:=
 (Jh3 x db dp dt/\ JiO x/\ Icj x) \/H9h x db dp dt
def H9z (x:ℕ->ℚ) (z db dp dt:ℚ):Prop:=
  721*db+373*dp<=443*(x 10/2)+294*QY x-115*LV x-128*(Nc x-x 14)-311*Nc x+
    900*(x 4+x 5)-328*x 5-891*x 6/\
  0<=1729*(x 10/2)+1271*QY x-1226*LV x-813*(Nc x-x 14)-887*Nc x+
    6000*(x 4+x 5)-2073*x 5-6000*x 6/\
  0<=1828*(x 10/2)+1172*QY x-455*LV x-514*(Nc x-x 14)-1272*Nc x+
    6000*(x 4+x 5)-2179*x 5-6000*x 6/\
  8700*db+4850*dp<=3002*(x 10/2)+1925*QY x-751*LV x-847*(Nc x-x 14)-2088*Nc x+6000*(x 4+x 5)-956*x 5-5999*x 6/\
  0<=2125*(x 10/2)+2119*QY x-2114*LV x-1311*(Nc x-x 14)-1064*Nc x+3474*(x 4+x 5)-25*x 5-1509*x 6/\
  0<=4*(x 10/2)+QY x-LV x-(Nc x-x 14)-2*Nc x+
    12*(x 4+x 5)-4*x 5-8*x 6+2*x 23/\
  (106*db+62*dp-49*dt<=38*(x 10/2)+24*QY x-10*LV x-6*(Nc x-x 14)-32*Nc x+75*(x 4+x 5)-75*x 6 \/
   908*db+481*dp+41*dt<=359*(x 10/2)+122*QY x-43*LV x-68*(Nc x-x 14)-219*Nc x+662*(x 4+x 5)-160*x 5-578*x 6/\
      (H9V x \/Mso x db dp dt))
end ProximityPrize.SubmissionBinaryLower.T60
