import ProximityPrize.SubmissionBinaryLower.LogAccount72
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def dhe(x:ℕ→ℚ):Prop :=
 0<=11*(x 10/2)+7*nJ x-3*jH x-(kH x-x 14)-10*kH x+20*(x 4+x 5)-23*x 6 /\
 0<=11*(x 10/2)+9*nJ x-6*jH x-2*(kH x-x 14)-10*kH x+27*(x 4+x 5)-23*x 6+7*x 5
theorem l0c{x:ℕ→ℚ}{z:ℚ}{i b v k t e w g a z0 c d y:ℤ}
 (ac:acW x z i b v k t e w g a z0 c)
 (dn:d<=0)(dy:y<=0)
 (pay:0<=11*k+7*(2*t+e)-3*e-(g-w)-10*g+20*i-23*v+4*d+7*y)
 (nze:0<=11*k+9*(2*t+e)-6*e-2*(g-w)-10*g+27*i-23*v+3*d+8*y+7*b) :
 dhe x:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 have dy:=Int.cast_le (R:=ℚ).mpr dy
 have pay:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at dn dy pay
 have nze:=Int.cast_le (R:=ℚ).mpr nze
 push_cast at nze
 unfold dhe
 constructor
 ·linarith only[ii,iv,ik,ir,ie,iw,ig,pay,dn,dy]
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,nze,dn,dy]
end ProximityPrize.SubmissionBinaryLower.T60
end
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def hDz(x:ℕ→ℚ)(db dp dt:ℚ):Prop :=
 flw x db dp dt\/(flv x db dp dt/\fmm x)\/ecZ x db dp dt
def edg(x:ℕ→ℚ)(z db dp dt:ℚ):Prop :=
  721*db+373*dp<=443*(x 10/2)+294*nJ x-115*jH x-128*(kH x-x 14)-311*kH x+
    900*(x 4+x 5)-328*x 5-891*x 6 /\
  0<=1729*(x 10/2)+1271*nJ x-1226*jH x-813*(kH x-x 14)-887*kH x+
    6000*(x 4+x 5)-2073*x 5-6000*x 6 /\
  0<=1828*(x 10/2)+1172*nJ x-455*jH x-514*(kH x-x 14)-1272*kH x+
    6000*(x 4+x 5)-2179*x 5-6000*x 6 /\
  8700*db+4850*dp<=3002*(x 10/2)+1925*nJ x-751*jH x-847*(kH x-x 14)-2088*kH x+6000*(x 4+x 5)-956*x 5-5999*x 6 /\
  0<=2125*(x 10/2)+2119*nJ x-2114*jH x-1311*(kH x-x 14)-1064*kH x+3474*(x 4+x 5)-25*x 5-1509*x 6 /\
  0<=4*(x 10/2)+nJ x-jH x-(kH x-x 14)-2*kH x+
    12*(x 4+x 5)-4*x 5-8*x 6+2*x 23 /\
  (106*db+62*dp-49*dt<=38*(x 10/2)+24*nJ x-10*jH x-6*(kH x-x 14)-32*kH x+75*(x 4+x 5)-75*x 6 \/
   908*db+481*dp+41*dt<=359*(x 10/2)+122*nJ x-43*jH x-68*(kH x-x 14)-219*kH x+662*(x 4+x 5)-160*x 5-578*x 6 /\
      (dhe x\/hDz x db dp dt))
end ProximityPrize.SubmissionBinaryLower.T60
