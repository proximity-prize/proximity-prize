import ProximityPrize.SubmissionBinaryLower.AuxCaps70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def kVi (x:ℕ->ℚ) (db dp dt:ℚ):Prop:=
 27*db+16*dp-32*dt<=9*(x 10/2)+7*x_C x-2*xKB x-2*(x_B x-x 14)-9*x_B x+17*(x 4+x 5)-22*x 6+2*x 9
def kVq (x:ℕ->ℚ) (db dp dt:ℚ):Prop:=
 1676*db+985*dp-24*dt<=522*(x 10/2)+463*x_C x-140*xKB x-169*(x_B x-x 14)-422*x_B x+1219*(x 4+x 5)-1198*x 6+
  264*(x 16-(x 17-x 19)/2-1)+2229*(8+xKB x/128+(x 18-x 19)/32)
def kVs (x:ℕ->ℚ):Prop:=
 0<=404727301*(x 10/2)+499273259*x_C x-195546093*xKB x-247612123*(x_B x-x 14)-221406073*x_B x+38084854*(0)+1000000003*(x 4+x 5)-18302499*x 5-934839091*x 6+1000000003*(8+xKB x/128+(x 18-x 19)/32)+366642438*(0)-132821148*x 9
def kVr (x:ℕ->ℚ) (db dp dt:ℚ):Prop:=
 404*db+316*dp-632*dt<=157*(x 10/2)+159*x_C x-2*xKB x+69*(x_B x-x 14)-298*x_B x+88*(x 4+x 5)
variable {x:ℕ->ℚ} {z:ℚ} {i b v k t e w g a z0 c d h p:ℤ} {db dp dt:ℕ}
theorem kVt (ac:Account x z i b v k t e w g a z0 c)
 (dn:d<=0) (pay:27*(db:ℤ)+16*dp-32*dt<=9*k+7*(2*t+e)-2*e-2*(g-w)-9*g+17*i-22*v+9*d+2*h)
 (hi:(h:ℚ)<=x 9):kVi x db dp dt:=by
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 have pay:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at dn pay
 unfold kVi
 linarith only[ac.ii,ac.iv,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig,hi,dn,pay]
theorem kVu (ac:Account x z i b v k t e w g a z0 c)
 (dn:d<=0) (pay:1676*(db:ℤ)+985*dp-24*dt<=522*k+463*(2*t+e)-140*e-169*(g-w)-422*g+1219*i-1198*v+322*d+264*p+h)
 (hi:(h:ℚ)<=2229*(8+xKB x/128+(x 18-x 19)/32))
 (hp:(p:ℚ)<=x 16-(x 17-x 19)/2-1):kVq x db dp dt:=by
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 have pay:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at dn pay
 unfold kVq
 linarith only[ac.ii,ac.iv,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig,hi,hp,dn,pay]
theorem kVh {m:ℤ} (ac:Account x z i b v k t e w g a z0 c)
 (dn:d<=0)
 (row:0<=809454602*k+998546518*(2*t+e)-391092186*e-495224246*(g-w)-442812146*g+76169708*d+2000000006*i-36604998*b-1869678182*v+h-265642296*m)
 (hi:(h:ℚ)<=2000000006*(8+xKB x/128+(x 18-x 19)/32))
 (hm:(m:ℚ)=x 9) :
 0<=404727301*(x 10/2)+499273259*x_C x-195546093*xKB x-247612123*(x_B x-x 14)-221406073*x_B x+38084854*(0)+1000000003*(x 4+x 5)-18302499*x 5-934839091*x 6+1000000003*(8+xKB x/128+(x 18-x 19)/32)+366642438*(0)-132821148*x 9:=by
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 have pay:=Int.cast_le (R:=ℚ).mpr row
 push_cast at dn pay
 linarith only[ac.ii,ac.ib,ac.iv,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig,ac.ia,dn,pay,hi,hm]
theorem kVv (ac:Account x z i b v k t e w g a z0 c)
 (dn:d<=0) (pay:404*(db:ℤ)+316*dp-632*dt<=157*k+159*(2*t+e)-2*e+69*(g-w)-298*g+88*i+157*d) :
 kVr x db dp dt:=by
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 have pay:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at dn pay
 unfold kVr
 linarith only[ac.ii,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig,dn,pay]
end ProximityPrize.SubmissionBinaryLower.T60
