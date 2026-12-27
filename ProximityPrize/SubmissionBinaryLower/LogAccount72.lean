import ProximityPrize.SubmissionBinaryLower.OrderBills69
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430

def LogRow72 (x:ℕ→ℚ) (db dp dt:ℚ) : Prop :=
 27*db+16*dp-32*dt≤9*(x 10/2)+7*uDegree x-2*yDegree x-2*(qDegree x-x 14)-9*qDegree x+17*(x 4+x 5)-22*x 6+2*x 9

def FlatRow72 (x:ℕ→ℚ) (db dp dt:ℚ) : Prop :=
 1676*db+985*dp-24*dt≤522*(x 10/2)+463*uDegree x-140*yDegree x-169*(qDegree x-x 14)-422*qDegree x+1219*(x 4+x 5)-1198*x 6+
  264*(x 16-(x 17-x 19)/2-1)+2229*(8+yDegree x/128+(x 18-x 19)/32)

def FlatNilRow72 (x:ℕ→ℚ) (db dp dt:ℚ) : Prop :=
 404*db+316*dp-632*dt≤157*(x 10/2)+159*uDegree x-2*yDegree x+69*(qDegree x-x 14)-298*qDegree x+88*(x 4+x 5)

variable {x:ℕ→ℚ} {z:ℚ} {i b v k t e w g a z0 c d h p:ℤ} {db dp dt:ℕ}

theorem log_account72 (ac:Account x z i b v k t e w g a z0 c)
  (dn:d≤0) (pay:27*(db:ℤ)+16*dp-32*dt≤9*k+7*(2*t+e)-2*e-2*(g-w)-9*g+17*i-22*v+9*d+2*h)
  (hi:(h:ℚ)≤x 9) : LogRow72 x db dp dt:=by
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  have pay:=Int.cast_le (R:=ℚ).mpr pay
  push_cast at dn pay
  unfold LogRow72
  linarith only[ac.ii,ac.iv,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig,hi,dn,pay]

theorem flat_account72 (ac:Account x z i b v k t e w g a z0 c)
  (dn:d≤0) (pay:1676*(db:ℤ)+985*dp-24*dt≤522*k+463*(2*t+e)-140*e-169*(g-w)-422*g+1219*i-1198*v+322*d+264*p+h)
  (hi:(h:ℚ)≤2229*(8+yDegree x/128+(x 18-x 19)/32))
  (hp:(p:ℚ)≤x 16-(x 17-x 19)/2-1) : FlatRow72 x db dp dt:=by
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  have pay:=Int.cast_le (R:=ℚ).mpr pay
  push_cast at dn pay
  unfold FlatRow72
  linarith only[ac.ii,ac.iv,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig,hi,hp,dn,pay]

theorem flat_nil_account72 (ac:Account x z i b v k t e w g a z0 c)
  (dn:d≤0) (pay:404*(db:ℤ)+316*dp-632*dt≤157*k+159*(2*t+e)-2*e+69*(g-w)-298*g+88*i+157*d) :
  FlatNilRow72 x db dp dt:=by
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  have pay:=Int.cast_le (R:=ℚ).mpr pay
  push_cast at dn pay
  unfold FlatNilRow72
  linarith only[ac.ii,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig,dn,pay]

end ProximityPrize.SubmissionBinaryLower.T60
