import ProximityPrize.SubmissionBinaryLower.AuxCaps70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl

def uAQx (x:ℕ→ℚ) (db dp dt:ℚ) : Prop :=
 27*db+16*dp-32*dt≤9*(x 10/2)+7*uDegree x-2*yDegree x-2*(qDegree x-x 14)-9*qDegree x+17*(x 4+x 5)-22*x 6+2*x 9

def uAQq (x:ℕ→ℚ) (db dp dt:ℚ) : Prop :=
 1676*db+985*dp-24*dt≤522*(x 10/2)+463*uDegree x-140*yDegree x-169*(qDegree x-x 14)-422*qDegree x+1219*(x 4+x 5)-1198*x 6+
  264*(x 16-(x 17-x 19)/2-1)+2229*(8+yDegree x/128+(x 18-x 19)/32) ∧
 0≤12*(x 10/2)+11*uDegree x-7*yDegree x-13*(qDegree x-x 14)-7*qDegree x+16*(x 4+x 5)+16*x 5-16*x 6+3*(x 16-(x 17-x 19)/2-1)+120*(8+yDegree x/128+(x 18-x 19)/32)+16*((x 18-x 19)/2)+3*db-24*dp-14*dt+9*(2*uDegree x-x 9)

def uAYo (x:ℕ→ℚ) : Prop :=
 0≤201*(x 10/2)+86*uDegree x-85*yDegree x-68*(qDegree x-x 14)-101*qDegree x+(0)+389*(x 4+x 5)-13*x 5-573*x 6+78*(x 16-(x 17-x 19)/2-1)+(2229*(8+yDegree x/128+(x 18-x 19)/32))+88*x 23 ∧
 0≤341*(x 10/2)+661*uDegree x-520*yDegree x-325*(qDegree x-x 14)-241*qDegree x+141*(0)+948*(x 4+x 5)-1211*x 6+141*(x 16-(x 17-x 19)/2-1)+(2229*(8+yDegree x/128+(x 18-x 19)/32))-129*((x 18-x 19)/2) ∧
 0≤54*(x 10/2)+19*uDegree x-19*yDegree x-16*(qDegree x-x 14)-27*qDegree x+108*(x 4+x 5)-38*x 5-108*x 6+19*(x 16-(x 17-x 19)/2-1)+174*(8+yDegree x/128+(x 18-x 19)/32)+19*x 23-12*((x 18-x 19)/2)

def uAQp (x:ℕ→ℚ) (db dp dt:ℚ) : Prop :=
 404*db+316*dp-632*dt≤157*(x 10/2)+159*uDegree x-2*yDegree x+69*(qDegree x-x 14)-298*qDegree x+88*(x 4+x 5)

variable {x:ℕ→ℚ} {z:ℚ} {i b v k t e w g a z0 c d h p:ℤ} {db dp dt:ℕ}

theorem uCTu (ac:Account x z i b v k t e w g a z0 c)
  (dn:d≤0) (pay:27*(db:ℤ)+16*dp-32*dt≤9*k+7*(2*t+e)-2*e-2*(g-w)-9*g+17*i-22*v+9*d+2*h)
  (hi:(h:ℚ)≤x 9) : uAQx x db dp dt:=by
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  have pay:=Int.cast_le (R:=ℚ).mpr pay
  push_cast at dn pay
  unfold uAQx
  linarith only[ac.ii,ac.iv,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig,hi,dn,pay]

theorem uCEA {h1 h2 L M:ℤ} (ac:Account x z i b v k t e w g a z0 c)
  (dn:d≤0) (pay:1676*(db:ℤ)+985*dp-24*dt≤522*k+463*(2*t+e)-140*e-169*(g-w)-422*g+1219*i-1198*v+322*d+264*p+h)
  (hi:(h:ℚ)≤2229*(8+yDegree x/128+(x 18-x 19)/32))
  (hp:(p:ℚ)≤x 16-(x 17-x 19)/2-1)
  (pc:0≤12*k+11*(2*t+e)-7*e-13*(g-w)-7*g+16*i+16*b-16*v+4*d+3*p+120*h1+16*L+4*h2+3*db-24*dp-14*dt+9*(2*(2*t+e)-M))
  (hi1:(h1:ℚ)≤8+yDegree x/128+(x 18-x 19)/32) (hi2:h2≤0)
  (hl:(L:ℚ)=(x 18-x 19)/2) (hm:(M:ℚ)=x 9) : uAQq x db dp dt:=by
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  have pay:=Int.cast_le (R:=ℚ).mpr pay
  push_cast at dn pay
  have hc:=Int.cast_le (R:=ℚ).mpr pc
  have hd:=Int.cast_le (R:=ℚ).mpr hi2
  push_cast at hc hd
  constructor
  ·linarith only[ac.ii,ac.iv,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig,hi,hp,dn,pay]
  ·linarith only[ac.ii,ac.ib,ac.iv,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig,hi1,hp,dn,hc,hd,hl,hm]

theorem uCD3 {S L h1 h2:ℤ} (ac:Account x z i b v k t e w g a z0 c)
  (dn:d≤0)
  (pa:0≤201*k+86*(2*t+e)-85*e-68*(g-w)-101*g+d+389*i-13*b-573*v+78*p+h+88*S)
  (pb:0≤341*k+661*(2*t+e)-520*e-325*(g-w)-241*g+141*d+948*i-1211*v+141*p+h-129*L)
  (pc:0≤54*k+19*(2*t+e)-19*e-16*(g-w)-27*g+108*i-38*b-108*v+19*p+174*h1+19*S-12*L+27*h2)
  (hi1:(h1:ℚ)≤8+yDegree x/128+(x 18-x 19)/32) (hi2:h2≤0)
  (hi:(h:ℚ)≤2229*(8+yDegree x/128+(x 18-x 19)/32))
  (hp:(p:ℚ)≤x 16-(x 17-x 19)/2-1)
  (hs:(S:ℚ)=x 23) (hl:(L:ℚ)=(x 18-x 19)/2) : uAYo x:=by
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  have ha:=Int.cast_le (R:=ℚ).mpr pa
  have hb:=Int.cast_le (R:=ℚ).mpr pb
  push_cast at dn ha hb
  refine ⟨?_,?_,?_⟩
  ·linear_combination ha + 201/2 * ac.ik + 86 * ac.ir - 85 * ac.ie + 68 * ac.iw - 169 * ac.ig + dn + 389 * ac.ii - 13 * ac.ib - 573 * ac.iv + 78 * hp + hi + 88 * hs
  ·linear_combination hb + 341/2 * ac.ik + 661 * ac.ir - 520 * ac.ie + 325 * ac.iw - 566 * ac.ig + 141 * dn + 948 * ac.ii - 1211 * ac.iv + 141 * hp + hi - 129 * hl
  ·have hc:=Int.cast_le (R:=ℚ).mpr pc
   have hd:=Int.cast_le (R:=ℚ).mpr hi2
   push_cast at hc hd
   linarith only[hc,hd,hi1,hp,hs,hl,ac.ii,ac.iv,ac.ib,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig]

theorem uCEH (ac:Account x z i b v k t e w g a z0 c)
  (dn:d≤0) (pay:404*(db:ℤ)+316*dp-632*dt≤157*k+159*(2*t+e)-2*e+69*(g-w)-298*g+88*i+157*d) :
  uAQp x db dp dt:=by
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  have pay:=Int.cast_le (R:=ℚ).mpr pay
  push_cast at dn pay
  unfold uAQp
  linarith only[ac.ii,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig,dn,pay]

end ProximityPrize.SubmissionBinaryLower.T60
