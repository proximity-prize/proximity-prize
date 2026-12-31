import ProximityPrize.SubmissionBinaryLower.AuxCaps70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def uAQx(x:ℕ→ℚ)(db dp dt:ℚ):Prop :=
 27*db+16*dp-32*dt<=9*(x 10/2)+7*uDegree x-2*yDegree x-2*(qDegree x-x 14)-9*qDegree x+17*(x 4+x 5)-22*x 6+2*x 9 /\
 0<=11*(x 10/2)+9*uDegree x-4*yDegree x-3*(qDegree x-x 14)-11*qDegree x+23*(x 4+x 5)-30*x 6+3*x 9
def uAQq(x:ℕ→ℚ)(db dp dt:ℚ):Prop :=
 1676*db+985*dp-24*dt<=522*(x 10/2)+463*uDegree x-140*yDegree x-169*(qDegree x-x 14)-422*qDegree x+1219*(x 4+x 5)-1198*x 6+
  264*(x 16-(x 17-x 19)/2-1)+2229*(8+yDegree x/128+(x 18-x 19)/32) /\
 0<=7*(x 10/2)+14*uDegree x-7*yDegree x-16*(qDegree x-x 14)-6*qDegree x+32*(x 4+x 5)+22*x 5-32*x 6+5*(x 16-(x 17-x 19)/2-1)+196*(8+yDegree x/128+(x 18-x 19)/32)+13*((x 18-x 19)/2)+6*db-4*dp-10*dt+13*(2*uDegree x-x 9)
def uAYo(x:ℕ→ℚ):Prop :=
 0<=201*(x 10/2)+86*uDegree x-85*yDegree x-68*(qDegree x-x 14)-101*qDegree x+(0)+389*(x 4+x 5)-13*x 5-573*x 6+78*(x 16-(x 17-x 19)/2-1)+(2229*(8+yDegree x/128+(x 18-x 19)/32))+88*x 23 /\
 0<=341*(x 10/2)+661*uDegree x-520*yDegree x-325*(qDegree x-x 14)-241*qDegree x+141*(0)+948*(x 4+x 5)-1211*x 6+141*(x 16-(x 17-x 19)/2-1)+(2229*(8+yDegree x/128+(x 18-x 19)/32))-129*((x 18-x 19)/2) /\
 0<=54*(x 10/2)+19*uDegree x-19*yDegree x-16*(qDegree x-x 14)-27*qDegree x+108*(x 4+x 5)-38*x 5-108*x 6+19*(x 16-(x 17-x 19)/2-1)+174*(8+yDegree x/128+(x 18-x 19)/32)+19*x 23-12*((x 18-x 19)/2) /\
 0<=19*(x 10/2)+37*uDegree x-26*yDegree x-17*(qDegree x-x 14)-15*qDegree x+58*(x 4+x 5)+1*x 5-84*x 6+11*(x 16-(x 17-x 19)/2-1)+126*(8+yDegree x/128+(x 18-x 19)/32)-10*((x 18-x 19)/2) /\
 0<=318*(x 10/2)+150*uDegree x-31*yDegree x-64*(qDegree x-x 14)-217*qDegree x+601*(x 4+x 5)-172*x 5-900*x 6+32*(x 16-(x 17-x 19)/2-1)+65*(8+yDegree x/128+(x 18-x 19)/32)-2*x 23+19*((x 18-x 19)/2) /\
 0<=25*(x 10/2)+18*uDegree x-17*yDegree x-19*(qDegree x-x 14)-12*qDegree x+64*(x 4+x 5)-11*x 5-66*x 6+74*(8+yDegree x/128+(x 18-x 19)/32)-1*x 23+9*(2*uDegree x-x 9) /\
 0<=85*(x 10/2)+84*uDegree x-31*yDegree x-79*(qDegree x-x 14)-67*qDegree x+170*(x 4+x 5)-278*x 6+53*(x 16-(x 17-x 19)/2-1)+1116*(8+yDegree x/128+(x 18-x 19)/32)+60*(2*uDegree x-x 9) /\
 0<=101*(x 10/2)+163*uDegree x-148*yDegree x-203*(qDegree x-x 14)-53*qDegree x+207*(x 4+x 5)+200*x 5-211*x 6+15*(x 16-(x 17-x 19)/2-1)+1761*(8+yDegree x/128+(x 18-x 19)/32)+145*(2*uDegree x-x 9)
def uAQp(x:ℕ→ℚ)(db dp dt:ℚ):Prop :=
 404*db+316*dp-632*dt<=157*(x 10/2)+159*uDegree x-2*yDegree x+69*(qDegree x-x 14)-298*qDegree x+88*(x 4+x 5)
variable {x:ℕ→ℚ}{z:ℚ}{i b v k t e w g a z0 c d h p:ℤ}{db dp dt:ℕ}
theorem uCTu(ac:Account x z i b v k t e w g a z0 c)
 (dn:d<=0)(pay:27*(db:ℤ)+16*dp-32*dt<=9*k+7*(2*t+e)-2*e-2*(g-w)-9*g+17*i-22*v+9*d+2*h)
 (hi:(h:ℚ)<=x 9)
 (extra:0<=11*k+9*(2*t+e)-4*e-3*(g-w)-11*g+23*i-30*v+11*d+3*h)
 (den:(p:ℚ)=(x 18-x 19)/2):uAQx x db dp dt:=by
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 have pay:=Int.cast_le (R:=ℚ).mpr pay
 have extra:=Int.cast_le (R:=ℚ).mpr extra
 push_cast at dn pay extra
 constructor
 ·linarith only[ac.ii,ac.iv,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig,hi,dn,pay]
 ·linarith only[ac.ii,ac.ib,ac.iv,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig,hi,dn,extra,den]
theorem uCEA{h1 h2 L M:ℤ}(ac:Account x z i b v k t e w g a z0 c)
 (dn:d<=0)(pay:1676*(db:ℤ)+985*dp-24*dt<=522*k+463*(2*t+e)-140*e-169*(g-w)-422*g+1219*i-1198*v+322*d+264*p+h)
 (hi:(h:ℚ)<=2229*(8+yDegree x/128+(x 18-x 19)/32))
 (hp:(p:ℚ)<=x 16-(x 17-x 19)/2-1)
 (pc:0<=7*k+14*(2*t+e)-7*e-16*(g-w)-6*g+32*i+22*b-32*v+7*d+5*p+196*h1+13*L+6*db-4*dp-10*dt+13*(2*(2*t+e)-M))
 (hi1:(h1:ℚ)<=8+yDegree x/128+(x 18-x 19)/32)(hi2:h2<=0)
 (hl:(L:ℚ)=(x 18-x 19)/2)(hm:(M:ℚ)=x 9):uAQq x db dp dt:=by
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 have pay:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at dn pay
 have hc:=Int.cast_le (R:=ℚ).mpr pc
 have hd:=Int.cast_le (R:=ℚ).mpr hi2
 push_cast at hc hd
 constructor
 ·linarith only[ac.ii,ac.iv,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig,hi,hp,dn,pay]
 ·linarith only[ac.ii,ac.ib,ac.iv,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig,hi1,hp,dn,hc,hd,hl,hm]
theorem uCD3{S L M h1 h2:ℤ}(ac:Account x z i b v k t e w g a z0 c)
  (dn:d<=0)
  (pa:0<=201*k+86*(2*t+e)-85*e-68*(g-w)-101*g+d+389*i-13*b-573*v+78*p+h+88*S)
  (pb:0<=341*k+661*(2*t+e)-520*e-325*(g-w)-241*g+141*d+948*i-1211*v+141*p+h-129*L)
  (pc:0<=54*k+19*(2*t+e)-19*e-16*(g-w)-27*g+108*i-38*b-108*v+19*p+174*h1+19*S-12*L+27*h2)
  (pf176:0<=19*k+37*(2*t+e)-26*e-17*(g-w)-15*g+58*i+1*b-84*v+11*d+11*p+126*h1+4*h2-10*L)
  (pf341:0<=318*k+150*(2*t+e)-31*e-64*(g-w)-217*g+601*i-172*b-900*v+118*d+32*p+65*h1+100*h2-2*S+19*L)
  (pf173:0<=25*k+18*(2*t+e)-17*e-19*(g-w)-12*g+64*i-11*b-66*v+1*d+74*h1+12*h2-1*S+9*(2*(2*t+e)-M))
  (pf339:0<=85*k+84*(2*t+e)-31*e-79*(g-w)-67*g+170*i-278*v+53*d+53*p+1116*h1+16*h2+60*(2*(2*t+e)-M))
  (pf80:0<=101*k+163*(2*t+e)-148*e-203*(g-w)-53*g+207*i+200*b-211*v+15*d+15*p+1761*h1+43*h2+145*(2*(2*t+e)-M))
  (hm:(M:ℚ)=x 9)(hi1:(h1:ℚ)<=8+yDegree x/128+(x 18-x 19)/32)(hi2:h2<=0)
  (hi:(h:ℚ)<=2229*(8+yDegree x/128+(x 18-x 19)/32))
  (hp:(p:ℚ)<=x 16-(x 17-x 19)/2-1)
  (hs:(S:ℚ)=x 23)(hl:(L:ℚ)=(x 18-x 19)/2):uAYo x:=by
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  have ha:=Int.cast_le (R:=ℚ).mpr pa
  have hb:=Int.cast_le (R:=ℚ).mpr pb
  push_cast at dn ha hb
  refine⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linear_combination ha+201/2*ac.ik+86*ac.ir-85*ac.ie+68*ac.iw-169*ac.ig+dn+389*ac.ii-13*ac.ib-573*ac.iv+78*hp+hi+88*hs
  ·linear_combination hb+341/2*ac.ik+661*ac.ir-520*ac.ie+325*ac.iw-566*ac.ig+141*dn+948*ac.ii-1211*ac.iv+141*hp+hi-129*hl
  ·have hc:=Int.cast_le (R:=ℚ).mpr pc
   have hd:=Int.cast_le (R:=ℚ).mpr hi2
   push_cast at hc hd
   linarith only[hc,hd,hi1,hp,hs,hl,ac.ii,ac.iv,ac.ib,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig]
  ·have hx:=Int.cast_le (R:=ℚ).mpr pf176
   have hd:=Int.cast_le (R:=ℚ).mpr hi2
   push_cast at hx hd
   linarith only[hx,dn,hd,hi1,hp,hs,hl,ac.ii,ac.iv,ac.ib,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig]
  ·have hx:=Int.cast_le (R:=ℚ).mpr pf341
   have hd:=Int.cast_le (R:=ℚ).mpr hi2
   push_cast at hx hd
   linarith only[hx,dn,hd,hi1,hp,hs,hl,ac.ii,ac.iv,ac.ib,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig]
  ·have hx:=Int.cast_le (R:=ℚ).mpr pf173
   have hd:=Int.cast_le (R:=ℚ).mpr hi2
   push_cast at hx hd
   linarith only[hx,dn,hd,hi1,hp,hs,hl,hm,ac.ii,ac.iv,ac.ib,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig]
  ·have hx:=Int.cast_le (R:=ℚ).mpr pf339
   have hd:=Int.cast_le (R:=ℚ).mpr hi2
   push_cast at hx hd
   linarith only[hx,dn,hd,hi1,hp,hs,hl,hm,ac.ii,ac.iv,ac.ib,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig]
  ·have hx:=Int.cast_le (R:=ℚ).mpr pf80
   have hd:=Int.cast_le (R:=ℚ).mpr hi2
   push_cast at hx hd
   linarith only[hx,dn,hd,hi1,hp,hs,hl,hm,ac.ii,ac.iv,ac.ib,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig]
theorem uCEH(ac:Account x z i b v k t e w g a z0 c)
 (dn:d<=0)(pay:404*(db:ℤ)+316*dp-632*dt<=157*k+159*(2*t+e)-2*e+69*(g-w)-298*g+88*i+157*d) :
 uAQp x db dp dt:=by
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 have pay:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at dn pay
 unfold uAQp
 linarith only[ac.ii,ac.ik,ac.ir,ac.ie,ac.iw,ac.ig,dn,pay]
end ProximityPrize.SubmissionBinaryLower.T60
