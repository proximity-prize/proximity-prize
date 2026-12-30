import ProximityPrize.SubmissionBinaryLower.AuxCaps70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def uAQx (x:ℕ->ℚ)(db a dt:ℚ) : Prop :=
 27*db+16*a-32*dt<=9*(x 10/2)+7*uDegree x-2*yDegree x-2*(qDegree x-x 14)-9*qDegree x+17*(x 4+x 5)-22*x 6+2*x 9 /\
 0<=7*(x 10/2)+7*uDegree x-6*yDegree x-3*(qDegree x-x 14)-7*qDegree x+48*(x 4+x 5)-8*x 5-20*x 6+3*x 9+35*((x 18-x 19)/2) /\
 0<=64*(x 10/2)+100*uDegree x-163*yDegree x-68*(qDegree x-x 14)-60*qDegree x+600*(x 4+x 5)-399*x 5-457*x 6+65*x 9+500*((x 18-x 19)/2)
def uAQq (x:ℕ->ℚ)(db a dt:ℚ) : Prop :=
 1676*db+985*a-24*dt<=522*(x 10/2)+463*uDegree x-140*yDegree x-169*(qDegree x-x 14)-422*qDegree x+1219*(x 4+x 5)-1198*x 6+
  264*(x 16-(x 17-x 19)/2-1)+2229*(8+yDegree x/128+(x 18-x 19)/32) /\
 0<=7*(x 10/2)+14*uDegree x-7*yDegree x-16*(qDegree x-x 14)-6*qDegree x+32*(x 4+x 5)+22*x 5-32*x 6+5*(x 16-(x 17-x 19)/2-1)+196*(8+yDegree x/128+(x 18-x 19)/32)+13*((x 18-x 19)/2)+6*db-4*a-10*dt+13*(2*uDegree x-x 9)
def uAYo (x:ℕ->ℚ) : Prop :=
 0<=201*(x 10/2)+86*uDegree x-85*yDegree x-68*(qDegree x-x 14)-101*qDegree x+(0)+389*(x 4+x 5)-13*x 5-573*x 6+78*(x 16-(x 17-x 19)/2-1)+(2229*(8+yDegree x/128+(x 18-x 19)/32))+88*x 23 /\
 0<=341*(x 10/2)+661*uDegree x-520*yDegree x-325*(qDegree x-x 14)-241*qDegree x+141*(0)+948*(x 4+x 5)-1211*x 6+141*(x 16-(x 17-x 19)/2-1)+(2229*(8+yDegree x/128+(x 18-x 19)/32))-129*((x 18-x 19)/2) /\
 0<=54*(x 10/2)+19*uDegree x-19*yDegree x-16*(qDegree x-x 14)-27*qDegree x+108*(x 4+x 5)-38*x 5-108*x 6+19*(x 16-(x 17-x 19)/2-1)+174*(8+yDegree x/128+(x 18-x 19)/32)+19*x 23-12*((x 18-x 19)/2) /\
 0<=19*(x 10/2)+37*uDegree x-26*yDegree x-17*(qDegree x-x 14)-15*qDegree x+58*(x 4+x 5)+1*x 5-84*x 6+11*(x 16-(x 17-x 19)/2-1)+126*(8+yDegree x/128+(x 18-x 19)/32)-10*((x 18-x 19)/2) /\
 0<=318*(x 10/2)+150*uDegree x-31*yDegree x-64*(qDegree x-x 14)-217*qDegree x+601*(x 4+x 5)-172*x 5-900*x 6+32*(x 16-(x 17-x 19)/2-1)+65*(8+yDegree x/128+(x 18-x 19)/32)-2*x 23+19*((x 18-x 19)/2) /\
 0<=14*(x 10/2)+20*uDegree x-18*yDegree x-27*(qDegree x-x 14)-7*qDegree x+120*(x 4+x 5)-99*x 5-41*x 6+(x 16-(x 17-x 19)/2-1)+232*(8+yDegree x/128+(x 18-x 19)/32)+((x 18-x 19)/2)+20*(2*uDegree x-x 9)
def uAQp (x:ℕ->ℚ)(db a dt:ℚ) : Prop :=
 404*db+316*a-632*dt<=157*(x 10/2)+159*uDegree x-2*yDegree x+69*(qDegree x-x 14)-298*qDegree x+88*(x 4+x 5)
variable {x:ℕ->ℚ} {z:ℚ} {i b v k t e w g a z0 c d h p:ℤ} {db dp dt:ℕ}
lemma uCTu (f:Account x z i b v k t e w g a z0 c)(j:d<=0)(pay:27*(db:ℤ)+16*dp-32*dt<=9*k+7*(2*t+e)-2*e-2*(g-w)-9*g+17*i-22*v+9*d+2*h)(m:(h:ℚ)<=x 9)(extra:0<=7*k+7*(2*t+e)-6*e-3*(g-w)-7*g+48*i-8*b-20*v+7*d+3*h+35*p)(l:0<=64*k+100*(2*t+e)-163*e-68*(g-w)-60*g+600*i-399*b-457*v+64*d+65*h+500*p)(n:(p:ℚ)=(x 18-x 19)/2) : uAQx x db dp dt:=by
  have j:=Int.cast_le (R:=ℚ).mpr j;have pay:=Int.cast_le (R:=ℚ).mpr pay;have extra:=Int.cast_le (R:=ℚ).mpr extra;have l:=Int.cast_le (R:=ℚ).mpr l
  push_cast at j pay extra l
  refine ⟨?_,?_,?_⟩
  .linarith only[f.ii,f.iv,f.ik,f.ir,f.ie,f.iw,f.ig,m,j,pay]
  .linarith only[f.ii,f.ib,f.iv,f.ik,f.ir,f.ie,f.iw,f.ig,m,j,extra,n]
  .linarith only[f.ii,f.ib,f.iv,f.ik,f.ir,f.ie,f.iw,f.ig,m,j,l,n]
lemma uCEA {h1 h2 L M:ℤ}(f:Account x z i b v k t e w g a z0 c)(j:d<=0)(pay:1676*(db:ℤ)+985*dp-24*dt<=522*k+463*(2*t+e)-140*e-169*(g-w)-422*g+1219*i-1198*v+322*d+264*p+h)(r:(h:ℚ)<=2229*(8+yDegree x/128+(x 18-x 19)/32))(n:(p:ℚ)<=x 16-(x 17-x 19)/2-1)(pc:0<=7*k+14*(2*t+e)-7*e-16*(g-w)-6*g+32*i+22*b-32*v+7*d+5*p+196*h1+13*L+6*db-4*dp-10*dt+13*(2*(2*t+e)-M))(o:(h1:ℚ)<=8+yDegree x/128+(x 18-x 19)/32)(q:h2<=0)(s:(L:ℚ)=(x 18-x 19)/2)(y:(M:ℚ)=x 9) : uAQq x db dp dt:=by
  have j:=Int.cast_le (R:=ℚ).mpr j;have pay:=Int.cast_le (R:=ℚ).mpr pay
  push_cast at j pay
  have l:=Int.cast_le (R:=ℚ).mpr pc;have m:=Int.cast_le (R:=ℚ).mpr q
  push_cast at l m
  constructor
  .linarith only[f.ii,f.iv,f.ik,f.ir,f.ie,f.iw,f.ig,r,n,j,pay]
  .linarith only[f.ii,f.ib,f.iv,f.ik,f.ir,f.ie,f.iw,f.ig,o,n,j,l,m,s,y]
lemma uCD3 {S L h1 h2 M:ℤ}(f:Account x z i b v k t e w g a z0 c)(l:d<=0)(pa:0<=201*k+86*(2*t+e)-85*e-68*(g-w)-101*g+d+389*i-13*b-573*v+78*p+h+88*S)(pb:0<=341*k+661*(2*t+e)-520*e-325*(g-w)-241*g+141*d+948*i-1211*v+141*p+h-129*L)(pc:0<=54*k+19*(2*t+e)-19*e-16*(g-w)-27*g+108*i-38*b-108*v+19*p+174*h1+19*S-12*L+27*h2)(ab:0<=19*k+37*(2*t+e)-26*e-17*(g-w)-15*g+58*i+1*b-84*v+11*d+11*p+126*h1+4*h2-10*L)(ad:0<=318*k+150*(2*t+e)-31*e-64*(g-w)-217*g+601*i-172*b-900*v+118*d+32*p+65*h1+100*h2-2*S+19*L)(aa:0<=14*k+20*(2*t+e)-18*e-27*(g-w)-7*g+120*i-99*b-41*v+2*d+p+232*h1+6*h2+L+20*(2*(2*t+e)-M))(q:(h1:ℚ)<=8+yDegree x/128+(x 18-x 19)/32)(r:h2<=0)(hi:(h:ℚ)<=2229*(8+yDegree x/128+(x 18-x 19)/32))(n:(p:ℚ)<=x 16-(x 17-x 19)/2-1)(s:(S:ℚ)=x 23)(o:(L:ℚ)=(x 18-x 19)/2)(hm:(M:ℚ)=x 9) : uAYo x:=by
  have l:=Int.cast_le (R:=ℚ).mpr l;have ha:=Int.cast_le (R:=ℚ).mpr pa;have y:=Int.cast_le (R:=ℚ).mpr pb
  push_cast at l ha y
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  .linear_combination ha + 201/2 * f.ik + 86 * f.ir - 85 * f.ie + 68 * f.iw - 169 * f.ig + l + 389 * f.ii - 13 * f.ib - 573 * f.iv + 78 * n + hi + 88 * s
  .linear_combination y + 341/2 * f.ik + 661 * f.ir - 520 * f.ie + 325 * f.iw - 566 * f.ig + 141 * l + 948 * f.ii - 1211 * f.iv + 141 * n + hi - 129 * o
  .have hc:=Int.cast_le (R:=ℚ).mpr pc
   have j:=Int.cast_le (R:=ℚ).mpr r
   push_cast at hc j
   linarith only[hc,j,q,n,s,o,f.ii,f.iv,f.ib,f.ik,f.ir,f.ie,f.iw,f.ig]
  .have m:=Int.cast_le (R:=ℚ).mpr ab
   have j:=Int.cast_le (R:=ℚ).mpr r
   push_cast at m j
   linarith only[m,l,j,q,n,s,o,f.ii,f.iv,f.ib,f.ik,f.ir,f.ie,f.iw,f.ig]
  .have m:=Int.cast_le (R:=ℚ).mpr ad
   have j:=Int.cast_le (R:=ℚ).mpr r
   push_cast at m j
   linarith only[m,l,j,q,n,s,o,f.ii,f.iv,f.ib,f.ik,f.ir,f.ie,f.iw,f.ig]
  .have m:=Int.cast_le (R:=ℚ).mpr aa
   have j:=Int.cast_le (R:=ℚ).mpr r
   push_cast at m j
   linarith only[m,l,j,q,n,o,hm,f.ii,f.iv,f.ib,f.ik,f.ir,f.ie,f.iw,f.ig]
lemma uCEH (f:Account x z i b v k t e w g a z0 c)(h:d<=0)(pay:404*(db:ℤ)+316*dp-632*dt<=157*k+159*(2*t+e)-2*e+69*(g-w)-298*g+88*i+157*d) :
  uAQp x db dp dt:=by
  have h:=Int.cast_le (R:=ℚ).mpr h;have pay:=Int.cast_le (R:=ℚ).mpr pay
  push_cast at h pay
  unfold uAQp;linarith only[f.ii,f.ik,f.ir,f.ie,f.iw,f.ig,h,pay]
end ProximityPrize.SubmissionBinaryLower.T60
