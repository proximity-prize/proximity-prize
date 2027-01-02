import ProximityPrize.SubmissionBinaryLower.AuxCaps70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def flw(x:ℕ→ℚ)(db a dt:ℚ):Prop:=
 27*db+16*a-32*dt<=9*(x 10/2)+7*nJ x-2*jH x-2*(kH x-x 14)-9*kH x+17*(x 4+x 5)-22*x 6+2*x 9 /\
 0<=11*(x 10/2)+9*nJ x-4*jH x-3*(kH x-x 14)-11*kH x+23*(x 4+x 5)-30*x 6+3*x 9
def flv(x:ℕ→ℚ)(db a dt:ℚ):Prop:=
 1676*db+985*a-24*dt<=522*(x 10/2)+463*nJ x-140*jH x-169*(kH x-x 14)-422*kH x+1219*(x 4+x 5)-1198*x 6+
  264*(x 16-(x 17-x 19)/2-1)+2229*(8+jH x/128+(x 18-x 19)/32) /\
 0<=7*(x 10/2)+14*nJ x-7*jH x-16*(kH x-x 14)-6*kH x+32*(x 4+x 5)+22*x 5-32*x 6+5*(x 16-(x 17-x 19)/2-1)+196*(8+jH x/128+(x 18-x 19)/32)+13*((x 18-x 19)/2)+6*db-4*a-10*dt+13*(2*nJ x-x 9)
def fmm(x:ℕ→ℚ):Prop:=
 0<=201*(x 10/2)+86*nJ x-85*jH x-68*(kH x-x 14)-101*kH x+(0)+389*(x 4+x 5)-13*x 5-573*x 6+78*(x 16-(x 17-x 19)/2-1)+(2229*(8+jH x/128+(x 18-x 19)/32))+88*x 23 /\
 0<=341*(x 10/2)+661*nJ x-520*jH x-325*(kH x-x 14)-241*kH x+141*(0)+948*(x 4+x 5)-1211*x 6+141*(x 16-(x 17-x 19)/2-1)+(2229*(8+jH x/128+(x 18-x 19)/32))-129*((x 18-x 19)/2) /\
 0<=54*(x 10/2)+19*nJ x-19*jH x-16*(kH x-x 14)-27*kH x+108*(x 4+x 5)-38*x 5-108*x 6+19*(x 16-(x 17-x 19)/2-1)+174*(8+jH x/128+(x 18-x 19)/32)+19*x 23-12*((x 18-x 19)/2) /\
 0<=19*(x 10/2)+37*nJ x-26*jH x-17*(kH x-x 14)-15*kH x+58*(x 4+x 5)+1*x 5-84*x 6+11*(x 16-(x 17-x 19)/2-1)+126*(8+jH x/128+(x 18-x 19)/32)-10*((x 18-x 19)/2) /\
 0<=318*(x 10/2)+150*nJ x-31*jH x-64*(kH x-x 14)-217*kH x+601*(x 4+x 5)-172*x 5-900*x 6+32*(x 16-(x 17-x 19)/2-1)+65*(8+jH x/128+(x 18-x 19)/32)-2*x 23+19*((x 18-x 19)/2) /\
 0<=25*(x 10/2)+18*nJ x-17*jH x-19*(kH x-x 14)-12*kH x+64*(x 4+x 5)-11*x 5-66*x 6+74*(8+jH x/128+(x 18-x 19)/32)-1*x 23+9*(2*nJ x-x 9) /\
 0<=85*(x 10/2)+84*nJ x-31*jH x-79*(kH x-x 14)-67*kH x+170*(x 4+x 5)-278*x 6+53*(x 16-(x 17-x 19)/2-1)+1116*(8+jH x/128+(x 18-x 19)/32)+60*(2*nJ x-x 9) /\
 0<=4*(x 10/2)+5*nJ x-5*jH x-3*(kH x-x 14)-2*kH x+64*(x 4+x 5)-18*x 6-44*x 5 /\
 0<=101*(x 10/2)+163*nJ x-148*jH x-203*(kH x-x 14)-53*kH x+207*(x 4+x 5)+200*x 5-211*x 6+15*(x 16-(x 17-x 19)/2-1)+1761*(8+jH x/128+(x 18-x 19)/32)+145*(2*nJ x-x 9)
def ecZ(x:ℕ→ℚ)(db a dt:ℚ):Prop:=
 404*db+316*a-632*dt<=157*(x 10/2)+159*nJ x-2*jH x+69*(kH x-x 14)-298*kH x+88*(x 4+x 5)
variable {x:ℕ→ℚ}{z:ℚ}{i b v k t e w g a z0 c d h p:ℤ}{db dp dt:ℕ}
lemma l1o(f:acW x z i b v k t e w g a z0 c)
 (j:d<=0)(pay:27*(db:ℤ)+16*dp-32*dt<=9*k+7*(2*t+e)-2*e-2*(g-w)-9*g+17*i-22*v+9*d+2*h)
 (m:(h:ℚ)<=x 9)
 (extra:0<=11*k+9*(2*t+e)-4*e-3*(g-w)-11*g+23*i-30*v+11*d+3*h)
 (l:(p:ℚ)=(x 18-x 19)/2):flw x db dp dt:=by
 have j:=Int.cast_le (R:=ℚ).mpr j
 have pay:=Int.cast_le (R:=ℚ).mpr pay
 have extra:=Int.cast_le (R:=ℚ).mpr extra
 push_cast at j pay extra
 constructor
 ·linarith only[f.ii,f.iv,f.ik,f.ir,f.ie,f.iw,f.ig,m,j,pay]
 ·linarith only[f.ii,f.ib,f.iv,f.ik,f.ir,f.ie,f.iw,f.ig,m,j,extra,l]
lemma lPC{h1 h2 L M:ℤ}(f:acW x z i b v k t e w g a z0 c)
 (j:d<=0)(pay:1676*(db:ℤ)+985*dp-24*dt<=522*k+463*(2*t+e)-140*e-169*(g-w)-422*g+1219*i-1198*v+322*d+264*p+h)
 (r:(h:ℚ)<=2229*(8+jH x/128+(x 18-x 19)/32))
 (q:(p:ℚ)<=x 16-(x 17-x 19)/2-1)
 (y:0<=7*k+14*(2*t+e)-7*e-16*(g-w)-6*g+32*i+22*b-32*v+7*d+5*p+196*h1+13*L+6*db-4*dp-10*dt+13*(2*(2*t+e)-M))
 (l:(h1:ℚ)<=8+jH x/128+(x 18-x 19)/32)(m:h2<=0)
 (s:(L:ℚ)=(x 18-x 19)/2)(u:(M:ℚ)=x 9):flv x db dp dt:=by
 have j:=Int.cast_le (R:=ℚ).mpr j
 have pay:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at j pay
 have n:=Int.cast_le (R:=ℚ).mpr y
 have o:=Int.cast_le (R:=ℚ).mpr m
 push_cast at n o
 constructor
 ·linarith only[f.ii,f.iv,f.ik,f.ir,f.ie,f.iw,f.ig,r,q,j,pay]
 ·linarith only[f.ii,f.ib,f.iv,f.ik,f.ir,f.ie,f.iw,f.ig,l,q,j,n,o,s,u]
lemma lOD{S L M h1 h2:ℤ}(f:acW x z i b v k t e w g a z0 c)
  (o:d<=0)
  (J:0<=201*k+86*(2*t+e)-85*e-68*(g-w)-101*g+d+389*i-13*b-573*v+78*p+h+88*S)
  (K:0<=341*k+661*(2*t+e)-520*e-325*(g-w)-241*g+141*d+948*i-1211*v+141*p+h-129*L)
  (N:0<=54*k+19*(2*t+e)-19*e-16*(g-w)-27*g+108*i-38*b-108*v+19*p+174*h1+19*S-12*L+27*h2)
  (y:0<=19*k+37*(2*t+e)-26*e-17*(g-w)-15*g+58*i+1*b-84*v+11*d+11*p+126*h1+4*h2-10*L)
  (B:0<=318*k+150*(2*t+e)-31*e-64*(g-w)-217*g+601*i-172*b-900*v+118*d+32*p+65*h1+100*h2-2*S+19*L)
  (u:0<=25*k+18*(2*t+e)-17*e-19*(g-w)-12*g+64*i-11*b-66*v+1*d+74*h1+12*h2-1*S+9*(2*(2*t+e)-M))
  (A:0<=85*k+84*(2*t+e)-31*e-79*(g-w)-67*g+170*i-278*v+53*d+53*p+1116*h1+16*h2+60*(2*(2*t+e)-M))
  (F81:0<=4*k+5*(2*t+e)-5*e-3*(g-w)-2*g+64*i-18*v+2*h2-44*b)
  (C:0<=101*k+163*(2*t+e)-148*e-203*(g-w)-53*g+207*i+200*b-211*v+15*d+15*p+1761*h1+43*h2+145*(2*(2*t+e)-M))
  (D:(M:ℚ)=x 9)(m:(h1:ℚ)<=8+jH x/128+(x 18-x 19)/32)(n:h2<=0)
  (I:(h:ℚ)<=2229*(8+jH x/128+(x 18-x 19)/32))
  (q:(p:ℚ)<=x 16-(x 17-x 19)/2-1)
  (s:(S:ℚ)=x 23)(r:(L:ℚ)=(x 18-x 19)/2):fmm x:=by
  have o:=Int.cast_le (R:=ℚ).mpr o
  have E:=Int.cast_le (R:=ℚ).mpr J
  have G:=Int.cast_le (R:=ℚ).mpr K
  push_cast at o E G
  refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linear_combination E+201/2*f.ik+86*f.ir-85*f.ie+68*f.iw-169*f.ig+o+389*f.ii-13*f.ib-573*f.iv+78*q+I+88*s
  ·linear_combination G+341/2*f.ik+661*f.ir-520*f.ie+325*f.iw-566*f.ig+141*o+948*f.ii-1211*f.iv+141*q+I-129*r
  ·have H:=Int.cast_le (R:=ℚ).mpr N
   have j:=Int.cast_le (R:=ℚ).mpr n
   push_cast at H j
   linarith only[H,j,m,q,s,r,f.ii,f.iv,f.ib,f.ik,f.ir,f.ie,f.iw,f.ig]
  ·have l:=Int.cast_le (R:=ℚ).mpr y
   have j:=Int.cast_le (R:=ℚ).mpr n
   push_cast at l j
   linarith only[l,o,j,m,q,s,r,f.ii,f.iv,f.ib,f.ik,f.ir,f.ie,f.iw,f.ig]
  ·have l:=Int.cast_le (R:=ℚ).mpr B
   have j:=Int.cast_le (R:=ℚ).mpr n
   push_cast at l j
   linarith only[l,o,j,m,q,s,r,f.ii,f.iv,f.ib,f.ik,f.ir,f.ie,f.iw,f.ig]
  ·have l:=Int.cast_le (R:=ℚ).mpr u
   have j:=Int.cast_le (R:=ℚ).mpr n
   push_cast at l j
   linarith only[l,o,j,m,q,s,r,D,f.ii,f.iv,f.ib,f.ik,f.ir,f.ie,f.iw,f.ig]
  ·have l:=Int.cast_le (R:=ℚ).mpr A
   have j:=Int.cast_le (R:=ℚ).mpr n
   push_cast at l j
   linarith only[l,o,j,m,q,s,r,D,f.ii,f.iv,f.ib,f.ik,f.ir,f.ie,f.iw,f.ig]
  ·have l:=Int.cast_le (R:=ℚ).mpr F81
   have j:=Int.cast_le (R:=ℚ).mpr n
   push_cast at l j
   linarith only[l,j,f.ii,f.iv,f.ib,f.ik,f.ir,f.ie,f.iw,f.ig]
  ·have l:=Int.cast_le (R:=ℚ).mpr C
   have j:=Int.cast_le (R:=ℚ).mpr n
   push_cast at l j
   linarith only[l,o,j,m,q,s,r,D,f.ii,f.iv,f.ib,f.ik,f.ir,f.ie,f.iw,f.ig]
lemma lPH(f:acW x z i b v k t e w g a z0 c)
 (h:d<=0)(pay:404*(db:ℤ)+316*dp-632*dt<=157*k+159*(2*t+e)-2*e+69*(g-w)-298*g+88*i+157*d):
 ecZ x db dp dt:=by
 have h:=Int.cast_le (R:=ℚ).mpr h
 have pay:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h pay
 unfold ecZ
 linarith only[f.ii,f.ik,f.ir,f.ie,f.iw,f.ig,h,pay]
