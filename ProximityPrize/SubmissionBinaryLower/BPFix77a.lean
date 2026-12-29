import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BetaTapeOne70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def bxHzero0 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) : Prop:=
  ((0<= x0/\0<=-x0+1))/\
  ((0<= a-x0))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= a))/\
  ((0<= i))/\
  ((0<= m))/\
  ((0<=-2*x1+τ/\0<=2*x1-τ))/\
  ((0<=-2*x2+ρ/\0<=2*x2-ρ+1))/\
  ((0<= H+1))/\
  ((0<=8*a+20*ρ-8*τ+12))/\
  ((0<= xC))/\
  ((0<= xC-τ+2))/\
  ((0<= y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<= y-1))/\
  ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ+13))/\
  ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16))/\
  ((0<= a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ+1))/\
  ((0<= a-2*x3+y+ρ-2*τ+φ))/\
  ((0<= φ+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+y+ρ-2*τ)\/(0<=-a+2*x3-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+y+ρ-2*τ)\/(0<= a+y+ρ-2*τ+φ+1)\/(0<= a-t+y+ρ-2*τ+2*φ+2))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= τ))/\
  ((0<=-τ+3)\/(0<= τ-5)\/(0<= xC-τ))/\
  ((0<=-τ+7)\/(0<= τ-9)\/(0<= xC-τ))/\
  ((0<= a-x0-2*x5/\0<=-a+x0+2*x5))/\
  ((0<=-2*x2+ρ/\0<=2*x2-ρ+1))/\
  ((0<= a-2*x5/\0<=-a+2*x5+1))
theorem bxFzero0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
  bxHzero0 H a i m t (a%2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f4: 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5: 0<= a-(a%2):=by clear * - ha;omega
 have f6: 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear * - tt0;omega
 have f7: 0<= a:=by clear * - ha;omega
 have f9: 0<= i:=by clear * - hn;omega
 have f10: 0<= m:=by clear * - mn;omega
 have f11: 0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear * - dv;omega
 have f12: 0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have f13: 0<= H+1:=by clear * - mh;omega
 have f14: 0<=(8*a+20*ρ-8*τ)+12:=by clear * - d;omega
 have f15: 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16: 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19: 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20: 0<=-τ/\0<=-y\/0<=τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f22: 0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear * - pol;omega
 have f23: 0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear * - pol;omega
 have f25: 0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f27: 0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;omega
 have f28: 0<=φ+1:=by clear * - floor0;omega
 have f37: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f40: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f111: 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112: 0<=τ:=by exact s.ht
 have f104: 0<=3-τ\/0<=τ-5\/0<=(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108: 0<=7-τ\/0<=τ-9\/0<=(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g3 : 0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear * -;omega
 have g6 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 unfold bxHzero0
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear * - f4;omega
 .clear * - f5;omega
 .clear * - f6;omega
 .clear * - f7;omega
 .clear * - f9;omega
 .clear * - f10;omega
 .clear * - f11;omega
 .clear * - f12;omega
 .clear * - f13;omega
 .clear * - f14;omega
 .clear * - f15;omega
 .clear * - f16;omega
 .clear * - f19;omega
 .clear * - f20;omega
 .clear * - f22;omega
 .clear * - f23;omega
 .clear * - f25;omega
 .clear * - f27;omega
 .clear * - f28;omega
 .clear * - f37;omega
 .clear * - f40;omega
 .clear * - f111;omega
 .clear * - f112;omega
 .clear * - f104;omega
 .clear * - f108;omega
 .clear * - g1;omega
 .clear * - g3;omega
 .clear * - g6;omega
def bxHzero1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) : Prop:=
  ((0<=-a+x0+2*x1/\0<= a-x0-2*x1))/\
  ((0<= x0/\0<=-x0+1))/\
  ((0<= a-x0))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= a))/\
  ((0<= τ))/\
  ((0<= i))/\
  ((0<= m))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<= H+1))/\
  ((0<=8*a+20*ρ-8*τ+8))/\
  ((0<= xC))/\
  ((0<= xC-τ+2))/\
  ((0<=-τ+3)\/(0<= τ-5)\/(0<= xC-τ))/\
  ((0<= y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<= y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0<=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15))/\
  ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
  ((0<=7*a+20*ρ-8*τ+11)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
  ((0<=8*a+20*ρ-8*τ+7)\/(0<= H-a-1/\0<= τ-1))/\
  ((0<=8*a+20*ρ-8*τ+3)\/(0<=-8*a-20*ρ+8*τ-5)\/(0<= τ-1)\/(0<=-τ-1)\/(0<= a-8)\/(0<=-a+6)\/(0<= H-5))/\
  ((0<= a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ+1))/\
  ((0<= t-2*x5/\0<=-t+2*x5+1))/\
  ((0<= a-2*x4+y+ρ-2*τ+φ))/\
  ((0<= φ+1))/\
  ((0<= a+t-2*x6+y+ρ-2*τ/\0<=-a-t+2*x6-y-ρ+2*τ+1))/\
  ((0<= t+x6-2*x7/\0<=-t-x6+2*x7+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+y+ρ-2*τ)\/(0<=-a+2*x4-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+t+y+ρ-2*τ)\/(0<=-a-t+2*x6-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+y+ρ-2*τ+φ)\/(0<= a+4*y+4*ρ-8*τ+4*φ+4)\/(0<= y-8*τ+4*φ+4)\/(0<=2*a-t+3*y+2*ρ-8*τ+2*φ+2)\/(0<= a-t+2*y+ρ-6*τ+2*φ+2)\/(0<=2*a-t+2*y+2*ρ-4*τ+2*φ+2)\/(0<= a-t+y+ρ-2*τ+2*φ+2))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+y+ρ-2*τ)\/(0<= a+y+ρ-2*τ+φ+1)\/(0<= a-t+y+ρ-2*τ+2*φ+2))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<=-τ+7)\/(0<= τ-9)\/(0<= xC-τ))/\
  ((0<=2*x2-τ/\0<=-2*x2+τ))/\
  ((0<=4*x8-xC/\0<=-4*x8+xC))/\
  ((0<= a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<= a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<= t-2*x5/\0<=-t+2*x5+1))/\
  ((0<= a+t-2*x6+y+ρ-2*τ/\0<=-a-t+2*x6-y-ρ+2*τ+1))/\
  ((0<= t+x6-2*x7/\0<=-t-x6+2*x7+1))/\
  ((0<=-4*x8+τ/\0<=4*x8-τ+3))
theorem bxFzero1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
  bxHzero1 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (((a+y+ρ-2*τ+t)/2+t)/2) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f3: 0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4: 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5: 0<= a-(a%2):=by clear * - ha;omega
 have f6: 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear * - tt0;omega
 have f7: 0<= a:=by clear * - ha;omega
 have f8: 0<=τ:=by clear * - ht;omega
 have f9: 0<= i:=by clear * - hn;omega
 have f10: 0<= m:=by clear * - mn;omega
 have f11: 0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear * - dv;omega
 have f12: 0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have f13: 0<= H+1:=by clear * - mh;omega
 have f14: 0<=(8*a+20*ρ-8*τ)+8:=by clear * - d;omega
 have f15: 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16: 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17: 0<=3-τ\/0<=τ-5\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19: 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20: 0<=-τ/\0<=-y\/0<=τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21: 0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear * - hp;omega
 have f23: 0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear * - pol;omega
 have f24: 0<=(8*a+20*ρ-8*τ)-a+11\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear * - pol;omega
 have f26: 0<=(8*a+20*ρ-8*τ)+7\/0<= H-a-1/\0<=τ-1:=by clear * - d pos;omega
 have f27: 0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<=τ-(1)\/0<=(-1)-τ\/0<= a-(8)\/0<=(6)-a\/0<= H-5:=by clear * - first;omega
 have f31: 0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f32: 0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have f33: 0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;omega
 have f34: 0<=φ+1:=by clear * - floor0;omega
 have f35: 0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f38: 0<=(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have f43: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f44: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f45: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f46: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f111: 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f108: 0<=7-τ\/0<=τ-9\/0<=(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have gdv : τ = 2*(τ/2):=by clear * - dv;omega
 have gC : (ucQ76 2 τ) = 4*(τ/4):=by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g2 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 have g3 : 0<= τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=by clear * -;omega
 have g4 : 0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear * -;omega
 have g6 : 0<= t-2*(t/2)/\0<=1-(t-2*(t/2)):=by clear * -;omega
 have g7 : 0<=(a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ+t)-2*((a+y+ρ-2*τ+t)/2)):=by clear * -;omega
 have g8 : 0<=((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)):=by clear * -;omega
 have g9 : 0<= τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=by clear * -;omega
 unfold bxHzero1
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear * - f3;omega
 .clear * - f4;omega
 .clear * - f5;omega
 .clear * - f6;omega
 .clear * - f7;omega
 .clear * - f8;omega
 .clear * - f9;omega
 .clear * - f10;omega
 .clear * - f11;omega
 .clear * - f12;omega
 .clear * - f13;omega
 .clear * - f14;omega
 .clear * - f15;omega
 .clear * - f16;omega
 .clear * - f17;omega
 .clear * - f19;omega
 .clear * - f20;omega
 .clear * - f21;omega
 .clear * - f23;omega
 .clear * - f24;omega
 .clear * - f26;omega
 .clear * - f27;omega
 .clear * - f31;omega
 .clear * - f32;omega
 .clear * - f33;omega
 .clear * - f34;omega
 .clear * - f35;omega
 .clear * - f38;omega
 .clear * - f43;omega
 .clear * - f44;omega
 .clear * - f45;omega
 .clear * - f46;omega
 .clear * - f111;omega
 .clear * - f108;omega
 .clear * - gdv;omega
 .clear * - gC;omega
 .clear * - g1;omega
 .clear * - g2;omega
 .clear * - g3;omega
 .clear * - g4;omega
 .clear * - g6;omega
 .clear * - g7;omega
 .clear * - g8;omega
 .clear * - g9;omega
def bxHzero2 (H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ:ℤ) : Prop:=
  ((0<=-a+x0+2*x1/\0<= a-x0-2*x1))/\
  ((0<= x0/\0<=-x0+1))/\
  ((0<= a-x0))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= a))/\
  ((0<= τ))/\
  ((0<= i))/\
  ((0<= m))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ))/\
  ((0<= H))/\
  ((0<=8*a+20*ρ-8*τ))/\
  ((0<= xC))/\
  ((0<= xC-τ+2))/\
  ((0<= y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<= y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0<=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5))/\
  ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ))/\
  ((0<=-a/\0<=-xA)\/(0<= a-1/\0<= xA-1/\0<=-xA+1))/\
  ((0<=-xA+1))/\
  ((0<= a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ+1))/\
  ((0<= a-2*x3+y+ρ-2*τ+φ))/\
  ((0<= φ+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+y+ρ-2*τ)\/(0<=-a+2*x3-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+y+ρ-2*τ+φ)\/(0<= a+4*y+4*ρ-8*τ+4*φ+4)\/(0<= y-8*τ+4*φ+4)\/(0<=2*a-t+3*y+2*ρ-8*τ+2*φ+2)\/(0<= a-t+2*y+ρ-6*τ+2*φ+2)\/(0<=2*a-t+2*y+2*ρ-4*τ+2*φ+2)\/(0<= a-t+y+ρ-2*τ+2*φ+2))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+y+ρ-2*τ)\/(0<= a+y+ρ-2*τ+φ+1)\/(0<= a-t+y+ρ-2*τ+2*φ+2))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<=-τ+3)\/(0<= τ-5)\/(0<= xC-τ))/\
  ((0<= a-2*x1/\0<=-a+2*x1+1))
theorem bxFzero2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
  bxHzero2 H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (if (1:ℤ)<= a then (1:ℤ) else 0) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f3: 0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4: 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5: 0<= a-(a%2):=by clear * - ha;omega
 have f6: 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear * - tt0;omega
 have f7: 0<= a:=by clear * - ha;omega
 have f8: 0<=τ:=by clear * - ht;omega
 have f9: 0<= i:=by clear * - hn;omega
 have f10: 0<= m:=by clear * - mn;omega
 have f11: 0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear * - dv;omega
 have f13: 0<= H:=by clear * - mh;omega
 have f14: 0<=(8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15: 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16: 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19: 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20: 0<=-τ/\0<=-y\/0<=τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21: 0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear * - hp;omega
 have f22: 0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=by clear * - pol;omega
 have f26: 0<=-a/\0<=-(if (1:ℤ)<= a then (1:ℤ) else 0)\/0<= a-1/\0<=(if (1:ℤ)<= a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<= a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f27: 0<=1-(if (1:ℤ)<= a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f35: 0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f37: 0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;omega
 have f38: 0<=φ+1:=by clear * - floor0;omega
 have f47: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f49: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f50: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f111: 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f104: 0<=3-τ\/0<=τ-5\/0<=(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have g2 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 unfold bxHzero2
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear * - f3;omega
 .clear * - f4;omega
 .clear * - f5;omega
 .clear * - f6;omega
 .clear * - f7;omega
 .clear * - f8;omega
 .clear * - f9;omega
 .clear * - f10;omega
 .clear * - f11;omega
 .clear * - f13;omega
 .clear * - f14;omega
 .clear * - f15;omega
 .clear * - f16;omega
 .clear * - f19;omega
 .clear * - f20;omega
 .clear * - f21;omega
 .clear * - f22;omega
 .clear * - f26;omega
 .clear * - f27;omega
 .clear * - f35;omega
 .clear * - f37;omega
 .clear * - f38;omega
 .clear * - f47;omega
 .clear * - f49;omega
 .clear * - f50;omega
 .clear * - f111;omega
 .clear * - f104;omega
 .clear * - g2;omega
def bxHzero3 (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) : Prop:=
  ((0<= x0/\0<=-x0+1))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= i))/\
  ((0<= m))/\
  ((0<=-2*x1+τ/\0<=2*x1-τ))/\
  ((0<= H))/\
  ((0<=8*a+20*ρ-8*τ-16))/\
  ((0<= xC))/\
  ((0<= xC-τ+2))/\
  ((0<= y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<= y-1))/\
  ((0<= a-1/\0<=-a+1))/\
  ((0<= a-2*x2+y+ρ-2*τ+φ))/\
  ((0<= φ+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+y+ρ-2*τ)\/(0<=-a+2*x2-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+y+ρ-2*τ+φ)\/(0<= a+4*y+4*ρ-8*τ+4*φ+4)\/(0<= y-8*τ+4*φ+4)\/(0<=2*a-t+3*y+2*ρ-8*τ+2*φ+2)\/(0<= a-t+2*y+ρ-6*τ+2*φ+2)\/(0<=2*a-t+2*y+2*ρ-4*τ+2*φ+2)\/(0<= a-t+y+ρ-2*τ+2*φ+2))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= τ))/\
  ((0<= a-2*x2+y+ρ-2*τ))/\
  ((0<=-τ+3)\/(0<= τ-5)\/(0<= xC-τ))/\
  ((0<= a-x0-2*x4/\0<=-a+x0+2*x4))/\
  ((0<= a-2*x2+y+ρ-2*τ/\0<=-a+2*x2-y-ρ+2*τ+1))/\
  ((0<= a-2*x4/\0<=-a+2*x4+1))
theorem bxFzero3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
  bxHzero3 H a i m t (a%2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f4: 0<=(a%2)/\0<=1-(a%2):=by omega
 have f6: 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear * - tt0;omega
 have f9: 0<= i:=by clear * - hn;omega
 have f10: 0<= m:=by clear * - mn;omega
 have f11: 0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear * - dv;omega
 have f13: 0<= H:=by clear * - mh;omega
 have f14: 0<=(8*a+20*ρ-8*τ)-16:=by clear * - d;omega
 have f15: 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16: 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19: 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20: 0<=-τ/\0<=-y\/0<=τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f22: 0<= a-1/\0<=-(a-1):=by clear * - sim;omega
 have f26: 0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;omega
 have f27: 0<=φ+1:=by clear * - floor0;omega
 have f36: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f38: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=φ+(a+y+ρ-2*τ)\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1\/0<=4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)\/0<=2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=2*φ+2*(a+y+ρ-2*τ)+2-t\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f111: 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112: 0<=τ:=by exact s.ht
 have f118: 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by omega
 have f104: 0<=3-τ\/0<=τ-5\/0<=(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g3 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear * -;omega
 have g5 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 unfold bxHzero3
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear * - f4;omega
 .clear * - f6;omega
 .clear * - f9;omega
 .clear * - f10;omega
 .clear * - f11;omega
 .clear * - f13;omega
 .clear * - f14;omega
 .clear * - f15;omega
 .clear * - f16;omega
 .clear * - f19;omega
 .clear * - f20;omega
 .clear * - f22;omega
 .clear * - f26;omega
 .clear * - f27;omega
 .clear * - f36;omega
 .clear * - f38;omega
 .clear * - f111;omega
 .clear * - f112;omega
 .clear * - f118;omega
 .clear * - f104;omega
 .clear * - g1;omega
 .clear * - g3;omega
 .clear * - g5;omega
def bxHzero4 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) : Prop:=
  ((0<=-a+x0+2*x1/\0<= a-x0-2*x1))/\
  ((0<= x0/\0<=-x0+1))/\
  ((0<= a-x0))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= a))/\
  ((0<= τ))/\
  ((0<= i))/\
  ((0<= m))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<= H))/\
  ((0<=8*a+20*ρ-8*τ))/\
  ((0<= xC))/\
  ((0<= xC-τ+2))/\
  ((0<= y/\0<=-y+1))/\
  ((0<=-τ)\/(0<=-y))/\
  ((0<=8*a+20*ρ-8*τ-1)\/(0<= τ-1)\/(0<=-a))/\
  ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0<=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ))/\
  ((0<= a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ+1))/\
  ((0<= a-2*x4+y+ρ-2*τ+φ))/\
  ((0<= φ+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+y+ρ-2*τ)\/(0<=-a+2*x4-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+y+ρ-2*τ)\/(0<= a+y+ρ-2*τ+φ+1)\/(0<= a-t+y+ρ-2*τ+2*φ+2))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<=-τ+3)\/(0<= τ-5)\/(0<= xC-τ))/\
  ((0<=-τ+7)\/(0<= τ-9)\/(0<= xC-τ))/\
  ((0<=2*x2-τ/\0<=-2*x2+τ))/\
  ((0<=4*x5-xC/\0<=-4*x5+xC))/\
  ((0<= a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<= a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<=-4*x5+τ/\0<=4*x5-τ+3))
theorem bxFzero4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
  bxHzero4 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f3: 0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4: 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5: 0<= a-(a%2):=by clear * - ha;omega
 have f6: 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear * - tt0;omega
 have f7: 0<= a:=by clear * - ha;omega
 have f8: 0<=τ:=by clear * - ht;omega
 have f9: 0<= i:=by clear * - hn;omega
 have f10: 0<= m:=by clear * - mn;omega
 have f11: 0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear * - dv;omega
 have f12: 0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have f13: 0<= H:=by clear * - mh;omega
 have f14: 0<=(8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15: 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16: 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19: 0<= y/\0<=1-y:=by clear * - yl yh;omega
 have f20: 0<=-τ\/0<=-y:=by clear * - yu;omega
 have f30: 0<=(8*a+20*ρ-8*τ)-1\/0<=τ-1\/0<=-a:=by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f31: 0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear * - ext0;omega
 have f33: 0<=((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f35: 0<=φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;omega
 have f36: 0<=φ+1:=by clear * - floor0;omega
 have f45: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f48: 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=φ+(a+y+ρ-2*τ)+1\/0<=2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f111: 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f104: 0<=3-τ\/0<=τ-5\/0<=(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have f108: 0<=7-τ\/0<=τ-9\/0<=(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have gdv : τ = 2*(τ/2):=by clear * - dv;omega
 have gC : (ucQ76 2 τ) = 4*(τ/4):=by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g2 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 have g4 : 0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear * -;omega
 have g6 : 0<= τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=by clear * -;omega
 unfold bxHzero4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear * - f3;omega
 .clear * - f4;omega
 .clear * - f5;omega
 .clear * - f6;omega
 .clear * - f7;omega
 .clear * - f8;omega
 .clear * - f9;omega
 .clear * - f10;omega
 .clear * - f11;omega
 .clear * - f12;omega
 .clear * - f13;omega
 .clear * - f14;omega
 .clear * - f15;omega
 .clear * - f16;omega
 .clear * - f19;omega
 .clear * - f20;omega
 .clear * - f30;omega
 .clear * - f31;omega
 .clear * - f33;omega
 .clear * - f35;omega
 .clear * - f36;omega
 .clear * - f45;omega
 .clear * - f48;omega
 .clear * - f111;omega
 .clear * - f104;omega
 .clear * - f108;omega
 .clear * - gdv;omega
 .clear * - gC;omega
 .clear * - g1;omega
 .clear * - g2;omega
 .clear * - g4;omega
 .clear * - g6;omega
def bxRzero0 : Rate:=⟨5516103,2257692,393693,100359,107903,38338,426875⟩
theorem bxLzero1k0 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bxHzero0 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=1168536*H+2831464*a+107903*i+426875*m-100359*x0+973956*xC+232186*y+7078660*ρ-4199997*τ+841956*φ+5516103:=by
 obtain ⟨⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f22,f23,⟨f25,f25_1⟩,f27,f28,f37,f40,⟨_,f111_1⟩,_,f104,f108,⟨g1,_⟩,_,⟨g6,g6_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1168536*H-2831464*a-107903*i-426875*m+100359*x0-973956*xC-232186*y-7078660*ρ+4199997*τ-841956*φ-5516104:=by clear * - bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x2 0<;>[(cases bpT x3 0<;>[linarith;(rcases f22 with f22|f22<;>[linarith;(cases bpT a 3<;>[(cases bpT x5 1<;>[linarith;(cases bpT t 1<;>linarith)]);(cases bpT x2 (-1)<;>[linarith;(cases bpT ρ (-1)<;>linarith)])])])]);linarith]);(rcases f23 with f23|f23|f23<;>[linarith;(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f40 with f40|f40|f40|f40|f40|f40|f40|f40|f40<;>linarith)]);(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f40 with f40|f40|f40|f40|f40|f40|f40|f40|f40<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x3 (-1)<;>[(cases bpT ρ 1<;>linarith);(cases bpT τ 2<;>[(cases bpT x1 1<;>linarith);(cases bpT t 1<;>[linarith;(cases bpT H 0<;>[linarith;(cases bpT a 2<;>linarith)])])])]);(cases bpT x3 (-1)<;>[(cases bpT ρ 1<;>[linarith;(rcases f104 with f104|f104|f104<;>[linarith;(cases bpT x1 3<;>[linarith;(cases bpT x3 (-4)<;>[(cases bpT xC 5<;>[linarith;(cases bpT x1 4<;>[linarith;(rcases f108 with f108|f108|f108<;>[linarith;(cases bpT x1 5<;>linarith);linarith])])]);linarith])]);linarith])]);(cases bpT τ 2<;>[(cases bpT x1 1<;>linarith);(cases bpT t 1<;>[linarith;(cases bpT φ 1<;>[linarith;(cases bpT H 0<;>[linarith;(cases bpT a 2<;>linarith)])])])])])])])])]
theorem bxSzero1k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0<=353933*((8*a+20*ρ-8*τ))+1168536*(H)+232186*(y)-1368533*(τ)+973956*(ucQ76 2 τ)+841956*(φ)+107903*(i)+426875*(m)-100359*((a%2))+5516103:=by
 have hL:=bxLzero1k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFzero0 s dv info lev)
 linarith only[hL]
theorem bxLzero1k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bxHzero1 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0<=1168536*H+2831464*a+107903*i+426875*m-100359*x0+973956*xC+232186*y+7078660*ρ-4199997*τ+841956*φ+2257692:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f19,f19_1⟩,f20,f21,f23,f24,f26,f27,⟨f31,f31_1⟩,⟨f32,f32_1⟩,f33,f34,⟨f35,f35_1⟩,⟨f38,f38_1⟩,f43,f44,f45,f46,⟨f111,_⟩,f108,⟨gdv,_⟩,⟨gC,gC_1⟩,⟨g1,g1_1⟩,⟨g2,g2_1⟩,⟨g3,_⟩,⟨g4,g4_1⟩,⟨_,g6_1⟩,⟨g7,_⟩,⟨g8,_⟩,⟨g9,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1168536*H-2831464*a-107903*i-426875*m+100359*x0-973956*xC-232186*y-7078660*ρ+4199997*τ-841956*φ-2257693:=by clear * - bad0;omega
 rcases f26 with f26|⟨f26,f26_1⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x3 0<;>[(cases bpT a 2<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x5 1<;>[(cases bpT ρ (-1)<;>[linarith;(cases bpT t 1<;>linarith)]);(rcases f24 with f24|f24<;>[(cases bpT x7 2<;>[linarith;(cases bpT x3 (-1)<;>[(rcases f27 with f27|f27|f27|f27|f27|f27|f27<;>[(cases bpT x4 2<;>[linarith;(cases bpT a 9<;>[(cases bpT x1 4<;>[linarith;(cases bpT t 4<;>linarith)]);(cases bpT x5 2<;>[linarith;(cases bpT x7 4<;>[linarith;(cases bpT x3 (-2)<;>[linarith;(cases bpT ρ (-3)<;>[(cases bpT x1 5<;>linarith);linarith])])])])])]);linarith;linarith;linarith;(cases bpT x1 4<;>[linarith;(cases bpT t 4<;>[linarith;(cases bpT x7 4<;>[linarith;(cases bpT x3 (-2)<;>[linarith;(cases bpT ρ (-3)<;>[(cases bpT x1 5<;>linarith);linarith])])])])]);linarith;linarith]);(cases bpT x1 2<;>[linarith;(cases bpT x4 1<;>[linarith;(cases bpT x0 1<;>[(cases bpT H 0<;>[linarith;(cases bpT a 5<;>[(cases bpT ρ (-1)<;>linarith);linarith])]);linarith])])])])]);linarith])])])]);linarith]);(rcases f23 with f23|f23|f23<;>[linarith;(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f21 with f21|f21|f21|f21<;>[linarith;(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x4 0<;>[linarith;(cases bpT x5 1<;>[(cases bpT x1 1<;>linarith);linarith])]);(cases bpT x2 1<;>linarith);linarith;linarith;linarith;(cases bpT x4 0<;>[linarith;(cases bpT x5 1<;>[(cases bpT x1 1<;>linarith);linarith])]);(cases bpT x4 0<;>[linarith;(cases bpT x5 1<;>[(cases bpT x1 1<;>linarith);linarith])])]);linarith;linarith]);(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x6 0<;>[linarith;(cases bpT x5 1<;>[(cases bpT x7 1<;>[(cases bpT x4 0<;>[linarith;(cases bpT x1 1<;>linarith)]);linarith]);(rcases f17 with f17|f17|f17<;>[(rcases f21 with f21|f21|f21|f21<;>[linarith;(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>linarith);linarith;linarith]);(rcases f21 with f21|f21|f21|f21<;>linarith);linarith])])]);(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT x7 1<;>[linarith;(cases bpT x6 1<;>linarith)]);linarith;linarith]);(cases bpT x4 0<;>[(cases bpT x3 1<;>[(cases bpT x0 1<;>[(cases bpT a 1<;>[(cases bpT x7 0<;>[(cases bpT ρ 1<;>linarith);linarith]);(cases bpT x1 1<;>[linarith;(cases bpT x5 1<;>[(cases bpT x6 0<;>linarith);linarith])])]);(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)])])]);linarith]);(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT x7 1<;>[linarith;(cases bpT x5 1<;>linarith)]);linarith;linarith])]);(cases bpT x3 1<;>[(cases bpT ρ 1<;>[(cases bpT x5 1<;>[(cases bpT x1 1<;>[linarith;(cases bpT x7 1<;>linarith)]);(rcases f21 with f21|f21|f21|f21<;>linarith)]);(cases bpT x4 (-1)<;>[(rcases f17 with f17|f17|f17<;>linarith);linarith])]);(cases bpT x2 3<;>[linarith;(cases bpT ρ 3<;>linarith)])])])])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>linarith)]);(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>linarith);(cases bpT x4 0<;>[(cases bpT x6 0<;>[linarith;(cases bpT xC 1<;>[linarith;(cases bpT τ 3<;>[linarith;(cases bpT x2 2<;>linarith)])])]);(cases bpT x2 1<;>linarith)]);(cases bpT x4 0<;>[(cases bpT x6 0<;>[linarith;(cases bpT xC 1<;>[linarith;(cases bpT τ 3<;>[linarith;(cases bpT x2 2<;>linarith)])])]);(cases bpT x2 1<;>linarith)])]);(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>linarith);(cases bpT φ 2<;>[(cases bpT x0 1<;>[(cases bpT τ 2<;>[(cases bpT x2 1<;>linarith);(cases bpT x1 1<;>[linarith;(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x4 0<;>linarith);linarith;linarith;linarith;linarith;(cases bpT x4 0<;>linarith);(cases bpT x4 0<;>[(cases bpT x7 1<;>[(cases bpT xC 1<;>[linarith;(cases bpT τ 3<;>linarith)]);(cases bpT xC 1<;>[linarith;(cases bpT τ 3<;>linarith)])]);linarith])])])]);(cases bpT x6 0<;>[linarith;(cases bpT x4 0<;>[(cases bpT xC 1<;>[linarith;(cases bpT τ 3<;>linarith)]);(cases bpT x2 1<;>linarith)])])]);(cases bpT x4 (-1)<;>[(cases bpT x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)]);(cases bpT x0 1<;>[(cases bpT ρ 1<;>[(cases bpT x5 1<;>[(cases bpT x1 1<;>linarith);(cases bpT x7 1<;>[linarith;(cases bpT xC 1<;>[(cases bpT ρ 0<;>linarith);linarith])])]);linarith]);(cases bpT x6 0<;>[linarith;(cases bpT t 2<;>[(cases bpT x4 0<;>linarith);(cases bpT xC 1<;>[(cases bpT x1 1<;>linarith);linarith])])])])])]);(cases bpT ρ 1<;>[(cases bpT x6 0<;>[linarith;(cases bpT x4 0<;>[(cases bpT xC 1<;>[linarith;(cases bpT τ 3<;>[linarith;(cases bpT x2 2<;>linarith)])]);(cases bpT x2 1<;>linarith)])]);(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);(cases bpT x2 3<;>[linarith;(cases bpT φ 4<;>[linarith;(cases bpT x2 4<;>[(cases bpT x4 (-4)<;>[linarith;(cases bpT t 1<;>[linarith;(cases bpT x5 1<;>[(cases bpT x6 (-3)<;>linarith);(cases bpT x1 1<;>linarith)])])]);(rcases f108 with f108|f108|f108<;>[linarith;(cases bpT x2 5<;>[linarith;(cases bpT x6 (-7)<;>[(cases bpT x7 (-4)<;>[(cases bpT x8 3<;>[linarith;(cases bpT x3 3<;>[(cases bpT x4 (-10)<;>linarith);linarith])]);(cases bpT xC 9<;>[linarith;(cases bpT x2 6<;>[linarith;(cases bpT x8 3<;>linarith)])])]);(cases bpT x4 (-7)<;>linarith)])]);(cases bpT x7 (-3)<;>[linarith;(cases bpT x3 2<;>[(cases bpT x0 1<;>[(cases bpT ρ 3<;>linarith);linarith]);linarith])])])])])]);(cases bpT x3 1<;>[(cases bpT x4 (-2)<;>[linarith;(cases bpT x2 2<;>linarith)]);(cases bpT x8 2<;>[linarith;(cases bpT x7 (-3)<;>[linarith;(cases bpT x0 1<;>[(cases bpT ρ 3<;>linarith);linarith])])])])])])])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>linarith)]);(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x5 1<;>[(cases bpT ρ 1<;>[(cases bpT x2 1<;>linarith);linarith]);linarith]);(cases bpT x5 1<;>[(cases bpT ρ 1<;>[(cases bpT x2 1<;>linarith);(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x2 3<;>[linarith;(cases bpT x4 (-4)<;>linarith)]);linarith])]);linarith])])])])])]
theorem bxSzero1k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0<=353933*((8*a+20*ρ-8*τ))+1168536*(H)+232186*(y)-1368533*(τ)+973956*(ucQ76 2 τ)+841956*(φ)+107903*(i)+426875*(m)-100359*((a%2))+2257692:=by
 have hL:=bxLzero1k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFzero1 s dv info lev)
 linarith only[hL]
theorem bxLzero1k2 (H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ:ℤ) (hh:bxHzero2 H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ) :
 0<=1168536*H+2831464*a+107903*i+426875*m-100359*x0-38338*xA+973956*xC+232186*y+7078660*ρ-4199997*τ+841956*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,_,f9,f10,_,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,⟨f35,f35_1⟩,f37,f38,f47,_,f50,⟨_,f111_1⟩,f104,⟨_,g2_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1168536*H-2831464*a-107903*i-426875*m+100359*x0+38338*xA-973956*xC-232186*y-7078660*ρ+4199997*τ-841956*φ-1:=by clear * - bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT x3 0<;>linarith);(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT ρ 0<;>linarith)])])])]);(rcases f21 with f21|f21|f21|f21<;>[linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f50 with f50|f50|f50|f50|f50|f50|f50|f50|f50<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT ρ 1<;>[linarith;(cases bpT t 1<;>linarith)]);(cases bpT t 1<;>[linarith;(cases bpT φ 1<;>[(cases bpT x3 0<;>linarith);(cases bpT x3 (-1)<;>[(rcases f104 with f104|f104|f104<;>linarith);(cases bpT ρ 1<;>linarith)])])])])]);(rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f50 with f50|f50|f50|f50|f50|f50|f50|f50|f50<;>linarith)])]);linarith;linarith])]
theorem bxSzero1k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0<=353933*((8*a+20*ρ-8*τ))+1168536*(H)+232186*(y)-1368533*(τ)+973956*(ucQ76 2 τ)+841956*(φ)+107903*(i)+426875*(m)-100359*((a%2))-38338*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have hL:=bxLzero1k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFzero2 s dv info lev)
 linarith only[hL]
theorem bxLzero1k3 (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) (hh:bxHzero3 H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ) :
 0<=1168536*H+2831464*a+107903*i+426875*m-100359*x0+973956*xC+232186*y+7078660*ρ-4199997*τ+841956*φ-393693:=by
 obtain ⟨⟨_,f4_1⟩,⟨f6,_⟩,f9,f10,_,f13,f14,f15,f16,⟨f19,f19_1⟩,_,⟨f22,f22_1⟩,_,f27,_,f38,_,f112,_,_,⟨g1,_⟩,_,⟨_,g5_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1168536*H-2831464*a-107903*i-426875*m+100359*x0-973956*xC-232186*y-7078660*ρ+4199997*τ-841956*φ+393692:=by clear * - bad0;omega
 rcases f38 with f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38<;>linarith
theorem bxSzero1k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0<=353933*((8*a+20*ρ-8*τ))+1168536*(H)+232186*(y)-1368533*(τ)+973956*(ucQ76 2 τ)+841956*(φ)+107903*(i)+426875*(m)-100359*((a%2))-393693:=by
 have hL:=bxLzero1k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFzero3 s dv info lev)
 linarith only[hL]
theorem bxLzero1k4 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bxHzero4 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=1168536*H+2831464*a+107903*i+426875*m-100359*x0+973956*xC+232186*y+7078660*ρ-4199997*τ+841956*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f30,f31,⟨f33,f33_1⟩,f35,f36,f45,f48,⟨f111,_⟩,_,f108,⟨gdv,_⟩,_,_,⟨g2,g2_1⟩,_,_⟩:=hh
 by_contra! bad0
 have bad : 0<=-1168536*H-2831464*a-107903*i-426875*m+100359*x0-973956*xC-232186*y-7078660*ρ+4199997*τ-841956*φ-1:=by clear * - bad0;omega
 rcases f31 with f31|f31|f31<;>[(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45<;>[(cases bpT x4 0<;>linarith);linarith;(cases bpT x4 0<;>linarith);linarith;linarith;linarith;(cases bpT x4 0<;>linarith);(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;(cases bpT τ 1<;>linarith);linarith;linarith;linarith;linarith;(cases bpT x3 1<;>[(cases bpT x4 (-1)<;>[(cases bpT xC 1<;>linarith);(cases bpT ρ 1<;>[(cases bpT x2 1<;>linarith);(rcases f20 with f20|f20<;>linarith)])]);linarith]);(cases bpT x3 1<;>[(cases bpT x4 (-1)<;>[(cases bpT xC 1<;>[linarith;(cases bpT τ 3<;>[linarith;(cases bpT x2 2<;>linarith)])]);(cases bpT ρ 1<;>[(cases bpT x2 1<;>linarith);(rcases f20 with f20|f20<;>linarith)])]);(cases bpT x2 3<;>[linarith;(cases bpT ρ 3<;>[linarith;(rcases f108 with f108|f108|f108<;>[linarith;(cases bpT x2 5<;>linarith);linarith])])])])])]);(rcases f30 with f30|f30|f30<;>[(rcases f20 with f20|f20<;>[(cases bpT t 1<;>[(cases bpT x4 0<;>linarith);(cases bpT x1 1<;>[(cases bpT ρ 0<;>linarith);(cases bpT x3 0<;>[(cases bpT y 1<;>[linarith;(cases bpT ρ (-1)<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 3<;>linarith);linarith])])]);linarith])])]);(cases bpT t 1<;>[(cases bpT x4 0<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT x3 0<;>linarith)])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 0<;>[linarith;(cases bpT t 1<;>linarith)]);(cases bpT x4 0<;>linarith)])]);(cases bpT x4 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(rcases f20 with f20|f20<;>[(cases bpT y 1<;>[linarith;(cases bpT x1 1<;>[(cases bpT ρ 0<;>[linarith;(cases bpT t 1<;>linarith)]);(cases bpT t 2<;>linarith)])]);linarith]);linarith;(rcases f20 with f20|f20<;>[(cases bpT t 1<;>linarith);linarith])])])]
theorem bxSzero1k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0<=353933*((8*a+20*ρ-8*τ))+1168536*(H)+232186*(y)-1368533*(τ)+973956*(ucQ76 2 τ)+841956*(φ)+107903*(i)+426875*(m)-100359*((a%2))+0:=by
 have hL:=bxLzero1k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFzero4 s dv info lev)
 linarith only[hL]
theorem bxCzero0 {j:ℕ} (lev:j=0) :
 uAC676 ⟨353933,1168536,0,232186,-1368533,973956,841956⟩ bxRzero0 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 .have v:=bxSzero1k0 s div info lev
  norm_num [bxRzero0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSzero1k1 s div info lev
  norm_num [bxRzero0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSzero1k2 s div info lev
  by_cases ap : (1:ℤ)<= a <;> norm_num [bxRzero0,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=bxSzero1k3 s div info lev
  norm_num [bxRzero0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSzero1k4 s div info lev
  norm_num [bxRzero0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bxEzero0 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:bxRzero0.total
  ((⟨353933,1168536,0,232186,-1368533,973956,841956⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bxRzero0
   4199999 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bxRzero0,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
def bxRzero1 : Rate:=⟨5189310,5727531,393693,100359,107903,38338,426875⟩
theorem bxLzero2k0 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bxHzero0 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=1822120*H+2177880*a+107903*i+426875*m-100359*x0+1599381*xC+72309*y+5444700*ρ-4200002*τ+1060883*φ+5189310:=by
 obtain ⟨⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f22,f23,⟨f25,f25_1⟩,f27,f28,f37,f40,⟨_,f111_1⟩,f112,f104,f108,⟨g1,g1_1⟩,⟨g3,g3_1⟩,⟨g6,g6_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1822120*H-2177880*a-107903*i-426875*m+100359*x0-1599381*xC-72309*y-5444700*ρ+4200002*τ-1060883*φ-5189311:=by clear * - bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x2 0<;>[(cases bpT x3 0<;>[linarith;(rcases f22 with f22|f22<;>[linarith;(cases bpT a 3<;>[(cases bpT x5 1<;>[linarith;(cases bpT t 1<;>linarith)]);(cases bpT x2 (-1)<;>[linarith;(cases bpT ρ (-1)<;>[(cases bpT x3 1<;>linarith);linarith])])])])]);linarith]);(rcases f23 with f23|f23|f23<;>[linarith;(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x3 0<;>[linarith;(cases bpT x2 0<;>[(cases bpT a 6<;>[(cases bpT t 3<;>linarith);(cases bpT x5 3<;>[linarith;(cases bpT xC 1<;>[(cases bpT x3 1<;>linarith);(cases bpT x1 2<;>linarith)])])]);linarith])]);(rcases f40 with f40|f40|f40|f40|f40|f40|f40|f40|f40<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x3 0<;>linarith);(cases bpT x2 1<;>[(cases bpT ρ 1<;>[(cases bpT x3 0<;>linarith);(cases bpT x3 (-1)<;>linarith)]);linarith])])]);(rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x1 1<;>[linarith;(cases bpT x3 0<;>[linarith;(cases bpT a 4<;>[linarith;(cases bpT x5 2<;>linarith)])])]);(rcases f40 with f40|f40|f40|f40|f40|f40|f40|f40|f40<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x1 1<;>[linarith;(cases bpT ρ 0<;>linarith)]);(cases bpT x3 (-1)<;>[(cases bpT ρ 1<;>linarith);(cases bpT t 1<;>[(cases bpT τ 2<;>[(cases bpT x1 1<;>linarith);linarith]);(cases bpT x5 1<;>[(cases bpT ρ 0<;>linarith);(cases bpT x3 0<;>[(cases bpT xC 1<;>[linarith;(cases bpT x1 2<;>linarith)]);(cases bpT t 2<;>[(cases bpT ρ 0<;>linarith);linarith])])])])]);(cases bpT x3 (-1)<;>[(cases bpT ρ 1<;>[linarith;(rcases f104 with f104|f104|f104<;>[(cases bpT x1 2<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT x3 (-4)<;>[(cases bpT xC 5<;>[linarith;(cases bpT x1 4<;>[linarith;(rcases f108 with f108|f108|f108<;>[linarith;(cases bpT x1 5<;>[linarith;(cases bpT ρ 4<;>linarith)]);linarith])])]);(cases bpT a 2<;>linarith)])]);linarith])]);(cases bpT τ 2<;>[(cases bpT x1 1<;>linarith);(cases bpT t 1<;>[linarith;(cases bpT x5 1<;>[(cases bpT φ 1<;>linarith);(cases bpT x3 0<;>[(cases bpT xC 1<;>[linarith;(cases bpT τ 3<;>[linarith;(cases bpT x1 2<;>linarith)])]);(cases bpT a 4<;>linarith)])])])])])])])])]
theorem bxSzero2k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0<=272235*((8*a+20*ρ-8*τ))+1822120*(H)+72309*(y)-2022122*(τ)+1599381*(ucQ76 2 τ)+1060883*(φ)+107903*(i)+426875*(m)-100359*((a%2))+5189310:=by
 have hL:=bxLzero2k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFzero0 s dv info lev)
 linarith only[hL]
theorem bxLzero2k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bxHzero1 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0<=1822120*H+2177880*a+107903*i+426875*m-100359*x0+1599381*xC+72309*y+5444700*ρ-4200002*τ+1060883*φ+5727531:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,_,f9,f10,⟨f11,f11_1⟩,_,f13,f14,f15,f16,f17,⟨f19,f19_1⟩,f20,f21,f23,_,f26,_,⟨f31,_⟩,_,f33,f34,⟨f35,_⟩,⟨f38,f38_1⟩,f43,f44,f45,f46,_,_,_,_,_,⟨_,g2_1⟩,_,_,_,_,_,_⟩:=hh
 by_contra! bad0
 have bad : 0<=-1822120*H-2177880*a-107903*i-426875*m+100359*x0-1599381*xC-72309*y-5444700*ρ+4200002*τ-1060883*φ-5727532:=by clear * - bad0;omega
 rcases f26 with f26|⟨f26,f26_1⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(rcases f23 with f23|f23|f23<;>[linarith;(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f21 with f21|f21|f21|f21<;>linarith);(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f21 with f21|f21|f21|f21<;>linarith);(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>linarith)])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>linarith);(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x1 1<;>[linarith;(cases bpT x4 0<;>linarith)]);(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT φ 2<;>[(cases bpT t 1<;>[(cases bpT x7 0<;>[(cases bpT τ 2<;>linarith);linarith]);(cases bpT x1 1<;>[linarith;(cases bpT x4 0<;>linarith)])]);(cases bpT x4 (-1)<;>linarith)]);(cases bpT ρ 1<;>[(cases bpT x6 0<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x4 0<;>linarith)])]);(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);(cases bpT x2 3<;>[linarith;(cases bpT φ 4<;>linarith)]);linarith])])])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46<;>linarith)])])])]
theorem bxSzero2k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0<=272235*((8*a+20*ρ-8*τ))+1822120*(H)+72309*(y)-2022122*(τ)+1599381*(ucQ76 2 τ)+1060883*(φ)+107903*(i)+426875*(m)-100359*((a%2))+5727531:=by
 have hL:=bxLzero2k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFzero1 s dv info lev)
 linarith only[hL]
theorem bxLzero2k2 (H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ:ℤ) (hh:bxHzero2 H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ) :
 0<=1822120*H+2177880*a+107903*i+426875*m-100359*x0-38338*xA+1599381*xC+72309*y+5444700*ρ-4200002*τ+1060883*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,_,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,⟨f35,f35_1⟩,f37,f38,f47,f49,f50,⟨_,f111_1⟩,f104,⟨_,g2_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1822120*H-2177880*a-107903*i-426875*m+100359*x0+38338*xA-1599381*xC-72309*y-5444700*ρ+4200002*τ-1060883*φ-1:=by clear * - bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT x3 0<;>linarith);(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT ρ 0<;>[(cases bpT x3 1<;>linarith);linarith])])])])]);(rcases f21 with f21|f21|f21|f21<;>[linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f50 with f50|f50|f50|f50|f50|f50|f50|f50|f50<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT t 1<;>[linarith;(cases bpT ρ 1<;>[linarith;(cases bpT x3 (-1)<;>linarith)])]);(cases bpT t 1<;>[linarith;(cases bpT φ 1<;>[(cases bpT x3 0<;>linarith);(cases bpT x3 (-1)<;>[(rcases f104 with f104|f104|f104<;>[linarith;(cases bpT x2 3<;>linarith);linarith]);(cases bpT ρ 1<;>linarith)])])])])]);(rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x3 0<;>[linarith;(cases bpT ρ 1<;>linarith)]);(cases bpT x3 0<;>[linarith;(cases bpT ρ 1<;>linarith)]);linarith;linarith;linarith;(cases bpT x3 0<;>[linarith;(cases bpT ρ 1<;>linarith)]);(cases bpT x3 0<;>[linarith;(cases bpT ρ 1<;>linarith)])]);(rcases f50 with f50|f50|f50|f50|f50|f50|f50|f50|f50<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT ρ 1<;>linarith);(cases bpT x3 0<;>[(cases bpT xC 1<;>[linarith;(cases bpT x2 2<;>linarith)]);(cases bpT ρ 1<;>linarith)]);(cases bpT x3 0<;>[(cases bpT xC 1<;>[linarith;(cases bpT x2 2<;>[linarith;(rcases f104 with f104|f104|f104<;>[linarith;(cases bpT x2 3<;>[linarith;(cases bpT ρ 3<;>linarith)]);linarith])])]);(cases bpT ρ 1<;>linarith)])])])]);linarith;linarith])]
theorem bxSzero2k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0<=272235*((8*a+20*ρ-8*τ))+1822120*(H)+72309*(y)-2022122*(τ)+1599381*(ucQ76 2 τ)+1060883*(φ)+107903*(i)+426875*(m)-100359*((a%2))-38338*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have hL:=bxLzero2k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFzero2 s dv info lev)
 linarith only[hL]
theorem bxLzero2k3 (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) (hh:bxHzero3 H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ) :
 0<=1822120*H+2177880*a+107903*i+426875*m-100359*x0+1599381*xC+72309*y+5444700*ρ-4200002*τ+1060883*φ-393693:=by
 obtain ⟨⟨_,f4_1⟩,⟨f6,_⟩,f9,f10,_,f13,f14,f15,f16,⟨f19,f19_1⟩,_,⟨f22,f22_1⟩,f26,f27,f36,f38,_,f112,f118,_,⟨g1,_⟩,_,⟨_,g5_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1822120*H-2177880*a-107903*i-426875*m+100359*x0-1599381*xC-72309*y-5444700*ρ+4200002*τ-1060883*φ+393692:=by clear * - bad0;omega
 rcases f38 with f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 0<;>linarith)])]
theorem bxSzero2k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0<=272235*((8*a+20*ρ-8*τ))+1822120*(H)+72309*(y)-2022122*(τ)+1599381*(ucQ76 2 τ)+1060883*(φ)+107903*(i)+426875*(m)-100359*((a%2))-393693:=by
 have hL:=bxLzero2k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFzero3 s dv info lev)
 linarith only[hL]
theorem bxLzero2k4 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bxHzero4 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=1822120*H+2177880*a+107903*i+426875*m-100359*x0+1599381*xC+72309*y+5444700*ρ-4200002*τ+1060883*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f30,f31,⟨f33,f33_1⟩,f35,f36,f45,f48,⟨f111,_⟩,f104,f108,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g4,_⟩,⟨g6,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1822120*H-2177880*a-107903*i-426875*m+100359*x0-1599381*xC-72309*y-5444700*ρ+4200002*τ-1060883*φ-1:=by clear * - bad0;omega
 rcases f31 with f31|f31|f31<;>[(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45<;>[(cases bpT x4 0<;>[linarith;(cases bpT t 1<;>linarith)]);linarith;(cases bpT x4 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT t 1<;>linarith);(cases bpT x0 1<;>linarith)])]);linarith;linarith;linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 0<;>[linarith;(cases bpT t 1<;>linarith)]);(cases bpT x4 0<;>[linarith;(cases bpT t 1<;>linarith)])]);(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;(cases bpT τ 1<;>linarith);linarith;linarith;linarith;(rcases f20 with f20|f20<;>[linarith;(cases bpT t 1<;>linarith)]);(rcases f20 with f20|f20<;>[linarith;(cases bpT x3 1<;>[(cases bpT x4 (-1)<;>[(cases bpT xC 1<;>[linarith;(cases bpT x2 2<;>linarith)]);(cases bpT t 1<;>[(cases bpT ρ 1<;>linarith);(cases bpT x1 1<;>[(cases bpT x3 0<;>[linarith;(cases bpT τ 2<;>[(cases bpT x2 1<;>linarith);linarith])]);(cases bpT ρ 1<;>[(cases bpT x4 0<;>linarith);linarith])])])]);linarith])]);(cases bpT x3 1<;>[(cases bpT x4 (-1)<;>[(cases bpT xC 1<;>[linarith;(cases bpT τ 3<;>[linarith;(cases bpT x2 2<;>linarith)])]);(rcases f20 with f20|f20<;>[linarith;(cases bpT ρ 1<;>[(cases bpT x2 1<;>linarith);(cases bpT τ 2<;>[linarith;(cases bpT t 1<;>linarith)])])])]);(cases bpT x2 3<;>[(rcases f20 with f20|f20<;>[linarith;(rcases f104 with f104|f104|f104<;>linarith)]);(cases bpT ρ 3<;>[linarith;(rcases f108 with f108|f108|f108<;>[(rcases f20 with f20|f20<;>[linarith;(cases bpT x2 4<;>linarith)]);(cases bpT x2 5<;>linarith);linarith])])])])])]);(rcases f20 with f20|f20<;>[(rcases f30 with f30|f30|f30<;>[(cases bpT t 1<;>[(cases bpT x4 0<;>linarith);(cases bpT x1 1<;>[(cases bpT ρ 0<;>linarith);(cases bpT x3 0<;>[(cases bpT y 1<;>[(cases bpT x4 1<;>linarith);(cases bpT ρ (-1)<;>[(cases bpT x4 2<;>[linarith;(cases bpT a 7<;>[(cases bpT x1 3<;>linarith);linarith])]);(cases bpT x0 1<;>[(cases bpT a 3<;>linarith);linarith])])]);linarith])])]);linarith;(cases bpT x4 0<;>[linarith;(cases bpT t 1<;>linarith)])]);(cases bpT x4 0<;>[linarith;(cases bpT a 2<;>[(cases bpT t 1<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT x3 0<;>[(cases bpT x4 1<;>linarith);linarith])])])])]);(rcases f20 with f20|f20<;>[(rcases f30 with f30|f30|f30<;>[(cases bpT y 1<;>[(cases bpT x4 0<;>[linarith;(cases bpT t 1<;>linarith)]);(cases bpT x1 1<;>[(cases bpT ρ 0<;>[linarith;(cases bpT t 1<;>linarith)]);(cases bpT t 2<;>linarith)])]);linarith;(cases bpT x4 0<;>[linarith;(cases bpT t 1<;>linarith)])]);(cases bpT x4 0<;>[linarith;(cases bpT t 1<;>linarith)])])]
theorem bxSzero2k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0<=272235*((8*a+20*ρ-8*τ))+1822120*(H)+72309*(y)-2022122*(τ)+1599381*(ucQ76 2 τ)+1060883*(φ)+107903*(i)+426875*(m)-100359*((a%2))+0:=by
 have hL:=bxLzero2k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFzero4 s dv info lev)
 linarith only[hL]
theorem bxCzero1 {j:ℕ} (lev:j=0) :
 uAC676 ⟨272235,1822120,0,72309,-2022122,1599381,1060883⟩ bxRzero1 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 .have v:=bxSzero2k0 s div info lev
  norm_num [bxRzero1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSzero2k1 s div info lev
  norm_num [bxRzero1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSzero2k2 s div info lev
  by_cases ap : (1:ℤ)<= a <;> norm_num [bxRzero1,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=bxSzero2k3 s div info lev
  norm_num [bxRzero1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSzero2k4 s div info lev
  norm_num [bxRzero1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bxEzero1 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:bxRzero1.total
  ((⟨272235,1822120,0,72309,-2022122,1599381,1060883⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bxRzero1
   4200001 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bxRzero1,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
