import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BPFix77a
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def bxHdeep0 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) : Prop:=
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
  ((0<=-τ+3)\/(0<= τ-5)\/(0<= xC-τ))/\
  ((0<= y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<= y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+16)\/(0<=-3*H+7*a+20*ρ-24*τ+13)\/(0<=5*a+20*ρ-40*τ+20))/\
  ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ+13))/\
  ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16))/\
  ((0<= a+t-2*x3+y+ρ-2*τ/\0<=-a-t+2*x3-y-ρ+2*τ+1))/\
  ((0<= x3-2*x4/\0<=-x3+2*x4+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+t+y+ρ-2*τ)\/(0<=-a-t+2*x3-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= x3)\/(0<=-x3+2*x4))/\
  ((0<=-τ+1)\/(0<= τ-3)\/(0<=-t+1)\/(0<= t-3)\/(0<=-a-y+3)\/(0<= a+y-5)\/(0<= ρ-1)\/(0<=-ρ-1)\/(0<=-y-1)\/(0<= y-2))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= τ))/\
  ((0<= a-2*x5+y+ρ-2*τ/\0<=-a+2*x5-y-ρ+2*τ))/\
  ((0<= t-2*x6/\0<=-t+2*x6))/\
  ((0<=2*x1-τ/\0<=-2*x1+τ))/\
  ((0<= a-x0-2*x8/\0<=-a+x0+2*x8))/\
  ((0<= t-2*x6/\0<=-t+2*x6+1))/\
  ((0<= a-2*x8/\0<=-a+2*x8+1))
theorem bxFdeep0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
  bxHdeep0 H a i m t (a%2) (τ/2) (ρ/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) ((a+y+ρ-2*τ)/2) (t/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f4 : 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5 : 0<= a-(a%2):=by clear * - ha;omega
 have f6 : 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0<= a:=by clear * - ha;omega
 have f9 : 0<= i:=by clear * - hn;omega
 have f10 : 0<= m:=by clear * - mn;omega
 have f11 : 0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear * - dv;omega
 have f12 : 0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have f13 : 0<= H+1:=by clear * - mh;omega
 have f14 : 0<=(8*a+20*ρ-8*τ)+12:=by clear * - d;omega
 have f15 : 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0<=3-τ\/0<= τ-5\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear * - hp;omega
 have f22 : 0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear * - pol;omega
 have f23 : 0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear * - pol;omega
 have f27 : 0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f29 : 0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f36 : 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f37 : 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97 : 0<=1-τ\/0<= τ-3\/0<=1-t\/0<= t-3\/0<=3-a-y\/0<= a+y-5\/0<= ρ-1\/0<=-ρ-1\/0<=-y-1\/0<= y-2:=by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f111 : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112 : 0<= τ:=by exact s.ht
 have f113 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0<= t-2*(t/2)/\0<=2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have gdv : τ = 2*(τ/2):=by clear * - dv;omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g7 : 0<= t-2*(t/2)/\0<=1-(t-2*(t/2)):=by clear * -;omega
 have g9 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 unfold bxHdeep0
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .clear * - f17;omega
 .clear * - f19;omega
 .clear * - f20;omega
 .clear * - f21;omega
 .clear * - f22;omega
 .clear * - f23;omega
 .clear * - f27;omega
 .clear * - f29;omega
 .clear * - f36;omega
 .clear * - f37;omega
 .clear * - f97;omega
 .clear * - f111;omega
 .clear * - f112;omega
 .clear * - f113;omega
 .clear * - f114;omega
 .clear * - gdv;omega
 .clear * - g1;omega
 .clear * - g7;omega
 .clear * - g9;omega
def bxHdeep1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) : Prop:=
  ((0<=-a+x0+2*x1/\0<= a-x0-2*x1))/\
  ((0<= x0/\0<=-x0+1))/\
  ((0<= a-x0))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= a))/\
  ((0<= τ))/\
  ((0<= i))/\
  ((0<= m))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ))/\
  ((0<= H+1))/\
  ((0<=8*a+20*ρ-8*τ+8))/\
  ((0<= xC))/\
  ((0<= xC-τ+2))/\
  ((0<=-τ+3)\/(0<= τ-5)\/(0<= xC-τ))/\
  ((0<=-τ+7)\/(0<= τ-9)\/(0<= xC-τ))/\
  ((0<= y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<= y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0<=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15))/\
  ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ+11))/\
  ((0<=8*a+20*ρ-8*τ+7)\/(0<= H-a-1/\0<= τ-1))/\
  ((0<= a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ))/\
  ((0<= t-2*x4/\0<=-t+2*x4))/\
  ((0<= a+t-2*x5+y+ρ-2*τ/\0<=-a-t+2*x5-y-ρ+2*τ+1))/\
  ((0<= x5-2*x6/\0<=-x5+2*x6+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+t+y+ρ-2*τ)\/(0<=-a-t+2*x5-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= x5)\/(0<=-x5+2*x6))/\
  ((0<=-τ+1)\/(0<= τ-3)\/(0<=-t+1)\/(0<= t-3)\/(0<=-a-y+3)\/(0<= a+y-5)\/(0<= ρ-1)\/(0<=-ρ-1)\/(0<=-y-1)\/(0<= y-2))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= t-2*x4/\0<=-t+2*x4))/\
  ((0<=2*x2-τ/\0<=-2*x2+τ))/\
  ((0<=4*x7-xC/\0<=-4*x7+xC))/\
  ((0<= a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<= a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ+1))/\
  ((0<= a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ+1))/\
  ((0<= a+t-4*x6+y+ρ-2*τ/\0<=-a-t+4*x6-y-ρ+2*τ+3))/\
  ((0<=-4*x7+τ/\0<=4*x7-τ+3))
theorem bxFdeep1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
  bxHdeep1 H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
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
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
 have f3 : 0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4 : 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5 : 0<= a-(a%2):=by clear * - ha;omega
 have f6 : 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0<= a:=by clear * - ha;omega
 have f8 : 0<= τ:=by clear * - ht;omega
 have f9 : 0<= i:=by clear * - hn;omega
 have f10 : 0<= m:=by clear * - mn;omega
 have f11 : 0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear * - dv;omega
 have f13 : 0<= H+1:=by clear * - mh;omega
 have f14 : 0<=(8*a+20*ρ-8*τ)+8:=by clear * - d;omega
 have f15 : 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0<=3-τ\/0<= τ-5\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0<=7-τ\/0<= τ-9\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear * - hp;omega
 have f22 : 0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=by clear * - pol;omega
 have f26 : 0<=(8*a+20*ρ-8*τ)+7\/0<= H-a-1/\0<= τ-1:=by clear * - d pos;omega
 have f31 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear * - ze;omega
 have f32 : 0<= t-2*(t/2)/\0<=-(t-2*(t/2)):=by clear * - te;omega
 have f33 : 0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f35 : 0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f42 : 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f43 : 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97 : 0<=1-τ\/0<= τ-3\/0<=1-t\/0<= t-3\/0<=3-a-y\/0<= a+y-5\/0<= ρ-1\/0<=-ρ-1\/0<=-y-1\/0<= y-2:=by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f111 : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f114 : 0<= t-2*(t/2)/\0<=2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have gdv : τ = 2*(τ/2):=by clear * - dv;omega
 have gC : (ucQ76 2 τ) = 4*(τ/4):=by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g2 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 have g3 : 0<= τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=by clear * -;omega
 have g4 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear * -;omega
 have g7 : 0<=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)/\0<=3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=by clear * -;omega
 have g8 : 0<= τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=by clear * -;omega
 unfold bxHdeep1
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .clear * - f17;omega
 .clear * - f18;omega
 .clear * - f19;omega
 .clear * - f20;omega
 .clear * - f21;omega
 .clear * - f22;omega
 .clear * - f26;omega
 .clear * - f31;omega
 .clear * - f32;omega
 .clear * - f33;omega
 .clear * - f35;omega
 .clear * - f42;omega
 .clear * - f43;omega
 .clear * - f97;omega
 .clear * - f111;omega
 .clear * - f114;omega
 .clear * - gdv;omega
 .clear * - gC;omega
 .clear * - g1;omega
 .clear * - g2;omega
 .clear * - g3;omega
 .clear * - g4;omega
 .clear * - g7;omega
 .clear * - g8;omega
def bxHdeep2 (H a i m t x0 x1 x2 x3 x4 x5 xA xC y ρ τ φ:ℤ) : Prop:=
  ((0<=-a+x0+2*x1/\0<= a-x0-2*x1))/\
  ((0<= x0/\0<=-x0+1))/\
  ((0<= a-x0))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= a))/\
  ((0<= i))/\
  ((0<= m))/\
  ((0<= H))/\
  ((0<=8*a+20*ρ-8*τ))/\
  ((0<= xC))/\
  ((0<= xC-τ+2))/\
  ((0<=-τ+3)\/(0<= τ-5)\/(0<= xC-τ))/\
  ((0<= y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<= y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0<=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5))/\
  ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ))/\
  ((0<=-a/\0<=-xA)\/(0<= a-1/\0<= xA-1/\0<=-xA+1))/\
  ((0<=-xA+1))/\
  ((0<= t-2*x2/\0<=-t+2*x2))/\
  ((0<=-τ+1)\/(0<= τ-3)\/(0<=-t+1)\/(0<= t-3)\/(0<=-a-y+3)\/(0<= a+y-5)\/(0<= ρ-1)\/(0<=-ρ-1)\/(0<=-y-1)\/(0<= y-2))/\
  ((0<=-2*x3+τ/\0<=2*x3-τ))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= τ))/\
  ((0<= a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
  ((0<= t-2*x2/\0<=-t+2*x2))/\
  ((0<=2*x3-τ/\0<=-2*x3+τ))/\
  ((0<= a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<= a-2*x1/\0<=-a+2*x1+1))
theorem bxFdeep2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
  bxHdeep2 H a i m t (a%2) (a/2) (t/2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (if (1:ℤ)<= a then (1:ℤ) else 0) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have te:=info.floor.secondEven lev
 have f3 : 0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4 : 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5 : 0<= a-(a%2):=by clear * - ha;omega
 have f6 : 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0<= a:=by clear * - ha;omega
 have f9 : 0<= i:=by clear * - hn;omega
 have f10 : 0<= m:=by clear * - mn;omega
 have f13 : 0<= H:=by clear * - mh;omega
 have f14 : 0<=(8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15 : 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0<=3-τ\/0<= τ-5\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear * - hp;omega
 have f22 : 0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=by clear * - pol;omega
 have f26 : 0<=-a/\0<=-(if (1:ℤ)<= a then (1:ℤ) else 0)\/0<= a-1/\0<=(if (1:ℤ)<= a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<= a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f27 : 0<=1-(if (1:ℤ)<= a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f36 : 0<= t-2*(t/2)/\0<=-(t-2*(t/2)):=by clear * - te;omega
 have f97 : 0<=1-τ\/0<= τ-3\/0<=1-t\/0<= t-3\/0<=3-a-y\/0<= a+y-5\/0<= ρ-1\/0<=-ρ-1\/0<=-y-1\/0<= y-2:=by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f110 : 0<= τ-2*(τ/2)/\0<=2*(τ/2)-τ:=by clear * - dv;omega
 have f111 : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112 : 0<= τ:=by exact s.ht
 have f113 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0<= t-2*(t/2)/\0<=2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have gdv : τ = 2*(τ/2):=by clear * - dv;omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g2 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 unfold bxHdeep2
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear * - f3;omega
 .clear * - f4;omega
 .clear * - f5;omega
 .clear * - f6;omega
 .clear * - f7;omega
 .clear * - f9;omega
 .clear * - f10;omega
 .clear * - f13;omega
 .clear * - f14;omega
 .clear * - f15;omega
 .clear * - f16;omega
 .clear * - f17;omega
 .clear * - f19;omega
 .clear * - f20;omega
 .clear * - f21;omega
 .clear * - f22;omega
 .clear * - f26;omega
 .clear * - f27;omega
 .clear * - f36;omega
 .clear * - f97;omega
 .clear * - f110;omega
 .clear * - f111;omega
 .clear * - f112;omega
 .clear * - f113;omega
 .clear * - f114;omega
 .clear * - gdv;omega
 .clear * - g1;omega
 .clear * - g2;omega
def bxHdeep3 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) : Prop:=
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= i))/\
  ((0<= m))/\
  ((0<=-2*x1+τ/\0<=2*x1-τ))/\
  ((0<= H))/\
  ((0<=8*a+20*ρ-8*τ-16))/\
  ((0<= xC))/\
  ((0<= xC-τ+2))/\
  ((0<= y/\0<=-y+1))/\
  ((0<= a-1/\0<=-a+1))/\
  ((0<= t-2*x2/\0<=-t+2*x2))/\
  ((0<= a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ))/\
  ((0<=2*x1-τ/\0<=-2*x1+τ))/\
  ((0<=4*x4-xC/\0<=-4*x4+xC))/\
  ((0<= a-x0-2*x5/\0<=-a+x0+2*x5))/\
  ((0<= a-2*x5/\0<=-a+2*x5+1))
theorem bxFdeep3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
  bxHdeep3 H a i m t (a%2) (τ/2) (t/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have te:=info.floor.secondEven lev
 have f6 : 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear * - tt0;omega
 have f9 : 0<= i:=by clear * - hn;omega
 have f10 : 0<= m:=by clear * - mn;omega
 have f11 : 0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear * - dv;omega
 have f13 : 0<= H:=by clear * - mh;omega
 have f14 : 0<=(8*a+20*ρ-8*τ)-16:=by clear * - d;omega
 have f15 : 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0<= a-1/\0<=-(a-1):=by clear * - sim;omega
 have f25 : 0<= t-2*(t/2)/\0<=-(t-2*(t/2)):=by clear * - te;omega
 have f113 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have gdv : τ = 2*(τ/2):=by clear * - dv;omega
 have gC : (ucQ76 2 τ) = 4*(τ/4):=by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g6 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 unfold bxHdeep3
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear * - f6;omega
 .clear * - f9;omega
 .clear * - f10;omega
 .clear * - f11;omega
 .clear * - f13;omega
 .clear * - f14;omega
 .clear * - f15;omega
 .clear * - f16;omega
 .clear * - f19;omega
 .clear * - f22;omega
 .clear * - f25;omega
 .clear * - f113;omega
 .clear * - gdv;omega
 .clear * - gC;omega
 .clear * - g1;omega
 .clear * - g6;omega
def bxHdeep4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) : Prop:=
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
  ((0<=-τ+3)\/(0<= τ-5)\/(0<= xC-τ))/\
  ((0<=-τ+7)\/(0<= τ-9)\/(0<= xC-τ))/\
  ((0<= y/\0<=-y+1))/\
  ((0<=-τ)\/(0<=-y))/\
  ((0<=-τ)\/(0<=8*a+20*ρ-8*τ-1)\/(0<=-x0)\/(0<=-ρ-2/\0<=3*a-8*τ))/\
  ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0<=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ))/\
  ((0<= a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
  ((0<= t-2*x5/\0<=-t+2*x5))/\
  ((0<= a+t-2*x6+y+ρ-2*τ/\0<=-a-t+2*x6-y-ρ+2*τ+1))/\
  ((0<= x6-2*x7/\0<=-x6+2*x7+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+t+y+ρ-2*τ)\/(0<=-a-t+2*x6-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= x6)\/(0<=-x6+2*x7))/\
  ((0<=-τ+1)\/(0<= τ-3)\/(0<=-t+1)\/(0<= t-3)\/(0<=-a-y+3)\/(0<= a+y-5)\/(0<= ρ-1)\/(0<=-ρ-1)\/(0<=-y-1)\/(0<= y-2))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
  ((0<= t-2*x5/\0<=-t+2*x5))/\
  ((0<=2*x2-τ/\0<=-2*x2+τ))/\
  ((0<=4*x8-xC/\0<=-4*x8+xC))/\
  ((0<= a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<= a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<= a+t-4*x7+y+ρ-2*τ/\0<=-a-t+4*x7-y-ρ+2*τ+3))/\
  ((0<=-4*x8+τ/\0<=4*x8-τ+3))
theorem bxFdeep4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
  bxHdeep4 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
 have f3 : 0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4 : 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5 : 0<= a-(a%2):=by clear * - ha;omega
 have f6 : 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0<= a:=by clear * - ha;omega
 have f8 : 0<= τ:=by clear * - ht;omega
 have f9 : 0<= i:=by clear * - hn;omega
 have f10 : 0<= m:=by clear * - mn;omega
 have f11 : 0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear * - dv;omega
 have f12 : 0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have f13 : 0<= H:=by clear * - mh;omega
 have f14 : 0<=(8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15 : 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0<=3-τ\/0<= τ-5\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0<=7-τ\/0<= τ-9\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0<= y/\0<=1-y:=by clear * - yl yh;omega
 have f20 : 0<=-τ\/0<=-y:=by clear * - yu;omega
 have f24 : 0<=-τ\/0<=(8*a+20*ρ-8*τ)-1\/0<=-(a%2)\/0<=-ρ-2/\0<=3*a-8*τ:=by clear * - pos d;omega
 have f31 : 0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear * - ext0;omega
 have f33 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear * - ze;omega
 have f34 : 0<= t-2*(t/2)/\0<=-(t-2*(t/2)):=by clear * - te;omega
 have f35 : 0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f37 : 0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f44 : 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f45 : 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97 : 0<=1-τ\/0<= τ-3\/0<=1-t\/0<= t-3\/0<=3-a-y\/0<= a+y-5\/0<= ρ-1\/0<=-ρ-1\/0<=-y-1\/0<= y-2:=by have q0:=info.jet74 lev; clear * - q0; by_contra! bad; apply q0 <;> omega
 have f111 : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f113 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f114 : 0<= t-2*(t/2)/\0<=2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear * - xx;omega
 have gdv : τ = 2*(τ/2):=by clear * - dv;omega
 have gC : (ucQ76 2 τ) = 4*(τ/4):=by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g2 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 have g4 : 0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear * -;omega
 have g8 : 0<=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)/\0<=3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=by clear * -;omega
 have g9 : 0<= τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=by clear * -;omega
 unfold bxHdeep4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .clear * - f18;omega
 .clear * - f19;omega
 .clear * - f20;omega
 .clear * - f24;omega
 .clear * - f31;omega
 .clear * - f33;omega
 .clear * - f34;omega
 .clear * - f35;omega
 .clear * - f37;omega
 .clear * - f44;omega
 .clear * - f45;omega
 .clear * - f97;omega
 .clear * - f111;omega
 .clear * - f113;omega
 .clear * - f114;omega
 .clear * - gdv;omega
 .clear * - gC;omega
 .clear * - g1;omega
 .clear * - g2;omega
 .clear * - g4;omega
 .clear * - g8;omega
 .clear * - g9;omega
def bxHone0 (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ) : Prop:=
  ((0<= x0/\0<=-x0+1))/\
  ((0<= a-x0))/\
  ((0<= a))/\
  ((0<= i))/\
  ((0<= m))/\
  ((0<=-2*x1+τ/\0<=2*x1-τ+1))/\
  ((0<= H+1))/\
  ((0<=8*a+20*ρ-8*τ+12))/\
  ((0<= xC))/\
  ((0<= y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<= y-1))/\
  ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ+13))/\
  ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16))/\
  ((0<=2*x1-xC/\0<=-2*x1+xC))
theorem bxFone0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
  bxHone0 H a i m t (a%2) (τ/2) (ρ/2) (a/2) (ucQ76 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f4 : 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5 : 0<= a-(a%2):=by clear * - ha;omega
 have f7 : 0<= a:=by clear * - ha;omega
 have f9 : 0<= i:=by clear * - hn;omega
 have f10 : 0<= m:=by clear * - mn;omega
 have f11 : 0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have f13 : 0<= H+1:=by clear * - mh;omega
 have f14 : 0<=(8*a+20*ρ-8*τ)+12:=by clear * - d;omega
 have f15 : 0<=(ucQ76 1 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear * - pol;omega
 have f22 : 0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear * - pol;omega
 have gC : (ucQ76 1 τ) = 2*(τ/2):=by have gq:=s.ht; clear * - gq; unfold ucQ76 ucQ; split_ifs <;> omega
 unfold bxHone0
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear * - f4;omega
 .clear * - f5;omega
 .clear * - f7;omega
 .clear * - f9;omega
 .clear * - f10;omega
 .clear * - f11;omega
 .clear * - f13;omega
 .clear * - f14;omega
 .clear * - f15;omega
 .clear * - f18;omega
 .clear * - f19;omega
 .clear * - f21;omega
 .clear * - f22;omega
 .clear * - gC;omega
def bxHone1 (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ) : Prop:=
  ((0<= x0/\0<=-x0+1))/\
  ((0<= a-x0))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= a))/\
  ((0<= i))/\
  ((0<= m))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ+1))/\
  ((0<= H+1))/\
  ((0<=8*a+20*ρ-8*τ+8))/\
  ((0<= xC))/\
  ((0<= y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<= y-1))/\
  ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ+11))/\
  ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
  ((0<=8*a+20*ρ-8*τ+7)\/(0<= H-a-1/\0<= τ-1))/\
  ((0<=2*x2-xC/\0<=-2*x2+xC))
theorem bxFone1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
  bxHone1 H a i m t (a%2) (a/2) (τ/2) (ucQ76 1 τ) y ρ τ φ:=by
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
 have f4 : 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5 : 0<= a-(a%2):=by clear * - ha;omega
 have f6 : 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0<= a:=by clear * - ha;omega
 have f9 : 0<= i:=by clear * - hn;omega
 have f10 : 0<= m:=by clear * - mn;omega
 have f11 : 0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have f13 : 0<= H+1:=by clear * - mh;omega
 have f14 : 0<=(8*a+20*ρ-8*τ)+8:=by clear * - d;omega
 have f15 : 0<=(ucQ76 1 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=by clear * - pol;omega
 have f22 : 0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear * - pol;omega
 have f25 : 0<=(8*a+20*ρ-8*τ)+7\/0<= H-a-1/\0<= τ-1:=by clear * - d pos;omega
 have gC : (ucQ76 1 τ) = 2*(τ/2):=by have gq:=s.ht; clear * - gq; unfold ucQ76 ucQ; split_ifs <;> omega
 unfold bxHone1
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear * - f4;omega
 .clear * - f5;omega
 .clear * - f6;omega
 .clear * - f7;omega
 .clear * - f9;omega
 .clear * - f10;omega
 .clear * - f11;omega
 .clear * - f13;omega
 .clear * - f14;omega
 .clear * - f15;omega
 .clear * - f18;omega
 .clear * - f19;omega
 .clear * - f21;omega
 .clear * - f22;omega
 .clear * - f25;omega
 .clear * - gC;omega
def bxHone2 (H a i m t x0 x1 x2 xA xC y ρ τ φ:ℤ) : Prop:=
  ((0<=-a+x0+2*x1/\0<= a-x0-2*x1))/\
  ((0<= x0/\0<=-x0+1))/\
  ((0<= a-x0))/\
  ((0<= a))/\
  ((0<= i))/\
  ((0<= m))/\
  ((0<= H))/\
  ((0<=8*a+20*ρ-8*τ))/\
  ((0<= xC))/\
  ((0<= xC-τ+1))/\
  ((0<= y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<= y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0<=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5))/\
  ((0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ-4))/\
  ((0<=-a/\0<=-xA)\/(0<= a-1/\0<= xA-1/\0<=-xA+1))/\
  ((0<=-xA+1))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= τ))/\
  ((0<=-τ+1)\/(0<= τ-3)\/(0<= xC-τ))/\
  ((0<= a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<= a-2*x1/\0<=-a+2*x1+1))
theorem bxFone2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
  bxHone2 H a i m t (a%2) (a/2) (τ/2) (if (1:ℤ)<= a then (1:ℤ) else 0) (ucQ76 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have f3 : 0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4 : 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5 : 0<= a-(a%2):=by clear * - ha;omega
 have f7 : 0<= a:=by clear * - ha;omega
 have f9 : 0<= i:=by clear * - hn;omega
 have f10 : 0<= m:=by clear * - mn;omega
 have f13 : 0<= H:=by clear * - mh;omega
 have f14 : 0<=(8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15 : 0<=(ucQ76 1 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0<=(ucQ76 1 τ)-τ+1:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear * - hp;omega
 have f23 : 0<=(8*a+20*ρ-8*τ)-a+0\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(-4):=by clear * - pol;omega
 have f25 : 0<=-a/\0<=-(if (1:ℤ)<= a then (1:ℤ) else 0)\/0<= a-1/\0<=(if (1:ℤ)<= a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<= a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f26 : 0<=1-(if (1:ℤ)<= a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f111 : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112 : 0<= τ:=by exact s.ht
 have f102 : 0<=1-τ\/0<= τ-3\/0<=(ucQ76 1 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g2 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 unfold bxHone2
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear * - f3;omega
 .clear * - f4;omega
 .clear * - f5;omega
 .clear * - f7;omega
 .clear * - f9;omega
 .clear * - f10;omega
 .clear * - f13;omega
 .clear * - f14;omega
 .clear * - f15;omega
 .clear * - f16;omega
 .clear * - f18;omega
 .clear * - f19;omega
 .clear * - f20;omega
 .clear * - f23;omega
 .clear * - f25;omega
 .clear * - f26;omega
 .clear * - f111;omega
 .clear * - f112;omega
 .clear * - f102;omega
 .clear * - g1;omega
 .clear * - g2;omega
def bxHone3 (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ) : Prop:=
  ((0<= i))/\
  ((0<= m))/\
  ((0<= H))/\
  ((0<=8*a+20*ρ-8*τ-16))/\
  ((0<= xC))/\
  ((0<= xC-τ+1))/\
  ((0<= y/\0<=-y+1))/\
  ((0<= a-1/\0<=-a+1))/\
  ((0<= a-x0-2*x2/\0<=-a+x0+2*x2))/\
  ((0<= a-2*x2/\0<=-a+2*x2+1))
theorem bxFone3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
  bxHone3 H a i m t (a%2) (τ/2) (a/2) (ucQ76 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f9 : 0<= i:=by clear * - hn;omega
 have f10 : 0<= m:=by clear * - mn;omega
 have f13 : 0<= H:=by clear * - mh;omega
 have f14 : 0<=(8*a+20*ρ-8*τ)-16:=by clear * - d;omega
 have f15 : 0<=(ucQ76 1 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0<=(ucQ76 1 τ)-τ+1:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0<= a-1/\0<=-(a-1):=by clear * - sim;omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g3 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 unfold bxHone3
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear * - f9;omega
 .clear * - f10;omega
 .clear * - f13;omega
 .clear * - f14;omega
 .clear * - f15;omega
 .clear * - f16;omega
 .clear * - f18;omega
 .clear * - f21;omega
 .clear * - g1;omega
 .clear * - g3;omega
def bxHone4 (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ) : Prop:=
  ((0<=-a+x0+2*x1/\0<= a-x0-2*x1))/\
  ((0<= x0/\0<=-x0+1))/\
  ((0<= a-x0))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= a))/\
  ((0<= i))/\
  ((0<= m))/\
  ((0<=-2*x2+τ/\0<=2*x2-τ+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<= H))/\
  ((0<=8*a+20*ρ-8*τ))/\
  ((0<= xC))/\
  ((0<= xC-τ+1))/\
  ((0<=-τ+1)\/(0<= τ-3)\/(0<= xC-τ))/\
  ((0<= y/\0<=-y+1))/\
  ((0<=-τ)\/(0<=-y))/\
  ((0<= τ-1)\/(0<=-x0)\/(0<=8*a+20*ρ-8*τ-1))/\
  ((0<=-τ)\/(0<=8*a+20*ρ-8*τ-1)\/(0<=-x0)\/(0<=-ρ-2/\0<=3*a-8*τ))/\
  ((0<=8*a+20*ρ-8*τ-1)\/(0<= τ-1)\/(0<=-a))/\
  ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0<=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= τ))/\
  ((0<=2*x2-xC/\0<=-2*x2+xC))/\
  ((0<= a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<= a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))
theorem bxFone4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
  bxHone4 H a i m t (a%2) (a/2) (τ/2) (ρ/2) (ucQ76 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f3 : 0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4 : 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5 : 0<= a-(a%2):=by clear * - ha;omega
 have f6 : 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0<= a:=by clear * - ha;omega
 have f9 : 0<= i:=by clear * - hn;omega
 have f10 : 0<= m:=by clear * - mn;omega
 have f11 : 0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have f12 : 0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have f13 : 0<= H:=by clear * - mh;omega
 have f14 : 0<=(8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15 : 0<=(ucQ76 1 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0<=(ucQ76 1 τ)-τ+1:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f17 : 0<=1-τ\/0<= τ-3\/0<=(ucQ76 1 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f18 : 0<= y/\0<=1-y:=by clear * - yl yh;omega
 have f19 : 0<=-τ\/0<=-y:=by clear * - yu;omega
 have f20 : 0<= τ-1\/0<=-(a%2)\/0<=(8*a+20*ρ-8*τ)-1:=by have hn70:=s.ht;clear * - do0 hn70;omega
 have f23 : 0<=-τ\/0<=(8*a+20*ρ-8*τ)-1\/0<=-(a%2)\/0<=-ρ-2/\0<=3*a-8*τ:=by clear * - pos d;omega
 have f29 : 0<=(8*a+20*ρ-8*τ)-1\/0<= τ-1\/0<=-a:=by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f30 : 0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear * - ext0;omega
 have f111 : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112 : 0<= τ:=by exact s.ht
 have gC : (ucQ76 1 τ) = 2*(τ/2):=by have gq:=s.ht; clear * - gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g2 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 have g4 : 0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear * -;omega
 unfold bxHone4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear * - f3;omega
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
 .clear * - f17;omega
 .clear * - f18;omega
 .clear * - f19;omega
 .clear * - f20;omega
 .clear * - f23;omega
 .clear * - f29;omega
 .clear * - f30;omega
 .clear * - f111;omega
 .clear * - f112;omega
 .clear * - gC;omega
 .clear * - g1;omega
 .clear * - g2;omega
 .clear * - g4;omega
def bxRone0 : Rate:=⟨11839362,5727531,393693,850122,107903,728414,426875⟩
theorem bxLone0k0 (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ) (hh:bxHone0 H a i m t x0 x1 x2 x3 xC y ρ τ φ) :
 0<=1899995*H+2100005*a+107903*i+426875*m-850122*x0+2585784*xC-121447*y+5328440*ρ-4200002*τ+11839362:=by
 obtain ⟨⟨_,f4_1⟩,f5,f7,f9,f10,⟨_,f11_1⟩,f13,f14,f15,⟨_,f18_1⟩,f19,f21,f22,⟨_,gC_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1899995*H-2100005*a-107903*i-426875*m+850122*x0-2585784*xC+121447*y-5328440*ρ+4200002*τ-11839363:=by clear * - bad0;omega
 rcases f22 with f22|f22|f22<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(rcases f21 with f21|f21<;>linarith);linarith]);linarith;linarith]
theorem bxSone0k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-121447*(y)-2068626*(τ)+2585784*(ucQ76 1 τ)+107903*(i)+426875*(m)-850122*((a%2))+11839362:=by
 have hL:=bxLone0k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone0 s dv info lev)
 linarith only[hL]
theorem bxLone0k1 (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ) (hh:bxHone1 H a i m t x0 x1 x2 xC y ρ τ φ) :
 0<=1899995*H+2100005*a+107903*i+426875*m-850122*x0+2585784*xC-121447*y+5328440*ρ-4200002*τ+5727531:=by
 obtain ⟨⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨_,f11_1⟩,f13,f14,f15,⟨_,f18_1⟩,f19,f21,f22,f25,⟨_,gC_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1899995*H-2100005*a-107903*i-426875*m+850122*x0-2585784*xC+121447*y-5328440*ρ+4200002*τ-5727532:=by clear * - bad0;omega
 rcases f25 with f25|⟨f25,f25_1⟩<;>[(rcases f22 with f22|f22|f22<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(rcases f21 with f21|f21<;>linarith);linarith]);linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>[(cases bpT ρ 1<;>linarith);linarith]);(cases bpT t 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);linarith])])]);linarith]
theorem bxSone0k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-121447*(y)-2068626*(τ)+2585784*(ucQ76 1 τ)+107903*(i)+426875*(m)-850122*((a%2))+5727531:=by
 have hL:=bxLone0k1 _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone1 s dv info lev)
 linarith only[hL]
theorem bxLone0k2 (H a i m t x0 x1 x2 xA xC y ρ τ φ:ℤ) (hh:bxHone2 H a i m t x0 x1 x2 xA xC y ρ τ φ) :
 0<=1899995*H+2100005*a+107903*i+426875*m-850122*x0-728414*xA+2585784*xC-121447*y+5328440*ρ-4200002*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,f7,f9,f10,f13,f14,f15,f16,⟨f18,f18_1⟩,f19,f20,f23,f25,f26,⟨f111,f111_1⟩,f112,f102,⟨g1,_⟩,⟨g2,g2_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1899995*H-2100005*a-107903*i-426875*m+850122*x0+728414*xA-2585784*xC+121447*y-5328440*ρ+4200002*τ-1:=by clear * - bad0;omega
 rcases f23 with f23|f23<;>[(rcases f20 with f20|f20|f20|f20<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[(cases bpT ρ 0<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>linarith)])])])])]);linarith]);(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>[(cases bpT t 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT ρ 1<;>linarith)]);(cases bpT ρ 1<;>[linarith;(rcases f102 with f102|f102|f102<;>[linarith;(cases bpT ρ 2<;>linarith);linarith])])]);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[(cases bpT ρ 0<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>linarith)])])])])]);(cases bpT ρ 1<;>linarith)]);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[(cases bpT ρ 0<;>linarith);linarith])])]);linarith])]);(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>[(cases bpT t 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT ρ 1<;>linarith)]);(cases bpT ρ 1<;>[linarith;(rcases f102 with f102|f102|f102<;>[linarith;(cases bpT ρ 2<;>linarith);linarith])])])]
theorem bxSone0k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-121447*(y)-2068626*(τ)+2585784*(ucQ76 1 τ)+107903*(i)+426875*(m)-850122*((a%2))-728414*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have hL:=bxLone0k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone2 s dv info lev)
 linarith only[hL]
theorem bxLone0k3 (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ) (hh:bxHone3 H a i m t x0 x1 x2 xC y ρ τ φ) :
 0<=1899995*H+2100005*a+107903*i+426875*m-850122*x0+2585784*xC-121447*y+5328440*ρ-4200002*τ-393693:=by
 obtain ⟨f9,f10,f13,f14,f15,f16,⟨_,f18_1⟩,⟨_,f21_1⟩,⟨g1,_⟩,⟨_,g3_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1899995*H-2100005*a-107903*i-426875*m+850122*x0-2585784*xC+121447*y-5328440*ρ+4200002*τ+393692:=by clear * - bad0;omega
 linarith
theorem bxSone0k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-121447*(y)-2068626*(τ)+2585784*(ucQ76 1 τ)+107903*(i)+426875*(m)-850122*((a%2))-393693:=by
 have hL:=bxLone0k3 _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone3 s dv info lev)
 linarith only[hL]
theorem bxLone0k4 (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ) (hh:bxHone4 H a i m t x0 x1 x2 x3 xC y ρ τ φ) :
 0<=1899995*H+2100005*a+107903*i+426875*m-850122*x0+2585784*xC-121447*y+5328440*ρ-4200002*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,_,f17,⟨f18,f18_1⟩,f19,f20,f23,f29,f30,⟨f111,_⟩,f112,⟨gC,gC_1⟩,⟨g1,g1_1⟩,⟨g2,g2_1⟩,_⟩:=hh
 by_contra! bad0
 have bad : 0<=-1899995*H-2100005*a-107903*i-426875*m+850122*x0-2585784*xC+121447*y-5328440*ρ+4200002*τ-1:=by clear * - bad0;omega
 rcases f30 with f30|f30|f30<;>[(cases bpT ρ 1<;>[(rcases f23 with f23|f23|f23|⟨f23,f23_1⟩<;>[linarith;(cases bpT H 1<;>[(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>linarith)]);(rcases f19 with f19|f19<;>[linarith;(cases bpT a 2<;>[(cases bpT τ 1<;>linarith);(cases bpT x1 1<;>linarith)])])]);(cases bpT x1 1<;>linarith);linarith]);(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x3 1<;>[(cases bpT t 1<;>linarith);linarith]);linarith])]);(rcases f20 with f20|f20|f20<;>[linarith;(rcases f19 with f19|f19<;>[(rcases f29 with f29|f29|f29<;>[linarith;linarith;(cases bpT t 1<;>linarith)]);linarith]);(rcases f19 with f19|f19<;>[(cases bpT x1 2<;>[(cases bpT x3 0<;>[(cases bpT ρ (-1)<;>[linarith;(cases bpT a 3<;>linarith)]);linarith]);(cases bpT ρ (-1)<;>[(cases bpT a 6<;>[linarith;(cases bpT x1 3<;>[linarith;(cases bpT ρ (-2)<;>linarith)])]);linarith])]);(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>linarith)])])])]);(rcases f20 with f20|f20|f20<;>[linarith;(rcases f19 with f19|f19<;>[(rcases f29 with f29|f29|f29<;>[linarith;linarith;(cases bpT t 1<;>linarith)]);linarith]);(rcases f19 with f19|f19<;>[(cases bpT x1 1<;>[(cases bpT ρ 0<;>linarith);linarith]);(cases bpT t 1<;>linarith)])])]
theorem bxSone0k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-121447*(y)-2068626*(τ)+2585784*(ucQ76 1 τ)+107903*(i)+426875*(m)-850122*((a%2))+0:=by
 have hL:=bxLone0k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone4 s dv info lev)
 linarith only[hL]
theorem bxCone0 {j:ℕ} (lev:True) :
 uAC676 ⟨266422,1899995,-31371,-121447,-2068626,2585784,0⟩ bxRone0 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 .have v:=bxSone0k0 s div info lev
  norm_num [bxRone0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSone0k1 s div info lev
  norm_num [bxRone0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSone0k2 s div info lev
  by_cases ap : (1:ℤ)<= a <;> norm_num [bxRone0,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=bxSone0k3 s div info lev
  norm_num [bxRone0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSone0k4 s div info lev
  norm_num [bxRone0,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bxEone0 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:bxRone0.total
  ((⟨266422,1899995,-31371,-121447,-2068626,2585784,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bxRone0
   4200000 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bxRone0,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
def bxRone1 : Rate:=⟨11839362,5727531,393693,1250057,107903,38338,426875⟩
theorem bxLone1k0 (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ) (hh:bxHone0 H a i m t x0 x1 x2 x3 xC y ρ τ φ) :
 0<=1492232*H+2507768*a+107903*i+426875*m-1250057*x0+2115285*xC-3823*y+6269420*ρ-4199995*τ+11839362:=by
 obtain ⟨⟨_,f4_1⟩,_,_,f9,f10,⟨_,f11_1⟩,f13,f14,f15,⟨_,f18_1⟩,_,_,_,⟨_,gC_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1492232*H-2507768*a-107903*i-426875*m+1250057*x0-2115285*xC+3823*y-6269420*ρ+4199995*τ-11839363:=by clear * - bad0;omega
 linarith
theorem bxSone1k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3823*(y)-1692227*(τ)+2115285*(ucQ76 1 τ)+107903*(i)+426875*(m)-1250057*((a%2))+11839362:=by
 have hL:=bxLone1k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone0 s dv info lev)
 linarith only[hL]
theorem bxLone1k1 (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ) (hh:bxHone1 H a i m t x0 x1 x2 xC y ρ τ φ) :
 0<=1492232*H+2507768*a+107903*i+426875*m-1250057*x0+2115285*xC-3823*y+6269420*ρ-4199995*τ+5727531:=by
 obtain ⟨⟨_,f4_1⟩,f5,_,f7,f9,f10,⟨_,f11_1⟩,f13,f14,f15,⟨_,f18_1⟩,_,_,f22,f25,⟨_,gC_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1492232*H-2507768*a-107903*i-426875*m+1250057*x0-2115285*xC+3823*y-6269420*ρ+4199995*τ-5727532:=by clear * - bad0;omega
 rcases f25 with f25|⟨f25,f25_1⟩<;>[(rcases f22 with f22|f22|f22<;>linarith);linarith]
theorem bxSone1k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3823*(y)-1692227*(τ)+2115285*(ucQ76 1 τ)+107903*(i)+426875*(m)-1250057*((a%2))+5727531:=by
 have hL:=bxLone1k1 _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone1 s dv info lev)
 linarith only[hL]
theorem bxLone1k2 (H a i m t x0 x1 x2 xA xC y ρ τ φ:ℤ) (hh:bxHone2 H a i m t x0 x1 x2 xA xC y ρ τ φ) :
 0<=1492232*H+2507768*a+107903*i+426875*m-1250057*x0-38338*xA+2115285*xC-3823*y+6269420*ρ-4199995*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,f7,f9,f10,f13,f14,f15,f16,⟨f18,f18_1⟩,f19,f20,f23,f25,f26,⟨f111,f111_1⟩,f112,_,⟨g1,_⟩,⟨_,g2_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1492232*H-2507768*a-107903*i-426875*m+1250057*x0+38338*xA-2115285*xC+3823*y-6269420*ρ+4199995*τ-1:=by clear * - bad0;omega
 rcases f23 with f23|f23<;>[(rcases f20 with f20|f20|f20|f20<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>linarith)])])]);linarith]);(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>[(cases bpT t 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT ρ 1<;>linarith)]);(cases bpT ρ 1<;>linarith)]);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>linarith)])])]);linarith]);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>linarith)])]);linarith])]);(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>[(cases bpT t 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT ρ 1<;>linarith)]);(cases bpT ρ 1<;>linarith)])]
theorem bxSone1k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3823*(y)-1692227*(τ)+2115285*(ucQ76 1 τ)+107903*(i)+426875*(m)-1250057*((a%2))-38338*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have hL:=bxLone1k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone2 s dv info lev)
 linarith only[hL]
theorem bxLone1k3 (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ) (hh:bxHone3 H a i m t x0 x1 x2 xC y ρ τ φ) :
 0<=1492232*H+2507768*a+107903*i+426875*m-1250057*x0+2115285*xC-3823*y+6269420*ρ-4199995*τ-393693:=by
 obtain ⟨f9,f10,f13,f14,f15,f16,⟨_,f18_1⟩,_,⟨g1,_⟩,⟨_,g3_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1492232*H-2507768*a-107903*i-426875*m+1250057*x0-2115285*xC+3823*y-6269420*ρ+4199995*τ+393692:=by clear * - bad0;omega
 linarith
theorem bxSone1k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3823*(y)-1692227*(τ)+2115285*(ucQ76 1 τ)+107903*(i)+426875*(m)-1250057*((a%2))-393693:=by
 have hL:=bxLone1k3 _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone3 s dv info lev)
 linarith only[hL]
theorem bxLone1k4 (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ) (hh:bxHone4 H a i m t x0 x1 x2 x3 xC y ρ τ φ) :
 0<=1492232*H+2507768*a+107903*i+426875*m-1250057*x0+2115285*xC-3823*y+6269420*ρ-4199995*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f23,f29,f30,⟨f111,_⟩,f112,⟨gC,gC_1⟩,⟨g1,g1_1⟩,⟨_,g2_1⟩,⟨_,g4_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1492232*H-2507768*a-107903*i-426875*m+1250057*x0-2115285*xC+3823*y-6269420*ρ+4199995*τ-1:=by clear * - bad0;omega
 rcases f30 with f30|f30|f30<;>[(cases bpT ρ 1<;>[(rcases f23 with f23|f23|f23|⟨f23,f23_1⟩<;>[linarith;(cases bpT H 1<;>[(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>linarith)]);(rcases f19 with f19|f19<;>[linarith;(cases bpT a 2<;>[(cases bpT τ 1<;>linarith);(cases bpT x1 1<;>linarith)])])]);(cases bpT x1 1<;>linarith);linarith]);(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x3 1<;>[(cases bpT t 1<;>[linarith;(rcases f23 with f23|f23|f23|⟨f23,f23_1⟩<;>[linarith;(rcases f19 with f19|f19<;>[linarith;(cases bpT xC 3<;>linarith)]);linarith;linarith])]);linarith]);linarith])]);(rcases f20 with f20|f20|f20<;>[linarith;(rcases f19 with f19|f19<;>[(cases bpT t 1<;>[linarith;(rcases f29 with f29|f29|f29<;>linarith)]);linarith]);(rcases f19 with f19|f19<;>[(cases bpT ρ 0<;>[(cases bpT x3 0<;>[(cases bpT a 3<;>[linarith;(cases bpT ρ (-1)<;>[(cases bpT a 6<;>[linarith;(cases bpT x1 3<;>linarith)]);linarith])]);linarith]);linarith]);(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>linarith)])])])]);(rcases f20 with f20|f20|f20<;>[linarith;(rcases f19 with f19|f19<;>[(cases bpT t 1<;>[linarith;(rcases f29 with f29|f29|f29<;>linarith)]);linarith]);(rcases f19 with f19|f19<;>[(cases bpT ρ 0<;>linarith);(cases bpT t 1<;>linarith)])])]
theorem bxSone1k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3823*(y)-1692227*(τ)+2115285*(ucQ76 1 τ)+107903*(i)+426875*(m)-1250057*((a%2))+0:=by
 have hL:=bxLone1k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone4 s dv info lev)
 linarith only[hL]
theorem bxCone1 {j:ℕ} (lev:True) :
 uAC676 ⟨313471,1492232,0,-3823,-1692227,2115285,0⟩ bxRone1 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 .have v:=bxSone1k0 s div info lev
  norm_num [bxRone1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSone1k1 s div info lev
  norm_num [bxRone1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSone1k2 s div info lev
  by_cases ap : (1:ℤ)<= a <;> norm_num [bxRone1,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=bxSone1k3 s div info lev
  norm_num [bxRone1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSone1k4 s div info lev
  norm_num [bxRone1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bxEone1 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:bxRone1.total
  ((⟨313471,1492232,0,-3823,-1692227,2115285,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bxRone1
   4199995 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bxRone1,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
def bxRdeep0 : Rate:=⟨5761439,2880727,4477129,1015240,107903,728414,22467⟩
theorem bxLdeep3k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) (hh:bxHdeep1 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ) :
 0<=2533632*H+1466368*a+107903*i+22467*m-1015240*x0+3596438*xC-399113*y+3678920*ρ-3999982*τ+2880727:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,f17,f18,⟨f19,f19_1⟩,f20,f21,f22,f26,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f35,f35_1⟩,f42,f43,f97,⟨f111,_⟩,_,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g3,_⟩,_,⟨g7,g7_1⟩,⟨g8,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-2533632*H-1466368*a-107903*i-22467*m+1015240*x0-3596438*xC+399113*y-3678920*ρ+3999982*τ-2880728:=by clear * - bad0;omega
 rcases f26 with f26|⟨f26,f26_1⟩<;>[(rcases f21 with f21|f21|f21|f21<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT x1 2<;>[(cases bpT x4 1<;>[(cases bpT x5 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT ρ 0<;>linarith)])]);linarith]);(cases bpT x6 1<;>[linarith;(cases bpT x3 2<;>[linarith;(cases bpT x4 2<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x3 3<;>[linarith;(cases bpT x1 5<;>[linarith;(cases bpT x4 3<;>[linarith;(cases bpT x5 7<;>[linarith;(cases bpT ρ (-5)<;>linarith)])])])])])])])])])]);linarith]);(rcases f42 with f42|f42|f42|f42|f42|f42|f42|f42<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(cases bpT x1 1<;>[(cases bpT x6 0<;>[linarith;(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);(cases bpT x2 1<;>linarith)]);(cases bpT x3 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x2 1<;>linarith)])])])]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x2 3<;>linarith);linarith])]);(cases bpT x3 0<;>[linarith;(cases bpT x4 1<;>linarith)]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);linarith;linarith])])]);(cases bpT x5 4<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])])])]);(cases bpT x3 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT xC 1<;>linarith)])]);(cases bpT x4 1<;>linarith)]);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(cases bpT x6 0<;>[linarith;(cases bpT x2 2<;>[(cases bpT x3 1<;>[linarith;(cases bpT x5 2<;>[linarith;(cases bpT x6 1<;>[linarith;(cases bpT τ 2<;>linarith)])])]);linarith])])]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);linarith;linarith])])]);(cases bpT x5 4<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])])])])])]);(cases bpT x3 0<;>[(rcases f17 with f17|f17|f17<;>linarith);(cases bpT x4 1<;>linarith)]);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>[linarith;(cases bpT x5 3<;>[linarith;(cases bpT xC 1<;>linarith)])])])]);(cases bpT x5 4<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])])]);linarith;linarith])]);(cases bpT x1 1<;>[(cases bpT x5 0<;>[linarith;(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);(cases bpT x2 1<;>linarith)]);(cases bpT x3 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x2 1<;>linarith)])])])]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x2 3<;>linarith);linarith])]);(cases bpT x3 0<;>[linarith;(cases bpT x4 1<;>linarith)]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);linarith;linarith])])]);(cases bpT x5 4<;>[linarith;(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])])]);(cases bpT x3 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x5 0<;>[linarith;(cases bpT xC 1<;>linarith)])]);(cases bpT x4 1<;>linarith)]);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT x6 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x2 2<;>linarith)]);(cases bpT x2 1<;>linarith)]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);linarith;linarith])])]);(cases bpT x5 4<;>[linarith;(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])])])])]);(cases bpT x3 0<;>[(rcases f17 with f17|f17|f17<;>linarith);(cases bpT x4 1<;>linarith)]);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>[linarith;(cases bpT x5 3<;>[linarith;(cases bpT x6 2<;>linarith)])])])]);(cases bpT x5 4<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])]);linarith;linarith])])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x6 0<;>[linarith;(cases bpT ρ 0<;>linarith)]);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(cases bpT x1 1<;>[(cases bpT x6 0<;>[linarith;(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);(cases bpT x2 1<;>linarith)]);(cases bpT x3 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x2 1<;>linarith)])])])]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x2 3<;>linarith);linarith])]);(cases bpT x3 0<;>[linarith;(cases bpT x4 1<;>linarith)]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);linarith;linarith])])]);(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])])]);(cases bpT x3 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT xC 1<;>linarith)])]);(cases bpT x4 1<;>linarith)]);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(cases bpT x5 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)]);(cases bpT xC 1<;>[(cases bpT x3 1<;>[linarith;(cases bpT x6 1<;>[linarith;(cases bpT τ 2<;>linarith)])]);(cases bpT τ 3<;>linarith)])])]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);linarith;linarith])])]);(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])])])])]);(cases bpT x3 0<;>[(rcases f17 with f17|f17|f17<;>linarith);(cases bpT x4 1<;>linarith)]);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>[linarith;(cases bpT xC 1<;>linarith)])])]);(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])]);linarith;linarith])]);(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);(cases bpT ρ 1<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>[(cases bpT x6 0<;>[linarith;(cases bpT x2 1<;>linarith)]);linarith]);(cases bpT x2 3<;>[linarith;(cases bpT x3 (-4)<;>[(cases bpT x6 (-2)<;>[(rcases f18 with f18|f18|f18<;>linarith);linarith]);linarith])]);linarith])])]);(cases bpT x1 1<;>[(cases bpT x4 1<;>linarith);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x2 3<;>[linarith;(cases bpT t 2<;>[(cases bpT x4 1<;>linarith);(cases bpT x1 2<;>linarith)])]);linarith])]);(cases bpT x3 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 1<;>linarith)]);(cases bpT x4 1<;>linarith)]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);linarith;linarith])])]);(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])]);(cases bpT x3 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 1<;>[linarith;(cases bpT xC 1<;>[linarith;(cases bpT x2 2<;>linarith)])])]);(cases bpT x4 1<;>linarith)]);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(cases bpT x2 2<;>[(cases bpT x3 1<;>[linarith;(cases bpT τ 2<;>linarith)]);(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x2 3<;>linarith);linarith])])]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);linarith;linarith])])]);(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])])])]);(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>[(cases bpT x4 1<;>linarith);linarith]);(cases bpT x2 3<;>[linarith;(cases bpT t 2<;>[(cases bpT x4 1<;>linarith);(cases bpT x1 2<;>linarith)])]);linarith]);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>[linarith;(cases bpT x6 2<;>linarith)])])]);(cases bpT x1 4<;>[(cases bpT t 4<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])]);linarith;linarith])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT x1 2<;>[(cases bpT x4 1<;>[(cases bpT x5 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT ρ 0<;>linarith)])]);linarith]);(cases bpT x6 1<;>[linarith;(cases bpT x3 2<;>[linarith;(cases bpT x4 2<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x3 3<;>[linarith;(cases bpT x1 5<;>[linarith;(cases bpT x4 3<;>[linarith;(cases bpT x5 7<;>[linarith;(cases bpT ρ (-5)<;>linarith)])])])])])])])])])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;linarith;(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT x5 4<;>linarith);(cases bpT x1 5<;>[linarith;(cases bpT t 6<;>[(cases bpT x4 3<;>linarith);(cases bpT x1 6<;>[linarith;(cases bpT t 7<;>[linarith;(cases bpT x1 7<;>[linarith;(cases bpT t 8<;>linarith)])])])])])])])])]);(cases bpT x4 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT x3 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT x5 4<;>linarith);(cases bpT x1 5<;>[linarith;(cases bpT t 6<;>[(cases bpT x4 3<;>linarith);(cases bpT x1 6<;>[linarith;(cases bpT t 7<;>[linarith;(cases bpT x1 7<;>[linarith;(cases bpT t 8<;>linarith)])])])])])])])])])])]);(cases bpT x4 1<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT x5 4<;>linarith);(cases bpT x1 5<;>[linarith;(cases bpT t 6<;>[(cases bpT x4 3<;>linarith);(cases bpT x1 6<;>[linarith;(cases bpT t 7<;>[linarith;(cases bpT x1 7<;>[linarith;(cases bpT t 8<;>linarith)])])])])])])]);linarith;linarith])])])])]);(cases bpT x2 1<;>[linarith;(rcases f42 with f42|f42|f42|f42|f42|f42|f42|f42<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x5 0<;>[linarith;(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;linarith;(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT x5 4<;>linarith);(cases bpT x1 5<;>[linarith;(cases bpT t 6<;>[(cases bpT x4 3<;>linarith);(cases bpT x1 6<;>[linarith;(cases bpT t 7<;>[linarith;(cases bpT x1 7<;>[linarith;(cases bpT t 8<;>linarith)])])])])])])])])]);(cases bpT x4 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT x6 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT x5 4<;>linarith);(cases bpT x1 5<;>[linarith;(cases bpT t 6<;>[(cases bpT x4 3<;>linarith);(cases bpT x1 6<;>[linarith;(cases bpT t 7<;>[linarith;(cases bpT x1 7<;>[linarith;(cases bpT t 8<;>linarith)])])])])])])])])])])]);(cases bpT x4 1<;>linarith);(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[linarith;(cases bpT x1 5<;>[linarith;(cases bpT t 6<;>[(cases bpT x4 3<;>linarith);(cases bpT x1 6<;>[linarith;(cases bpT t 7<;>[linarith;(cases bpT x1 7<;>[linarith;(cases bpT t 8<;>linarith)])])])])])])])]);linarith;linarith])])])]);(cases bpT t 1<;>[(cases bpT x3 0<;>linarith);(cases bpT x1 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;linarith;(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT ρ (-1)<;>[linarith;(cases bpT x3 2<;>linarith)]);(cases bpT x1 5<;>[linarith;(cases bpT t 6<;>[(cases bpT x4 3<;>linarith);(cases bpT x1 6<;>[linarith;(cases bpT t 7<;>[linarith;(cases bpT x1 7<;>[linarith;(cases bpT t 8<;>linarith)])])])])])])])])]);(cases bpT x4 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT x3 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT ρ (-1)<;>[linarith;(cases bpT x3 2<;>linarith)]);(cases bpT x1 5<;>[linarith;(cases bpT t 6<;>[(cases bpT x4 3<;>linarith);(cases bpT x1 6<;>[linarith;(cases bpT t 7<;>[linarith;(cases bpT x1 7<;>[linarith;(cases bpT t 8<;>linarith)])])])])])])])])])])]);(cases bpT x4 1<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT ρ (-1)<;>[linarith;(cases bpT x3 2<;>linarith)]);(cases bpT x1 5<;>[linarith;(cases bpT t 6<;>[(cases bpT x4 3<;>linarith);(cases bpT x1 6<;>[linarith;(cases bpT t 7<;>[linarith;(cases bpT x1 7<;>[linarith;(cases bpT t 8<;>linarith)])])])])])])]);linarith;linarith])])])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x5 1<;>[(cases bpT x6 0<;>[linarith;(cases bpT x1 1<;>[(cases bpT ρ 0<;>linarith);linarith])]);(cases bpT x4 1<;>[linarith;(cases bpT x3 2<;>linarith)])]);linarith])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f42 with f42|f42|f42|f42|f42|f42|f42|f42<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x4 1<;>linarith)])])]
theorem bxSdeep3k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2<= j) :
 0<=183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(ucQ76 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))+2880727:=by
 have hL:=bxLdeep3k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFdeep1 s dv info lev)
 linarith only[hL]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
