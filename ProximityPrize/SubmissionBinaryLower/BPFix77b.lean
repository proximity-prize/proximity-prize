import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.MoreEdge72row15_72275
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def bxHj10 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) : Prop:=
  ((0<= x0/\0<=-x0+1))/\
  ((0<= a-x0))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= a))/\
  ((0<= τ))/\
  ((0<= i))/\
  ((0<= m))/\
  ((0<=-2*x1+τ/\0<=2*x1-τ))/\
  ((0<= H+1))/\
  ((0<=8*a+20*ρ-8*τ+12))/\
  ((0<= xC))/\
  ((0<= xC-τ+2))/\
  ((0<= y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<= y-1))/\
  ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ+13))/\
  ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16))/\
  ((0<= t-2*x2/\0<=-t+2*x2+1))/\
  ((0<= t-2*x2+φ))/\
  ((0<= φ+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<= a+2*y+ρ-6*τ+φ+1)\/(0<= y-4*τ+φ+1)\/(0<= a+y+ρ-2*τ+φ))/\
  ((0<= a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+16)\/(0<=-3*H+7*a+20*ρ-24*τ+13)\/(0<=5*a+20*ρ-40*τ+20))/\
  ((0<= a-x0-2*x5/\0<=-a+x0+2*x5))/\
  ((0<= a-2*x5/\0<=-a+2*x5+1))
theorem bxFj10 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
  bxHj10 H a i m t (a%2) (τ/2) (t/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have floor0:=info.floor.second lev
 have f4 : 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5 : 0<= a-(a%2):=by clear * - ha;omega
 have f6 : 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0<= a:=by clear * - ha;omega
 have f8 : 0<= τ:=by clear * - ht;omega
 have f9 : 0<= i:=by clear * - hn;omega
 have f10 : 0<= m:=by clear * - mn;omega
 have f11 : 0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear * - dv;omega
 have f13 : 0<= H+1:=by clear * - mh;omega
 have f14 : 0<=(8*a+20*ρ-8*τ)+12:=by clear * - d;omega
 have f15 : 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear * - pol;omega
 have f23 : 0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear * - pol;omega
 have f26 : 0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have f27 : 0<= φ+t-2*(t/2):=by clear * - floor0;omega
 have f28 : 0<= φ+1:=by clear * - floor0;omega
 have f39 : 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<= φ+(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f113 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f116 : 0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by
  have hp0 (h:0<τ):=s.uv5 (by decide) h
  norm_num [ubQ.uhx,ubQ.ufX] at hp0
  clear * - hp0;omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g6 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 unfold bxHj10
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .clear * - f22;omega
 .clear * - f23;omega
 .clear * - f26;omega
 .clear * - f27;omega
 .clear * - f28;omega
 .clear * - f39;omega
 .clear * - f113;omega
 .clear * - f116;omega
 .clear * - g1;omega
 .clear * - g6;omega
def bxHj11 (H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ:ℤ) : Prop:=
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
  ((0<= y/\0<=-y+1))/\
  ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<= y-1))/\
  ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0<=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15))/\
  ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
  ((0<=7*a+20*ρ-8*τ+11)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
  ((0<=8*a+20*ρ-8*τ+7)\/(0<= H-a-1/\0<= τ-1))/\
  ((0<=8*a+20*ρ-8*τ+3)\/(0<=-8*a-20*ρ+8*τ-5)\/(0<= τ-1)\/(0<=-τ-1)\/(0<= a-8)\/(0<=-a+6)\/(0<= H-5))/\
  ((0<= a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
  ((0<= t-2*x5/\0<=-t+2*x5+1))/\
  ((0<= t-2*x5+φ))/\
  ((0<= φ+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<= a+2*y+ρ-6*τ+φ+1)\/(0<= y-4*τ+φ+1)\/(0<= a+y+ρ-2*τ+φ))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<=-τ+3)\/(0<= τ-5)\/(0<= xC-τ))/\
  ((0<=2*x2-τ/\0<=-2*x2+τ))/\
  ((0<= a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<= a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<= a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ+1))/\
  ((0<= t-2*x5/\0<=-t+2*x5+1))
theorem bxFj11 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
  bxHj11 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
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
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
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
 have f13 : 0<= H+1:=by clear * - mh;omega
 have f14 : 0<=(8*a+20*ρ-8*τ)+8:=by clear * - d;omega
 have f15 : 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear * - hp;omega
 have f23 : 0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear * - pol;omega
 have f24 : 0<=(8*a+20*ρ-8*τ)-a+11\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear * - pol;omega
 have f26 : 0<=(8*a+20*ρ-8*τ)+7\/0<= H-a-1/\0<= τ-1:=by clear * - d pos;omega
 have f27 : 0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<= τ-(1)\/0<=(-1)-τ\/0<= a-(8)\/0<=(6)-a\/0<= H-5:=by clear * - first;omega
 have f31 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear * - ze;omega
 have f32 : 0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have f33 : 0<= φ+t-2*(t/2):=by clear * - floor0;omega
 have f34 : 0<= φ+1:=by clear * - floor0;omega
 have f45 : 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<= φ+(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f111 : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f104 : 0<=3-τ\/0<= τ-5\/0<=(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have gdv : τ = 2*(τ/2):=by clear * - dv;omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g2 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 have g4 : 0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear * -;omega
 have g5 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear * -;omega
 have g6 : 0<= t-2*(t/2)/\0<=1-(t-2*(t/2)):=by clear * -;omega
 unfold bxHj11
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .clear * - f21;omega
 .clear * - f23;omega
 .clear * - f24;omega
 .clear * - f26;omega
 .clear * - f27;omega
 .clear * - f31;omega
 .clear * - f32;omega
 .clear * - f33;omega
 .clear * - f34;omega
 .clear * - f45;omega
 .clear * - f111;omega
 .clear * - f104;omega
 .clear * - gdv;omega
 .clear * - g1;omega
 .clear * - g2;omega
 .clear * - g4;omega
 .clear * - g5;omega
 .clear * - g6;omega
def bxHj12 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ:ℤ) : Prop:=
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
  ((0<=8*a+20*ρ-8*τ-1)\/(0<=-τ)\/(0<= H-a-1))/\
  ((0<= a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ))/\
  ((0<= t-2*x4/\0<=-t+2*x4+1))/\
  ((0<= t-2*x4+φ))/\
  ((0<= φ+1))/\
  ((0<= a+t-2*x5+y+ρ-2*τ/\0<=-a-t+2*x5-y-ρ+2*τ+1))/\
  ((0<= t+x5-2*x6/\0<=-t-x5+2*x6+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+t+y+ρ-2*τ)\/(0<=-a-t+2*x5-y-ρ+2*τ))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<= a+2*y+ρ-6*τ+φ+1)\/(0<= y-4*τ+φ+1)\/(0<= a+y+ρ-2*τ+φ))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<=2*x2-τ/\0<=-2*x2+τ))/\
  ((0<= a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<= a-2*x1/\0<=-a+2*x1+1))/\
  ((0<= t-2*x4/\0<=-t+2*x4+1))/\
  ((0<= t+x5-2*x6/\0<=-t-x5+2*x6+1))
theorem bxFj12 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
  bxHj12 H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (((a+y+ρ-2*τ+t)/2+t)/2) (τ/4) (if (1:ℤ)<= a then (1:ℤ) else 0) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f3 : 0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4 : 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5 : 0<= a-(a%2):=by clear * - ha;omega
 have f6 : 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0<= a:=by clear * - ha;omega
 have f8 : 0<= τ:=by clear * - ht;omega
 have f9 : 0<= i:=by clear * - hn;omega
 have f10 : 0<= m:=by clear * - mn;omega
 have f11 : 0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear * - dv;omega
 have f13 : 0<= H:=by clear * - mh;omega
 have f14 : 0<=(8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15 : 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear * - hp;omega
 have f22 : 0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=by clear * - pol;omega
 have f26 : 0<=-a/\0<=-(if (1:ℤ)<= a then (1:ℤ) else 0)\/0<= a-1/\0<=(if (1:ℤ)<= a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<= a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f27 : 0<=1-(if (1:ℤ)<= a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f28 : 0<=(8*a+20*ρ-8*τ)-1\/0<=-τ\/0<= H-a-1:=by clear * - pos d;omega
 have f35 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear * - ze;omega
 have f36 : 0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have f37 : 0<= φ+t-2*(t/2):=by clear * - floor0;omega
 have f38 : 0<= φ+1:=by clear * - floor0;omega
 have f39 : 0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f42 : 0<=(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have f48 : 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f49 : 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<= φ+(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f111 : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have gdv : τ = 2*(τ/2):=by clear * - dv;omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g2 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 have g5 : 0<= t-2*(t/2)/\0<=1-(t-2*(t/2)):=by clear * -;omega
 have g7 : 0<=((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)):=by clear * -;omega
 unfold bxHj12
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .clear * - f28;omega
 .clear * - f35;omega
 .clear * - f36;omega
 .clear * - f37;omega
 .clear * - f38;omega
 .clear * - f39;omega
 .clear * - f42;omega
 .clear * - f48;omega
 .clear * - f49;omega
 .clear * - f111;omega
 .clear * - gdv;omega
 .clear * - g1;omega
 .clear * - g2;omega
 .clear * - g5;omega
 .clear * - g7;omega
def bxHj13 (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) : Prop:=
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
  ((0<= φ+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<= a+2*y+ρ-6*τ+φ+1)\/(0<= y-4*τ+φ+1)\/(0<= a+y+ρ-2*τ+φ))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= τ))/\
  ((0<= a-2*x2+y+ρ-2*τ/\0<=-a+2*x2-y-ρ+2*τ))/\
  ((0<=-τ+3)\/(0<= τ-5)\/(0<= xC-τ))/\
  ((0<=4*x3-xC/\0<=-4*x3+xC))/\
  ((0<= a-x0-2*x4/\0<=-a+x0+2*x4))/\
  ((0<=-4*x3+τ/\0<=4*x3-τ+3))/\
  ((0<= a-2*x4/\0<=-a+2*x4+1))
theorem bxFj13 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
  bxHj13 H a i m t (a%2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.second lev
 have f6 : 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear * - tt0;omega
 have f9 : 0<= i:=by clear * - hn;omega
 have f10 : 0<= m:=by clear * - mn;omega
 have f11 : 0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear * - dv;omega
 have f13 : 0<= H:=by clear * - mh;omega
 have f14 : 0<=(8*a+20*ρ-8*τ)-16:=by clear * - d;omega
 have f15 : 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f16 : 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have f19 : 0<= y/\0<=1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0<= a-1/\0<=-(a-1):=by clear * - sim;omega
 have f27 : 0<= φ+1:=by clear * - floor0;omega
 have f38 : 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<= φ+(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f111 : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f112 : 0<= τ:=by exact s.ht
 have f113 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have f104 : 0<=3-τ\/0<= τ-5\/0<=(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear * - hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have gC : (ucQ76 2 τ) = 4*(τ/4):=by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g4 : 0<= τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=by clear * -;omega
 have g5 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 unfold bxHj13
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .clear * - f27;omega
 .clear * - f38;omega
 .clear * - f111;omega
 .clear * - f112;omega
 .clear * - f113;omega
 .clear * - f104;omega
 .clear * - gC;omega
 .clear * - g1;omega
 .clear * - g4;omega
 .clear * - g5;omega
def bxHj14 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) : Prop:=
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
  ((0<= y/\0<=-y+1))/\
  ((0<=-τ)\/(0<=-y))/\
  ((0<=-τ)\/(0<=8*a+20*ρ-8*τ-1)\/(0<=-x0)\/(0<=-ρ-2/\0<=3*a-8*τ))/\
  ((0<=8*a+20*ρ-8*τ-1)\/(0<= τ-1)\/(0<=-a))/\
  ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0<=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ))/\
  ((0<= a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
  ((0<= t-2*x5/\0<=-t+2*x5+1))/\
  ((0<= t-2*x5+φ))/\
  ((0<= φ+1))/\
  ((0<= a+t-2*x6+y+ρ-2*τ/\0<=-a-t+2*x6-y-ρ+2*τ+1))/\
  ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<= a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<= a+2*y+ρ-6*τ+φ+1)\/(0<= y-4*τ+φ+1)\/(0<= a+y+ρ-2*τ+φ))/\
  ((0<=-H-a+2*t-y/\0<= H+a-2*t+y))/\
  ((0<= a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
  ((0<=4*x7-xC/\0<=-4*x7+xC))/\
  ((0<= a-x0-2*x1/\0<=-a+x0+2*x1))/\
  ((0<= a-2*x1/\0<=-a+2*x1+1))/\
  ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
  ((0<= a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ+1))/\
  ((0<= t-2*x5/\0<=-t+2*x5+1))/\
  ((0<=-4*x7+τ/\0<=4*x7-τ+3))
theorem bxFj14 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
  bxHj14 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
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
 have f19 : 0<= y/\0<=1-y:=by clear * - yl yh;omega
 have f20 : 0<=-τ\/0<=-y:=by clear * - yu;omega
 have f24 : 0<=-τ\/0<=(8*a+20*ρ-8*τ)-1\/0<=-(a%2)\/0<=-ρ-2/\0<=3*a-8*τ:=by clear * - pos d;omega
 have f30 : 0<=(8*a+20*ρ-8*τ)-1\/0<= τ-1\/0<=-a:=by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f31 : 0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear * - ext0;omega
 have f33 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear * - ze;omega
 have f34 : 0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have f35 : 0<= φ+t-2*(t/2):=by clear * - floor0;omega
 have f36 : 0<= φ+1:=by clear * - floor0;omega
 have f37 : 0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f47 : 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<= φ+(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:uiu a ρ τ y t
  .have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f111 : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear * - xx;omega
 have f113 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear * - xx;omega
 have gC : (ucQ76 2 τ) = 4*(τ/4):=by have gq:=s.ht; clear * - dv gq; unfold ucQ76 ucQ; split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear * -;omega
 have g2 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear * -;omega
 have g4 : 0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear * -;omega
 have g5 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear * -;omega
 have g6 : 0<= t-2*(t/2)/\0<=1-(t-2*(t/2)):=by clear * -;omega
 have g8 : 0<= τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=by clear * -;omega
 unfold bxHj14
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .clear * - f19;omega
 .clear * - f20;omega
 .clear * - f24;omega
 .clear * - f30;omega
 .clear * - f31;omega
 .clear * - f33;omega
 .clear * - f34;omega
 .clear * - f35;omega
 .clear * - f36;omega
 .clear * - f37;omega
 .clear * - f47;omega
 .clear * - f111;omega
 .clear * - f113;omega
 .clear * - gC;omega
 .clear * - g1;omega
 .clear * - g2;omega
 .clear * - g4;omega
 .clear * - g5;omega
 .clear * - g6;omega
 .clear * - g8;omega
def bxRj10 : Rate:=⟨11839362,1850984,393693,611756,107903,38338,426875⟩
theorem bxLj10k0 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bxHj10 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=925496*H+3074504*a+107903*i+426875*m-611756*x0+384310*y+7686260*ρ-4199993*τ+1850978*φ+11839362:=by
 obtain ⟨⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,_,f9,f10,_,f13,f14,_,_,⟨f19,f19_1⟩,f20,_,f23,_,_,f28,f39,_,f116,_,_⟩:=hh
 by_contra! bad0
 have bad : 0<=-925496*H-3074504*a-107903*i-426875*m+611756*x0-384310*y-7686260*ρ+4199993*τ-1850978*φ-11839363:=by clear * - bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(rcases f23 with f23|f23|f23<;>[linarith;(rcases f39 with f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f116 with f116|f116|f116|f116<;>linarith);linarith;linarith;linarith;linarith;(rcases f116 with f116|f116|f116|f116<;>linarith)]);(rcases f39 with f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39<;>linarith)])]
theorem bxSj10k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125489*(τ)+1850978*(φ)+107903*(i)+426875*(m)-611756*((a%2))+11839362:=by
 have hL:=bxLj10k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFj10 s dv info lev)
 linarith only[hL]
theorem bxLj10k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ:ℤ) (hh:bxHj11 H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ) :
 0<=925496*H+3074504*a+107903*i+426875*m-611756*x0+384310*y+7686260*ρ-4199993*τ+1850978*φ+1850984:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,_,f16,⟨f19,f19_1⟩,f20,f21,f23,f24,f26,f27,⟨f31,f31_1⟩,⟨f32,f32_1⟩,f33,f34,f45,⟨f111,_⟩,f104,⟨gdv,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g4,_⟩,⟨g5,_⟩,⟨_,g6_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-925496*H-3074504*a-107903*i-426875*m+611756*x0-384310*y-7686260*ρ+4199993*τ-1850978*φ-1850985:=by clear * - bad0;omega
 rcases f26 with f26|⟨f26,f26_1⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x5 0<;>[linarith;(cases bpT ρ (-1)<;>[(rcases f24 with f24|f24<;>[(cases bpT x1 2<;>[linarith;(cases bpT x5 1<;>[linarith;(rcases f27 with f27|f27|f27|f27|f27|f27|f27<;>[(cases bpT x3 (-1)<;>[(cases bpT a 8<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT x5 2<;>[linarith;(cases bpT ρ (-4)<;>[(cases bpT x3 (-2)<;>[(cases bpT x5 3<;>linarith);linarith]);(cases bpT x1 5<;>[(cases bpT x4 3<;>linarith);(cases bpT t 5<;>linarith)])])])])]);(cases bpT x0 1<;>linarith)]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 3<;>[linarith;(cases bpT ρ (-2)<;>linarith)])]);linarith;linarith;(cases bpT x1 4<;>[linarith;(cases bpT x5 2<;>[linarith;(cases bpT ρ (-4)<;>[(cases bpT x3 (-2)<;>[(cases bpT x5 3<;>linarith);linarith]);(cases bpT x1 5<;>[(cases bpT x4 3<;>linarith);(cases bpT t 5<;>linarith)])])])]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 3<;>[linarith;(cases bpT ρ (-2)<;>linarith)])]);linarith])])]);(cases bpT t 4<;>[linarith;(cases bpT x5 2<;>linarith)])]);(cases bpT x3 0<;>[(cases bpT a 2<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x4 1<;>linarith)])]);linarith])])]);(rcases f23 with f23|f23|f23<;>[linarith;(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT t 2<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>[linarith;(cases bpT x2 1<;>linarith)]);(cases bpT τ 2<;>[(cases bpT x2 1<;>linarith);linarith])]);(cases bpT x5 1<;>[linarith;(cases bpT xC 1<;>[(cases bpT H 1<;>[(cases bpT x1 2<;>linarith);(cases bpT x1 2<;>linarith)]);(cases bpT τ 3<;>[(cases bpT H 1<;>[(cases bpT x1 2<;>linarith);(cases bpT x1 2<;>linarith)]);(cases bpT x2 2<;>linarith)])])])]);(cases bpT x2 1<;>linarith);linarith]);(cases bpT x2 1<;>linarith);linarith;(rcases f21 with f21|f21|f21|f21<;>linarith);linarith;(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT x4 1<;>[(cases bpT t 2<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>linarith);linarith]);linarith]);linarith]);(cases bpT x2 1<;>linarith);linarith])]);(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x5 2<;>[(cases bpT x1 2<;>[(cases bpT t 2<;>linarith);(cases bpT x3 0<;>linarith)]);(cases bpT ρ (-1)<;>[(rcases f104 with f104|f104|f104<;>[(cases bpT x2 2<;>[(cases bpT x5 3<;>linarith);linarith]);linarith;(cases bpT x2 2<;>[(cases bpT x5 3<;>linarith);linarith])]);linarith])])]);(cases bpT x2 1<;>[linarith;(cases bpT x5 0<;>[linarith;(cases bpT φ 2<;>[(cases bpT t 1<;>[linarith;(cases bpT ρ 1<;>[(cases bpT t 2<;>[linarith;(cases bpT x5 1<;>[linarith;(cases bpT φ 1<;>[(cases bpT t 3<;>[linarith;(cases bpT φ 0<;>[(cases bpT t 4<;>[linarith;(cases bpT x5 2<;>linarith)]);(cases bpT x5 2<;>[(cases bpT H 4<;>linarith);linarith])])]);(cases bpT H 2<;>linarith)])])]);linarith])]);(cases bpT ρ 1<;>linarith)])])]);(cases bpT x2 1<;>linarith);linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x4 1<;>[(cases bpT x5 2<;>[(cases bpT x3 0<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT ρ (-1)<;>linarith)])]);linarith])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x3 0<;>[(cases bpT x1 2<;>[linarith;(cases bpT x5 3<;>linarith)]);linarith])]);(cases bpT x2 1<;>[linarith;(cases bpT ρ 1<;>[(cases bpT x5 1<;>[linarith;(cases bpT φ 1<;>[(cases bpT t 3<;>[linarith;(cases bpT φ 0<;>[(cases bpT t 4<;>[linarith;(cases bpT x5 2<;>linarith)]);(cases bpT x5 2<;>[(cases bpT H 4<;>linarith);linarith])])]);(cases bpT t 3<;>linarith)])]);linarith])]);(cases bpT x2 1<;>linarith);linarith;linarith;(cases bpT x2 1<;>linarith)])])]
theorem bxSj10k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125489*(τ)+1850978*(φ)+107903*(i)+426875*(m)-611756*((a%2))+1850984:=by
 have hL:=bxLj10k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFj11 s dv info lev)
 linarith only[hL]
theorem bxLj10k2 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ:ℤ) (hh:bxHj12 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ) :
 0<=925496*H+3074504*a+107903*i+426875*m-611756*x0-38338*xA+384310*y+7686260*ρ-4199993*τ+1850978*φ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,_,_,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,f28,⟨f35,f35_1⟩,⟨f36,f36_1⟩,f37,f38,⟨f39,f39_1⟩,⟨f42,_⟩,f48,f49,⟨f111,_⟩,_,⟨g1,_⟩,⟨g2,g2_1⟩,⟨_,g5_1⟩,⟨_,g7_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-925496*H-3074504*a-107903*i-426875*m+611756*x0+38338*xA-384310*y-7686260*ρ+4199993*τ-1850978*φ-1:=by clear * - bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT t 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT x4 0<;>linarith);linarith]);(cases bpT x1 1<;>[(cases bpT ρ 0<;>[linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith)]);(cases bpT t 2<;>[(cases bpT x3 1<;>linarith);(cases bpT x1 2<;>[(cases bpT x4 1<;>linarith);(cases bpT t 3<;>[(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>linarith)])])])])])]);(rcases f28 with f28|f28|f28<;>[(rcases f21 with f21|f21|f21|f21<;>[linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x5 0<;>[linarith;(cases bpT ρ 1<;>linarith)]);(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT ρ 1<;>linarith);linarith;linarith;linarith;linarith])]);(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>linarith);(cases bpT x4 1<;>[linarith;(cases bpT x6 2<;>[(cases bpT x5 1<;>[(cases bpT x3 0<;>linarith);linarith]);(cases bpT x1 1<;>[linarith;(cases bpT x2 1<;>linarith)])])]);linarith;linarith;linarith;linarith]);(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>linarith);(cases bpT x4 1<;>[linarith;(cases bpT x1 1<;>[(cases bpT ρ 1<;>linarith);(cases bpT x5 2<;>linarith)])]);linarith;linarith;linarith;linarith])])]);linarith;linarith]);linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x3 0<;>[(cases bpT x4 1<;>linarith);linarith]);(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x3 0<;>[(cases bpT x5 0<;>[linarith;(cases bpT x4 1<;>linarith)]);linarith]);linarith;linarith;linarith;linarith])]);(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x1 2<;>linarith)]);(cases bpT x4 1<;>[linarith;(cases bpT x1 1<;>[(cases bpT ρ 1<;>linarith);(cases bpT τ 2<;>linarith)])]);linarith;linarith;linarith;linarith]);(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x1 2<;>linarith)]);(cases bpT x4 1<;>[linarith;(cases bpT x1 1<;>[(cases bpT ρ 1<;>linarith);(cases bpT x5 2<;>[linarith;(cases bpT ρ 0<;>linarith)])])]);linarith;linarith;linarith;linarith])])])])]
theorem bxSj10k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125489*(τ)+1850978*(φ)+107903*(i)+426875*(m)-611756*((a%2))-38338*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have hL:=bxLj10k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFj12 s dv info lev)
 linarith only[hL]
theorem bxLj10k3 (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) (hh:bxHj13 H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ) :
 0<=925496*H+3074504*a+107903*i+426875*m-611756*x0+384310*y+7686260*ρ-4199993*τ+1850978*φ-393693:=by
 obtain ⟨⟨f6,f6_1⟩,f9,f10,_,f13,f14,_,_,⟨f19,f19_1⟩,_,⟨f22,f22_1⟩,f27,f38,_,f112,_,_,_,⟨g1,_⟩,_,⟨_,g5_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-925496*H-3074504*a-107903*i-426875*m+611756*x0-384310*y-7686260*ρ+4199993*τ-1850978*φ+393692:=by clear * - bad0;omega
 rcases f38 with f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38<;>linarith
theorem bxSj10k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125489*(τ)+1850978*(φ)+107903*(i)+426875*(m)-611756*((a%2))-393693:=by
 have hL:=bxLj10k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFj13 s dv info lev)
 linarith only[hL]
theorem bxLj10k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) (hh:bxHj14 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ) :
 0<=925496*H+3074504*a+107903*i+426875*m-611756*x0+384310*y+7686260*ρ-4199993*τ+1850978*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,⟨f19,f19_1⟩,f20,f24,f30,f31,⟨f33,f33_1⟩,⟨f34,f34_1⟩,f35,f36,⟨f37,f37_1⟩,f47,⟨_,f111_1⟩,⟨f113,f113_1⟩,⟨gC,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,_,⟨g5,_⟩,⟨_,g6_1⟩,⟨g8,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-925496*H-3074504*a-107903*i-426875*m+611756*x0-384310*y-7686260*ρ+4199993*τ-1850978*φ-1:=by clear * - bad0;omega
 rcases f31 with f31|f31|f31<;>[(rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47<;>[(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x4 1<;>linarith)]);linarith;(cases bpT x4 1<;>linarith)])]);linarith;(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT x6 0<;>[linarith;(cases bpT x0 1<;>linarith)])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT τ 1<;>linarith)])])]);linarith;linarith;linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT τ 1<;>[(cases bpT x5 0<;>[linarith;(cases bpT ρ 0<;>[linarith;(cases bpT x4 1<;>linarith)])]);(rcases f20 with f20|f20<;>[linarith;(cases bpT x2 1<;>linarith)])]);(rcases f20 with f20|f20<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>linarith);linarith])]);(cases bpT x5 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);linarith])])]);(rcases f20 with f20|f20<;>[(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x4 1<;>linarith)]);linarith;(cases bpT x4 1<;>linarith)])]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>[(cases bpT x4 0<;>linarith);linarith]);linarith])]);(cases bpT x2 1<;>linarith);(cases bpT x4 0<;>linarith)])])]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT x6 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>[(cases bpT t 1<;>[linarith;(cases bpT τ 1<;>linarith)]);linarith]);linarith])])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT τ 1<;>linarith)])])]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT x6 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>linarith);linarith])])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT τ 1<;>linarith)])])]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT x6 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>linarith);linarith])])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT τ 1<;>linarith)])])]);(rcases f30 with f30|f30|f30<;>[(cases bpT x4 1<;>linarith);linarith;(cases bpT x4 1<;>linarith)])]);(rcases f30 with f30|f30|f30<;>[(cases bpT t 1<;>[(cases bpT x5 0<;>linarith);(cases bpT x1 1<;>[(rcases f20 with f20|f20<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x4 1<;>linarith)]);linarith]);(cases bpT x3 0<;>[(cases bpT x5 1<;>[linarith;(cases bpT ρ (-1)<;>[(cases bpT a 6<;>[linarith;(cases bpT x1 3<;>[linarith;(cases bpT x5 2<;>linarith)])]);linarith])]);linarith])])]);linarith;(cases bpT x5 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);linarith])])]);(rcases f30 with f30|f30|f30<;>[(cases bpT x4 1<;>[(cases bpT x5 0<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x3 0<;>[(cases bpT x4 2<;>linarith);linarith])])])]);linarith;(cases bpT x5 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);linarith])])])]
theorem bxSj10k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125489*(τ)+1850978*(φ)+107903*(i)+426875*(m)-611756*((a%2))+0:=by
 have hL:=bxLj10k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFj14 s dv info lev)
 linarith only[hL]
theorem bxCj10 {j:ℕ} (lev:j=1) :
 uAC676 ⟨384313,925496,0,384310,-1125489,0,1850978⟩ bxRj10 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 .have v:=bxSj10k0 s div info lev
  norm_num [bxRj10,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSj10k1 s div info lev
  norm_num [bxRj10,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSj10k2 s div info lev
  by_cases ap : (1:ℤ)<= a <;> norm_num [bxRj10,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=bxSj10k3 s div info lev
  norm_num [bxRj10,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSj10k4 s div info lev
  norm_num [bxRj10,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bxEj10 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:bxRj10.total
  ((⟨384313,925496,0,384310,-1125489,0,1850978⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bxRj10
   4199996 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bxRj10,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
def bxRj11 : Rate:=⟨5530656,1514610,7480163,100359,107903,38338,426875⟩
theorem bxLj11k0 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bxHj10 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=1139432*H+2860568*a+107903*i+426875*m-100359*x0+206743*xC+331725*y+7151420*ρ-4199996*τ+1514604*φ+5530656:=by
 obtain ⟨⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f22,f23,⟨_,f26_1⟩,f27,f28,f39,⟨f113,f113_1⟩,f116,⟨_,g1_1⟩,⟨g6,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1139432*H-2860568*a-107903*i-426875*m+100359*x0-206743*xC-331725*y-7151420*ρ+4199996*τ-1514604*φ-5530657:=by clear * - bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x2 0<;>[linarith;(rcases f22 with f22|f22<;>[linarith;(cases bpT x3 1<;>[linarith;(cases bpT x5 2<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x2 1<;>linarith)])])])])]);(rcases f23 with f23|f23|f23<;>[linarith;(rcases f39 with f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f116 with f116|f116|f116|f116<;>linarith);linarith;linarith;linarith;linarith;(rcases f116 with f116|f116|f116|f116<;>linarith)]);(rcases f39 with f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x1 1<;>linarith);(cases bpT x1 1<;>linarith);linarith;linarith;linarith;linarith])])]
theorem bxSj11k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=357571*((8*a+20*ρ-8*τ))+1139432*(H)+331725*(y)-1339428*(τ)+206743*(ucQ76 2 τ)+1514604*(φ)+107903*(i)+426875*(m)-100359*((a%2))+5530656:=by
 have hL:=bxLj11k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFj10 s dv info lev)
 linarith only[hL]
theorem bxLj11k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ:ℤ) (hh:bxHj11 H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ) :
 0<=1139432*H+2860568*a+107903*i+426875*m-100359*x0+206743*xC+331725*y+7151420*ρ-4199996*τ+1514604*φ+1514610:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f21,f23,f24,f26,f27,⟨f31,f31_1⟩,⟨f32,f32_1⟩,f33,f34,f45,⟨f111,_⟩,_,_,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g4,_⟩,⟨g5,_⟩,_⟩:=hh
 by_contra! bad0
 have bad : 0<=-1139432*H-2860568*a-107903*i-426875*m+100359*x0-206743*xC-331725*y-7151420*ρ+4199996*τ-1514604*φ-1514611:=by clear * - bad0;omega
 rcases f26 with f26|⟨f26,f26_1⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x5 0<;>[linarith;(cases bpT ρ (-1)<;>[(rcases f24 with f24|f24<;>[(cases bpT x1 2<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x5 1<;>[linarith;(rcases f27 with f27|f27|f27|f27|f27|f27|f27<;>[(cases bpT x3 (-1)<;>[(cases bpT a 8<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT t 4<;>[linarith;(cases bpT x5 2<;>[linarith;(cases bpT ρ (-4)<;>[(cases bpT x3 (-2)<;>[(cases bpT x5 3<;>linarith);linarith]);(cases bpT x1 5<;>[(cases bpT x4 3<;>linarith);(cases bpT t 5<;>linarith)])])])])])]);(cases bpT x0 1<;>[(cases bpT H 0<;>[linarith;(cases bpT a 5<;>linarith)]);linarith])]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 3<;>[linarith;(cases bpT ρ (-2)<;>linarith)])]);linarith;linarith;(cases bpT x1 4<;>[linarith;(cases bpT t 4<;>[linarith;(cases bpT x5 2<;>[linarith;(cases bpT ρ (-4)<;>[(cases bpT x3 (-2)<;>[(cases bpT x5 3<;>linarith);linarith]);(cases bpT x1 5<;>[(cases bpT x4 3<;>linarith);(cases bpT t 5<;>linarith)])])])])]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 3<;>[linarith;(cases bpT ρ (-2)<;>linarith)])]);linarith])])])]);linarith]);(cases bpT x3 0<;>[(cases bpT a 2<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x4 1<;>linarith)])]);linarith])])]);(rcases f23 with f23|f23|f23<;>[linarith;(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT t 2<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>[linarith;(cases bpT x2 1<;>linarith)]);(cases bpT τ 2<;>[(cases bpT x2 1<;>linarith);linarith])]);(cases bpT x5 1<;>[linarith;(cases bpT xC 1<;>[(cases bpT H 1<;>[(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>linarith)]);linarith]);(cases bpT τ 3<;>[(cases bpT H 1<;>[(cases bpT x1 2<;>linarith);linarith]);(cases bpT x2 2<;>linarith)])])])]);(cases bpT x2 1<;>linarith);linarith]);(cases bpT x2 1<;>[linarith;(cases bpT x5 0<;>[linarith;(cases bpT x3 1<;>[(cases bpT ρ 1<;>linarith);linarith])])]);linarith;(rcases f21 with f21|f21|f21|f21<;>linarith);linarith;(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT x4 1<;>[(cases bpT t 2<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>linarith);(cases bpT τ 2<;>linarith)]);(cases bpT x5 1<;>[linarith;(cases bpT H 0<;>linarith)])]);linarith]);(cases bpT x2 1<;>linarith);linarith])]);(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x5 1<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x3 0<;>[(cases bpT t 4<;>[linarith;(cases bpT x5 2<;>[linarith;(cases bpT ρ (-1)<;>linarith)])]);linarith])])])])]);(cases bpT x2 1<;>[linarith;(cases bpT x5 0<;>[linarith;(cases bpT φ 2<;>[(cases bpT t 1<;>[linarith;(cases bpT ρ 1<;>[(cases bpT t 2<;>[linarith;(cases bpT x5 1<;>[linarith;(cases bpT φ 1<;>[(cases bpT t 3<;>linarith);(cases bpT H 2<;>linarith)])])]);linarith])]);(cases bpT x4 (-1)<;>[(cases bpT x2 2<;>linarith);(cases bpT t 1<;>[linarith;(cases bpT H 0<;>[linarith;(cases bpT a 2<;>[(cases bpT ρ 1<;>linarith);linarith])])])])])])]);(cases bpT x2 1<;>linarith);linarith;(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>[linarith;(cases bpT x5 0<;>[linarith;(cases bpT φ 3<;>[(cases bpT t 1<;>[linarith;(cases bpT H 0<;>[(cases bpT x1 1<;>[linarith;(cases bpT x4 0<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x5 1<;>linarith)])])])]);(cases bpT a 2<;>[(cases bpT ρ 1<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x5 1<;>[linarith;(cases bpT ρ 0<;>[(cases bpT x3 0<;>[(cases bpT t 4<;>[linarith;(cases bpT x5 2<;>[linarith;(cases bpT x1 2<;>linarith)])]);linarith]);linarith])])])])])])]);(cases bpT x4 (-1)<;>linarith)])])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>[linarith;(cases bpT ρ 1<;>[(cases bpT x5 1<;>[linarith;(cases bpT φ 1<;>[(cases bpT t 3<;>linarith);linarith])]);linarith])]);(cases bpT x2 1<;>linarith);linarith;linarith;linarith])])]
theorem bxSj11k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=357571*((8*a+20*ρ-8*τ))+1139432*(H)+331725*(y)-1339428*(τ)+206743*(ucQ76 2 τ)+1514604*(φ)+107903*(i)+426875*(m)-100359*((a%2))+1514610:=by
 have hL:=bxLj11k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFj11 s dv info lev)
 linarith only[hL]
theorem bxLj11k2 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ:ℤ) (hh:bxHj12 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ) :
 0<=1139432*H+2860568*a+107903*i+426875*m-100359*x0-38338*xA+206743*xC+331725*y+7151420*ρ-4199996*τ+1514604*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,_⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,_,⟨f35,f35_1⟩,⟨f36,f36_1⟩,f37,f38,⟨f39,f39_1⟩,⟨f42,f42_1⟩,f48,f49,⟨f111,_⟩,⟨gdv,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,_,_⟩:=hh
 by_contra! bad0
 have bad : 0<=-1139432*H-2860568*a-107903*i-426875*m+100359*x0+38338*xA-206743*xC-331725*y-7151420*ρ+4199996*τ-1514604*φ-1:=by clear * - bad0;omega
 rcases f21 with f21|f21|f21|f21<;>[(rcases f22 with f22|f22<;>[linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT x4 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith)]);(cases bpT t 1<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x1 1<;>[(cases bpT ρ 0<;>linarith);(cases bpT x3 1<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x4 1<;>linarith)])])])]);linarith])])])]);(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT t 1<;>[(cases bpT x4 0<;>linarith);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith)]);linarith]);linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>[(cases bpT x4 0<;>linarith);linarith]);linarith]);linarith]);linarith;linarith;linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>[(cases bpT x4 0<;>linarith);linarith]);linarith]);(cases bpT x2 1<;>linarith)]);(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT x3 0<;>[(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x4 1<;>linarith);(cases bpT x5 0<;>[(cases bpT x3 (-1)<;>linarith);(cases bpT x4 1<;>linarith)])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>[(cases bpT x4 0<;>linarith);linarith]);linarith])]);(cases bpT x4 1<;>[linarith;(cases bpT x6 1<;>[linarith;(cases bpT ρ 1<;>linarith)])])]);(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>linarith);linarith]);linarith]);(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>[(cases bpT x4 0<;>linarith);linarith]);linarith]);linarith]);(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>[(cases bpT x4 0<;>linarith);linarith]);linarith]);linarith]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith)]);(rcases f22 with f22|f22<;>[linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x4 0<;>linarith);linarith]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[(cases bpT ρ 0<;>linarith);(cases bpT x3 1<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x4 1<;>linarith)])])])])]);linarith])])]);(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x4 0<;>linarith);linarith]);(rcases f22 with f22|f22<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[(cases bpT ρ 0<;>linarith);(cases bpT x3 1<;>[linarith;(cases bpT t 2<;>linarith)])])]);linarith])])])]
theorem bxSj11k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=357571*((8*a+20*ρ-8*τ))+1139432*(H)+331725*(y)-1339428*(τ)+206743*(ucQ76 2 τ)+1514604*(φ)+107903*(i)+426875*(m)-100359*((a%2))-38338*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have hL:=bxLj11k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFj12 s dv info lev)
 linarith only[hL]
theorem bxLj11k3 (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) (hh:bxHj13 H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ) :
 0<=1139432*H+2860568*a+107903*i+426875*m-100359*x0+206743*xC+331725*y+7151420*ρ-4199996*τ+1514604*φ-7480163:=by
 obtain ⟨⟨f6,f6_1⟩,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,⟨f22,f22_1⟩,f27,f38,⟨_,f111_1⟩,f112,⟨f113,f113_1⟩,f104,⟨gC,_⟩,⟨g1,_⟩,⟨g4,_⟩,⟨_,g5_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1139432*H-2860568*a-107903*i-426875*m+100359*x0-206743*xC-331725*y-7151420*ρ+4199996*τ-1514604*φ+7480162:=by clear * - bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>[linarith;(cases bpT ρ 1<;>linarith)]);(rcases f38 with f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT τ 2<;>[(cases bpT x1 1<;>linarith);linarith]);(cases bpT x1 1<;>[linarith;(cases bpT x2 0<;>[(cases bpT ρ 2<;>[linarith;(rcases f104 with f104|f104|f104<;>[(cases bpT x1 2<;>linarith);linarith;(cases bpT φ 4<;>[(cases bpT x2 (-1)<;>[(cases bpT t 2<;>linarith);linarith]);(cases bpT xC 5<;>linarith)])])]);linarith])]);linarith;(cases bpT x1 1<;>linarith);linarith;(cases bpT x1 1<;>[linarith;(cases bpT x2 0<;>[(cases bpT ρ 2<;>[linarith;(rcases f104 with f104|f104|f104<;>linarith)]);linarith])])])]
theorem bxSj11k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=357571*((8*a+20*ρ-8*τ))+1139432*(H)+331725*(y)-1339428*(τ)+206743*(ucQ76 2 τ)+1514604*(φ)+107903*(i)+426875*(m)-100359*((a%2))-7480163:=by
 have hL:=bxLj11k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFj13 s dv info lev)
 linarith only[hL]
theorem bxLj11k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) (hh:bxHj14 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ) :
 0<=1139432*H+2860568*a+107903*i+426875*m-100359*x0+206743*xC+331725*y+7151420*ρ-4199996*τ+1514604*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,_,⟨f12,f12_1⟩,f13,f14,f15,⟨f19,f19_1⟩,f20,_,f30,f31,⟨f33,f33_1⟩,⟨f34,f34_1⟩,f35,f36,⟨f37,f37_1⟩,f47,⟨f111,f111_1⟩,⟨_,f113_1⟩,⟨gC,_⟩,_,⟨_,g2_1⟩,⟨g4,_⟩,⟨g5,_⟩,_,⟨g8,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0<=-1139432*H-2860568*a-107903*i-426875*m+100359*x0-206743*xC-331725*y-7151420*ρ+4199996*τ-1514604*φ-1:=by clear * - bad0;omega
 rcases f31 with f31|f31|f31<;>[(rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47<;>[(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>linarith);linarith;(cases bpT x4 1<;>linarith)])]);linarith;(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(rcases f20 with f20|f20<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT x0 1<;>linarith)])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT τ 1<;>linarith)])])]);linarith;linarith;linarith;(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(rcases f20 with f20|f20<;>[(cases bpT ρ 0<;>linarith);(cases bpT τ 1<;>[(cases bpT ρ 0<;>linarith);(cases bpT x1 1<;>linarith)])]);(rcases f20 with f20|f20<;>[linarith;(cases bpT x1 1<;>linarith)]);(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);linarith])])]);(rcases f20 with f20|f20<;>[(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>linarith);linarith;(cases bpT x4 1<;>linarith)])]);(cases bpT x5 0<;>[linarith;(cases bpT x4 0<;>[(cases bpT x6 (-1)<;>[linarith;(cases bpT ρ 1<;>linarith)]);(rcases f30 with f30|f30|f30<;>[(cases bpT t 1<;>[linarith;(cases bpT ρ 0<;>linarith)]);linarith;linarith])])])]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>[(rcases f20 with f20|f20<;>linarith);linarith]);linarith])])]);linarith;(cases bpT τ 1<;>[(cases bpT x4 1<;>linarith);linarith])])]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(rcases f20 with f20|f20<;>[(cases bpT ρ 0<;>linarith);(cases bpT ρ 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>linarith);linarith])])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT τ 1<;>linarith)])])]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(rcases f20 with f20|f20<;>[(cases bpT ρ 0<;>linarith);(cases bpT ρ 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>linarith);linarith])])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT τ 1<;>linarith)])])]);(cases bpT x4 1<;>linarith)]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(rcases f20 with f20|f20<;>[(cases bpT x1 1<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x4 1<;>linarith)]);(cases bpT x3 0<;>[(cases bpT y 1<;>[(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x5 1<;>linarith)])]);(cases bpT x5 1<;>[linarith;(cases bpT x3 (-1)<;>[linarith;(cases bpT x6 4<;>[(cases bpT ρ (-1)<;>linarith);linarith])])])]);linarith])]);(cases bpT x1 1<;>[(cases bpT t 1<;>linarith);(cases bpT x3 0<;>[(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x5 1<;>linarith)])]);linarith])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);linarith])])]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(rcases f20 with f20|f20<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x4 1<;>linarith)]);linarith]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);linarith])])])]
theorem bxSj11k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0<=357571*((8*a+20*ρ-8*τ))+1139432*(H)+331725*(y)-1339428*(τ)+206743*(ucQ76 2 τ)+1514604*(φ)+107903*(i)+426875*(m)-100359*((a%2))+0:=by
 have hL:=bxLj11k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFj14 s dv info lev)
 linarith only[hL]
theorem bxCj11 {j:ℕ} (lev:j=1) :
 uAC676 ⟨357571,1139432,0,331725,-1339428,206743,1514604⟩ bxRj11 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 .have v:=bxSj11k0 s div info lev
  norm_num [bxRj11,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSj11k1 s div info lev
  norm_num [bxRj11,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSj11k2 s div info lev
  by_cases ap : (1:ℤ)<= a <;> norm_num [bxRj11,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=bxSj11k3 s div info lev
  norm_num [bxRj11,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 .have v:=bxSj11k4 s div info lev
  norm_num [bxRj11,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bxEj11 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U<=W+n0+n1)
 (paid:bxRj11.total
  ((⟨357571,1139432,0,331725,-1339428,206743,1514604⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bxRj11
   4199998 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bxRj11,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
