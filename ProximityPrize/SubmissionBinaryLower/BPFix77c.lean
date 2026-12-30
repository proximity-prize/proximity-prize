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
lemma bxFdeep0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 0 5 a H ρ τ y t φ i m)(k:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(e:2<= j) :
  bxHdeep0 H a i m t (a%2) (τ/2) (ρ/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) ((a+y+ρ-2*τ)/2) (t/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have aq:=s.intt;have mh:=s.low (by decide)
 have g:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl;have l (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at l;have f4 : 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5 : 0<= a-(a%2):=by clear*-ha;omega
 have f6 : 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-aq;omega
 have f7 : 0<= a:=by clear*-ha;omega
 have f9 : 0<= i:=by clear*-hn;omega
 have v : 0<= m:=by clear*-mn;omega
 have w : 0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-k;omega
 have x : 0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have aa : 0<= H+1:=by clear*-mh;omega
 have ab : 0<=(8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have ac : 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have ad : 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have ae : 0<=3-τ\/0<= τ-5\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have af : 0<= y/\0<=1-y:=by clear*-g;split_ifs at g <;> omega
 have ag : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear*-g;split_ifs at g <;> omega
 have ah : 0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear*-l;omega
 have ai : 0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have aj : 0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have ak : 0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have al : 0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have am : 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-b e ha;by_cases f:uiu a ρ τ y t
  .have law:=(b.law f).parity.2
   simp only[zz,root1] at law;omega
  unfold uiu ufA at f;omega
 have an : 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-b e ha;by_cases f:uiu a ρ τ y t
  .have law:=(b.law f).shifted e |>.1
   simp only[zz,root1] at law;omega
  unfold uiu ufA at f;omega
 have ao : 0<=1-τ\/0<= τ-3\/0<=1-t\/0<= t-3\/0<=3-a-y\/0<= a+y-5\/0<= ρ-1\/0<=-ρ-1\/0<=-y-1\/0<= y-2:=by have n:=b.jet74 e;clear*-n;by_contra! bad;apply n <;> omega
 have o : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have c:=s.intt;clear*-c;omega
 have p : 0<= τ:=by exact s.ht
 have q : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have c:=b.floor.firstEven (by omega);unfold zz at c;clear*-c;omega
 have r : 0<= t-2*(t/2)/\0<=2*(t/2)-t:=by have c:=b.floor.secondEven e;clear*-c;omega
 have ap : τ = 2*(τ/2):=by clear*-k;omega
 have g1 : (a%2) = a-2*(a/2):=by clear*-;omega
 have g7 : 0<= t-2*(t/2)/\0<=1-(t-2*(t/2)):=by clear*-;omega
 have g9 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 unfold bxHdeep0;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f9;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-ac;omega
 .clear*-ad;omega
 .clear*-ae;omega
 .clear*-af;omega
 .clear*-ag;omega
 .clear*-ah;omega
 .clear*-ai;omega
 .clear*-aj;omega
 .clear*-ak;omega
 .clear*-al;omega
 .clear*-am;omega
 .clear*-an;omega
 .clear*-ao;omega
 .clear*-o;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-ap;omega
 .clear*-g1;omega
 .clear*-g7;omega
 .clear*-g9;omega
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
lemma bxFdeep1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 1 5 a H ρ τ y t φ i m)(g:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:2<= j) :
  bxHdeep1 H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have aq:=s.intt;have mh:=s.low (by decide)
 have f:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have l (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at l;have ze:=b.floor.firstEven (by omega)
 unfold zz at ze;have te:=b.floor.secondEven c;have f3 : 0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4 : 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5 : 0<= a-(a%2):=by clear*-ha;omega
 have f6 : 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-aq;omega
 have f7 : 0<= a:=by clear*-ha;omega
 have f8 : 0<= τ:=by clear*-ht;omega
 have f9 : 0<= i:=by clear*-hn;omega
 have r : 0<= m:=by clear*-mn;omega
 have v : 0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-g;omega
 have w : 0<= H+1:=by clear*-mh;omega
 have x : 0<=(8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have z : 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have aa : 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have ab : 0<=3-τ\/0<= τ-5\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have ac : 0<=7-τ\/0<= τ-9\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have ad : 0<= y/\0<=1-y:=by clear*-f;split_ifs at f <;> omega
 have ae : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear*-f;split_ifs at f <;> omega
 have af : 0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-l;omega
 have ag : 0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=by clear*-pol;omega
 have ah : 0<=(8*a+20*ρ-8*τ)+7\/0<= H-a-1/\0<= τ-1:=by clear*-d pos;omega
 have ai : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have aj : 0<= t-2*(t/2)/\0<=-(t-2*(t/2)):=by clear*-te;omega
 have ak : 0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have al : 0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have am : 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-b c ha;by_cases e:uiu a ρ τ y t
  .have law:=(b.law e).parity.2
   simp only[zz,root1] at law;omega
  unfold uiu ufA at e;omega
 have an : 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-b c ha;by_cases e:uiu a ρ τ y t
  .have law:=(b.law e).shifted c |>.1
   simp only[zz,root1] at law;omega
  unfold uiu ufA at e;omega
 have ao : 0<=1-τ\/0<= τ-3\/0<=1-t\/0<= t-3\/0<=3-a-y\/0<= a+y-5\/0<= ρ-1\/0<=-ρ-1\/0<=-y-1\/0<= y-2:=by have n:=b.jet74 c;clear*-n;by_contra! bad;apply n <;> omega
 have p : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have k:=s.intt;clear*-k;omega
 have q : 0<= t-2*(t/2)/\0<=2*(t/2)-t:=by have k:=b.floor.secondEven c;clear*-k;omega
 have ap : τ = 2*(τ/2):=by clear*-g;omega
 have gC : (ucQ76 2 τ) = 4*(τ/4):=by have gq:=s.ht;clear*-g gq;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear*-;omega
 have g2 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 have g3 : 0<= τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=by clear*-;omega
 have g4 : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-;omega
 have g7 : 0<=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)/\0<=3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=by clear*-;omega
 have g8 : 0<= τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=by clear*-;omega
 unfold bxHdeep1;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f3;omega
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f8;omega
 .clear*-f9;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-z;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-ac;omega
 .clear*-ad;omega
 .clear*-ae;omega
 .clear*-af;omega
 .clear*-ag;omega
 .clear*-ah;omega
 .clear*-ai;omega
 .clear*-aj;omega
 .clear*-ak;omega
 .clear*-al;omega
 .clear*-am;omega
 .clear*-an;omega
 .clear*-ao;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-ap;omega
 .clear*-gC;omega
 .clear*-g1;omega
 .clear*-g2;omega
 .clear*-g3;omega
 .clear*-g4;omega
 .clear*-g7;omega
 .clear*-g8;omega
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
lemma bxFdeep2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 2 5 a H ρ τ y t φ i m)(g:(2:ℤ)∣τ)(c:EarlyInfo68 j a ρ τ y t φ)(f:2<= j) :
  bxHdeep2 H a i m t (a%2) (a/2) (t/2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (if (1:ℤ)<= a then (1:ℤ) else 0) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have aj:=s.intt;have mh:=s.mid (by decide)
 have e:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hp:=s.umi;have te:=c.floor.secondEven f;have f3 : 0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4 : 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5 : 0<= a-(a%2):=by clear*-ha;omega
 have f6 : 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-aj;omega
 have f7 : 0<= a:=by clear*-ha;omega
 have f9 : 0<= i:=by clear*-hn;omega
 have q : 0<= m:=by clear*-mn;omega
 have r : 0<= H:=by clear*-mh;omega
 have v : 0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have w : 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have x : 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have z : 0<=3-τ\/0<= τ-5\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have aa : 0<= y/\0<=1-y:=by clear*-e;split_ifs at e <;> omega
 have ab : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear*-e;split_ifs at e <;> omega
 have ac : 0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have ad : 0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=by clear*-pol;omega
 have ae : 0<=-a/\0<=-(if (1:ℤ)<= a then (1:ℤ) else 0)\/0<= a-1/\0<=(if (1:ℤ)<= a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<= a then (1:ℤ) else 0):=by split_ifs <;> omega
 have af : 0<=1-(if (1:ℤ)<= a then (1:ℤ) else 0):=by split_ifs <;> omega
 have ag : 0<= t-2*(t/2)/\0<=-(t-2*(t/2)):=by clear*-te;omega
 have ah : 0<=1-τ\/0<= τ-3\/0<=1-t\/0<= t-3\/0<=3-a-y\/0<= a+y-5\/0<= ρ-1\/0<=-ρ-1\/0<=-y-1\/0<= y-2:=by have h:=c.jet74 f;clear*-h;by_contra! bad;apply h <;> omega
 have k : 0<= τ-2*(τ/2)/\0<=2*(τ/2)-τ:=by clear*-g;omega
 have l : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have b:=s.intt;clear*-b;omega
 have n : 0<= τ:=by exact s.ht
 have o : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have b:=c.floor.firstEven (by omega);unfold zz at b;clear*-b;omega
 have p : 0<= t-2*(t/2)/\0<=2*(t/2)-t:=by have b:=c.floor.secondEven f;clear*-b;omega
 have ai : τ = 2*(τ/2):=by clear*-g;omega
 have g1 : (a%2) = a-2*(a/2):=by clear*-;omega
 have g2 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 unfold bxHdeep2;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f3;omega
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f9;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-z;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-ac;omega
 .clear*-ad;omega
 .clear*-ae;omega
 .clear*-af;omega
 .clear*-ag;omega
 .clear*-ah;omega
 .clear*-k;omega
 .clear*-l;omega
 .clear*-n;omega
 .clear*-o;omega
 .clear*-p;omega
 .clear*-ai;omega
 .clear*-g1;omega
 .clear*-g2;omega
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
lemma bxFdeep3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 3 5 a H ρ τ y t φ i m)(b:(2:ℤ)∣τ)(c:EarlyInfo68 j a ρ τ y t φ)(x:2<= j) :
  bxHdeep3 H a i m t (a%2) (τ/2) (t/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have z:=s.intt;have mh:=s.mid (by decide)
 have e:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl;have te:=c.floor.secondEven x;have f6 : 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-z;omega
 have f9 : 0<= i:=by clear*-hn;omega
 have h : 0<= m:=by clear*-mn;omega
 have k : 0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-b;omega
 have l : 0<= H:=by clear*-mh;omega
 have n : 0<=(8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have o : 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have p : 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have q : 0<= y/\0<=1-y:=by clear*-e;split_ifs at e <;> omega
 have r : 0<= a-1/\0<=-(a-1):=by clear*-sim;omega
 have v : 0<= t-2*(t/2)/\0<=-(t-2*(t/2)):=by clear*-te;omega
 have g : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have f:=c.floor.firstEven (by omega);unfold zz at f;clear*-f;omega
 have w : τ = 2*(τ/2):=by clear*-b;omega
 have gC : (ucQ76 2 τ) = 4*(τ/4):=by have gq:=s.ht;clear*-b gq;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear*-;omega
 have g6 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 unfold bxHdeep3;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f6;omega
 .clear*-f9;omega
 .clear*-h;omega
 .clear*-k;omega
 .clear*-l;omega
 .clear*-n;omega
 .clear*-o;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-g;omega
 .clear*-w;omega
 .clear*-gC;omega
 .clear*-g1;omega
 .clear*-g6;omega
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
lemma bxFdeep4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 4 5 a H ρ τ y t φ i m)(g:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:2<= j) :
  bxHdeep4 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have ao:=s.intt;have mh:=s.mid (by decide)
 have k:=s.uuO;obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl;obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl;have ze:=b.floor.firstEven (by omega)
 unfold zz at ze;have te:=b.floor.secondEven c;have f3 : 0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4 : 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5 : 0<= a-(a%2):=by clear*-ha;omega
 have f6 : 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-ao;omega
 have f7 : 0<= a:=by clear*-ha;omega
 have f8 : 0<= τ:=by clear*-ht;omega
 have f9 : 0<= i:=by clear*-hn;omega
 have p : 0<= m:=by clear*-mn;omega
 have q : 0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-g;omega
 have r : 0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have v : 0<= H:=by clear*-mh;omega
 have w : 0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have x : 0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have z : 0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have aa : 0<=3-τ\/0<= τ-5\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have ab : 0<=7-τ\/0<= τ-9\/0<=(ucQ76 2 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have ac : 0<= y/\0<=1-y:=by clear*-yl yh;omega
 have ad : 0<=-τ\/0<=-y:=by clear*-yu;omega
 have ae : 0<=-τ\/0<=(8*a+20*ρ-8*τ)-1\/0<=-(a%2)\/0<=-ρ-2/\0<=3*a-8*τ:=by clear*-pos d;omega
 have af : 0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-k;omega
 have ag : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have ah : 0<= t-2*(t/2)/\0<=-(t-2*(t/2)):=by clear*-te;omega
 have ai : 0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have aj : 0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have ak : 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-b c ha;by_cases f:uiu a ρ τ y t
  .have law:=(b.law f).parity.2
   simp only[zz,root1] at law;omega
  unfold uiu ufA at f;omega
 have al : 0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-b c ha;by_cases f:uiu a ρ τ y t
  .have law:=(b.law f).shifted c |>.1
   simp only[zz,root1] at law;omega
  unfold uiu ufA at f;omega
 have am : 0<=1-τ\/0<= τ-3\/0<=1-t\/0<= t-3\/0<=3-a-y\/0<= a+y-5\/0<= ρ-1\/0<=-ρ-1\/0<=-y-1\/0<= y-2:=by have h:=b.jet74 c;clear*-h;by_contra! bad;apply h <;> omega
 have l : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have e:=s.intt;clear*-e;omega
 have n : 0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have e:=b.floor.firstEven (by omega);unfold zz at e;clear*-e;omega
 have o : 0<= t-2*(t/2)/\0<=2*(t/2)-t:=by have e:=b.floor.secondEven c;clear*-e;omega
 have an : τ = 2*(τ/2):=by clear*-g;omega
 have gC : (ucQ76 2 τ) = 4*(τ/4):=by have gq:=s.ht;clear*-g gq;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear*-;omega
 have g2 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 have g4 : 0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear*-;omega
 have g8 : 0<=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)/\0<=3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=by clear*-;omega
 have g9 : 0<= τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=by clear*-;omega
 unfold bxHdeep4;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f3;omega
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f8;omega
 .clear*-f9;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-z;omega
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-ac;omega
 .clear*-ad;omega
 .clear*-ae;omega
 .clear*-af;omega
 .clear*-ag;omega
 .clear*-ah;omega
 .clear*-ai;omega
 .clear*-aj;omega
 .clear*-ak;omega
 .clear*-al;omega
 .clear*-am;omega
 .clear*-l;omega
 .clear*-n;omega
 .clear*-o;omega
 .clear*-an;omega
 .clear*-gC;omega
 .clear*-g1;omega
 .clear*-g2;omega
 .clear*-g4;omega
 .clear*-g8;omega
 .clear*-g9;omega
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
lemma bxFone0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 0 5 a H ρ τ y t φ i m)(dv:(1:ℤ)∣τ)(aa:EarlyInfo68 j a ρ τ y t φ)(ab:True) :
  bxHone0 H a i m t (a%2) (τ/2) (ρ/2) (a/2) (ucQ76 1 τ) y ρ τ φ:=by
 have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have mh:=s.low (by decide)
 have b:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl;have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp;have q : 0<=(a%2)/\0<=1-(a%2):=by omega
 have r : 0<= a-(a%2):=by clear*-ha;omega
 have v : 0<= a:=by clear*-ha;omega
 have w : 0<= i:=by clear*-hn;omega
 have c : 0<= m:=by clear*-mn;omega
 have e : 0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have f : 0<= H+1:=by clear*-mh;omega
 have g : 0<=(8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have k : 0<=(ucQ76 1 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have l : 0<= y/\0<=1-y:=by clear*-b;split_ifs at b <;> omega
 have n : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear*-b;split_ifs at b <;> omega
 have o : 0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have p : 0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have x : (ucQ76 1 τ) = 2*(τ/2):=by have gq:=s.ht;clear*-gq;unfold ucQ76 ucQ;split_ifs <;> omega
 unfold bxHone0;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-c;omega
 .clear*-e;omega
 .clear*-f;omega
 .clear*-g;omega
 .clear*-k;omega
 .clear*-l;omega
 .clear*-n;omega
 .clear*-o;omega
 .clear*-p;omega
 .clear*-x;omega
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
lemma bxFone1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 1 5 a H ρ τ y t φ i m)(dv:(1:ℤ)∣τ)(aa:EarlyInfo68 j a ρ τ y t φ)(ab:True) :
  bxHone1 H a i m t (a%2) (a/2) (τ/2) (ucQ76 1 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have v:=s.intt;have mh:=s.low (by decide)
 have b:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp;have w : 0<=(a%2)/\0<=1-(a%2):=by omega
 have x : 0<= a-(a%2):=by clear*-ha;omega
 have z : 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-v;omega
 have f7 : 0<= a:=by clear*-ha;omega
 have f9 : 0<= i:=by clear*-hn;omega
 have c : 0<= m:=by clear*-mn;omega
 have e : 0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have f : 0<= H+1:=by clear*-mh;omega
 have g : 0<=(8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have k : 0<=(ucQ76 1 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have l : 0<= y/\0<=1-y:=by clear*-b;split_ifs at b <;> omega
 have n : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear*-b;split_ifs at b <;> omega
 have p : 0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=by clear*-pol;omega
 have q : 0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have r : 0<=(8*a+20*ρ-8*τ)+7\/0<= H-a-1/\0<= τ-1:=by clear*-d pos;omega
 have gC : (ucQ76 1 τ) = 2*(τ/2):=by have gq:=s.ht;clear*-gq;unfold ucQ76 ucQ;split_ifs <;> omega
 unfold bxHone1;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-w;omega
 .clear*-x;omega
 .clear*-z;omega
 .clear*-f7;omega
 .clear*-f9;omega
 .clear*-c;omega
 .clear*-e;omega
 .clear*-f;omega
 .clear*-g;omega
 .clear*-k;omega
 .clear*-l;omega
 .clear*-n;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-gC;omega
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
lemma bxFone2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 2 5 a H ρ τ y t φ i m)(dv:(1:ℤ)∣τ)(aa:EarlyInfo68 j a ρ τ y t φ)(ab:True) :
  bxHone2 H a i m t (a%2) (a/2) (τ/2) (if (1:ℤ)<= a then (1:ℤ) else 0) (ucQ76 1 τ) y ρ τ φ:=by
 have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have mh:=s.mid (by decide)
 have b:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hp:=s.umi;have x : 0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have z : 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5 : 0<= a-(a%2):=by clear*-ha;omega
 have f7 : 0<= a:=by clear*-ha;omega
 have f9 : 0<= i:=by clear*-hn;omega
 have g : 0<= m:=by clear*-mn;omega
 have h : 0<= H:=by clear*-mh;omega
 have k : 0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have l : 0<=(ucQ76 1 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have n : 0<=(ucQ76 1 τ)-τ+1:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have o : 0<= y/\0<=1-y:=by clear*-b;split_ifs at b <;> omega
 have p : 0<=-τ/\0<=-y\/0<= τ-1/\0<= y-1:=by clear*-b;split_ifs at b <;> omega
 have q : 0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have r : 0<=(8*a+20*ρ-8*τ)-a+0\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(-4):=by clear*-pol;omega
 have v : 0<=-a/\0<=-(if (1:ℤ)<= a then (1:ℤ) else 0)\/0<= a-1/\0<=(if (1:ℤ)<= a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<= a then (1:ℤ) else 0):=by split_ifs <;> omega
 have w : 0<=1-(if (1:ℤ)<= a then (1:ℤ) else 0):=by split_ifs <;> omega
 have e : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f : 0<= τ:=by exact s.ht
 have c : 0<=1-τ\/0<= τ-3\/0<=(ucQ76 1 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear*-;omega
 have g2 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 unfold bxHone2;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-x;omega
 .clear*-z;omega
 .clear*-f5;omega
 .clear*-f7;omega
 .clear*-f9;omega
 .clear*-g;omega
 .clear*-h;omega
 .clear*-k;omega
 .clear*-l;omega
 .clear*-n;omega
 .clear*-o;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-e;omega
 .clear*-f;omega
 .clear*-c;omega
 .clear*-g1;omega
 .clear*-g2;omega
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
lemma bxFone3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 3 5 a H ρ τ y t φ i m)(x:(1:ℤ)∣τ)(v:EarlyInfo68 j a ρ τ y t φ)(w:True) :
  bxHone3 H a i m t (a%2) (τ/2) (a/2) (ucQ76 1 τ) y ρ τ φ:=by
 have ha:=s.ha;have mn:=s.mn;have q:=s.nn;have r:=s.mid (by decide)
 have b:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl;have n : 0<= i:=by clear*-q;omega
 have c : 0<= m:=by clear*-mn;omega
 have e : 0<= H:=by clear*-r;omega
 have f : 0<=(8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have g : 0<=(ucQ76 1 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have h : 0<=(ucQ76 1 τ)-τ+1:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have k : 0<= y/\0<=1-y:=by clear*-b;split_ifs at b <;> omega
 have l : 0<= a-1/\0<=-(a-1):=by clear*-sim;omega
 have o : (a%2) = a-2*(a/2):=by clear*-;omega
 have p : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 unfold bxHone3;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-n;omega
 .clear*-c;omega
 .clear*-e;omega
 .clear*-f;omega
 .clear*-g;omega
 .clear*-h;omega
 .clear*-k;omega
 .clear*-l;omega
 .clear*-o;omega
 .clear*-p;omega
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
lemma bxFone4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 4 5 a H ρ τ y t φ i m)(dv:(1:ℤ)∣τ)(ac:EarlyInfo68 j a ρ τ y t φ)(ad:True) :
  bxHone4 H a i m t (a%2) (a/2) (τ/2) (ρ/2) (ucQ76 1 τ) y ρ τ φ:=by
 have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have ab:=s.intt;have mh:=s.mid (by decide)
 have c:=s.uuO;obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl;obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl;have f3 : 0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4 : 0<=(a%2)/\0<=1-(a%2):=by omega
 have f5 : 0<= a-(a%2):=by clear*-ha;omega
 have f6 : 0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-ab;omega
 have f7 : 0<= a:=by clear*-ha;omega
 have f9 : 0<= i:=by clear*-hn;omega
 have g : 0<= m:=by clear*-mn;omega
 have h : 0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have k : 0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have l : 0<= H:=by clear*-mh;omega
 have n : 0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have o : 0<=(ucQ76 1 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have p : 0<=(ucQ76 1 τ)-τ+1:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have q : 0<=1-τ\/0<= τ-3\/0<=(ucQ76 1 τ)-τ:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have r : 0<= y/\0<=1-y:=by clear*-yl yh;omega
 have v : 0<=-τ\/0<=-y:=by clear*-yu;omega
 have w : 0<= τ-1\/0<=-(a%2)\/0<=(8*a+20*ρ-8*τ)-1:=by have b:=s.ht;clear*-do0 b;omega
 have x : 0<=-τ\/0<=(8*a+20*ρ-8*τ)-1\/0<=-(a%2)\/0<=-ρ-2/\0<=3*a-8*τ:=by clear*-pos d;omega
 have z : 0<=(8*a+20*ρ-8*τ)-1\/0<= τ-1\/0<=-a:=by have b:=s.ht;clear*-d e0 b;omega
 have aa : 0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-c;omega
 have e : 0<=2*t-a-H-y/\0<= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f : 0<= τ:=by exact s.ht
 have gC : (ucQ76 1 τ) = 2*(τ/2):=by have gq:=s.ht;clear*-gq;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1 : (a%2) = a-2*(a/2):=by clear*-;omega
 have g2 : 0<= a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 have g4 : 0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear*-;omega
 unfold bxHone4;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f3;omega
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f9;omega
 .clear*-g;omega
 .clear*-h;omega
 .clear*-k;omega
 .clear*-l;omega
 .clear*-n;omega
 .clear*-o;omega
 .clear*-p;omega
 .clear*-q;omega
 .clear*-r;omega
 .clear*-v;omega
 .clear*-w;omega
 .clear*-x;omega
 .clear*-z;omega
 .clear*-aa;omega
 .clear*-e;omega
 .clear*-f;omega
 .clear*-gC;omega
 .clear*-g1;omega
 .clear*-g2;omega
 .clear*-g4;omega
def bxRone0:Rate:=⟨11839362,5727531,393693,850122,107903,728414,426875⟩
lemma bxLone0k0 (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ)(b:bxHone0 H a i m t x0 x1 x2 x3 xC y ρ τ φ) :
 0<=1899995*H+2100005*a+107903*i+426875*m-850122*x0+2585784*xC-121447*y+5328440*ρ-4200002*τ+11839362:=by
 obtain ⟨⟨_,f4_1⟩,f5,f7,f9,f10,⟨_,f11_1⟩,f13,f14,f15,⟨_,f18_1⟩,f19,f21,f22,⟨_,gC_1⟩⟩:=b
 by_contra! bad0
 have bad : 0<=-1899995*H-2100005*a-107903*i-426875*m+850122*x0-2585784*xC+121447*y-5328440*ρ+4200002*τ-11839363:=by clear*-bad0;omega
 rcases f22 with f22|f22|f22<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(rcases f21 with f21|f21<;>linarith);linarith]);linarith;linarith]
lemma bxSone0k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 0 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:True) :
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-121447*(y)-2068626*(τ)+2585784*(ucQ76 1 τ)+107903*(i)+426875*(m)-850122*((a%2))+11839362:=by
 have e:=bxLone0k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone0 s d b c);linarith only[e]
lemma bxLone0k1 (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ)(b:bxHone1 H a i m t x0 x1 x2 xC y ρ τ φ) :
 0<=1899995*H+2100005*a+107903*i+426875*m-850122*x0+2585784*xC-121447*y+5328440*ρ-4200002*τ+5727531:=by
 obtain ⟨⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨_,f11_1⟩,f13,f14,f15,⟨_,f18_1⟩,f19,f21,f22,f25,⟨_,gC_1⟩⟩:=b
 by_contra! bad0
 have bad : 0<=-1899995*H-2100005*a-107903*i-426875*m+850122*x0-2585784*xC+121447*y-5328440*ρ+4200002*τ-5727532:=by clear*-bad0;omega
 rcases f25 with f25|⟨f25,f25_1⟩<;>[(rcases f22 with f22|f22|f22<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(rcases f21 with f21|f21<;>linarith);linarith]);linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>[(cases bpT ρ 1<;>linarith);linarith]);(cases bpT t 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);linarith])])]);linarith]
lemma bxSone0k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 1 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:True) :
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-121447*(y)-2068626*(τ)+2585784*(ucQ76 1 τ)+107903*(i)+426875*(m)-850122*((a%2))+5727531:=by
 have e:=bxLone0k1 _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone1 s d b c);linarith only[e]
lemma bxLone0k2 (H a i m t x0 x1 x2 xA xC y ρ τ φ:ℤ)(b:bxHone2 H a i m t x0 x1 x2 xA xC y ρ τ φ) :
 0<=1899995*H+2100005*a+107903*i+426875*m-850122*x0-728414*xA+2585784*xC-121447*y+5328440*ρ-4200002*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,f7,f9,f10,f13,f14,f15,f16,⟨f18,f18_1⟩,f19,f20,f23,f25,f26,⟨f111,f111_1⟩,f112,f102,⟨g1,_⟩,⟨g2,g2_1⟩⟩:=b
 by_contra! bad0
 have bad : 0<=-1899995*H-2100005*a-107903*i-426875*m+850122*x0+728414*xA-2585784*xC+121447*y-5328440*ρ+4200002*τ-1:=by clear*-bad0;omega
 rcases f23 with f23|f23<;>[(rcases f20 with f20|f20|f20|f20<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[(cases bpT ρ 0<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>linarith)])])])])]);linarith]);(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>[(cases bpT t 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT ρ 1<;>linarith)]);(cases bpT ρ 1<;>[linarith;(rcases f102 with f102|f102|f102<;>[linarith;(cases bpT ρ 2<;>linarith);linarith])])]);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[(cases bpT ρ 0<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[linarith;(cases bpT x1 3<;>linarith)])])])])]);(cases bpT ρ 1<;>linarith)]);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[(cases bpT ρ 0<;>linarith);linarith])])]);linarith])]);(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>[(cases bpT t 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT ρ 1<;>linarith)]);(cases bpT ρ 1<;>[linarith;(rcases f102 with f102|f102|f102<;>[linarith;(cases bpT ρ 2<;>linarith);linarith])])])]
lemma bxSone0k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 2 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:True) :
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-121447*(y)-2068626*(τ)+2585784*(ucQ76 1 τ)+107903*(i)+426875*(m)-850122*((a%2))-728414*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have e:=bxLone0k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone2 s d b c);linarith only[e]
lemma bxLone0k3 (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ)(b:bxHone3 H a i m t x0 x1 x2 xC y ρ τ φ) :
 0<=1899995*H+2100005*a+107903*i+426875*m-850122*x0+2585784*xC-121447*y+5328440*ρ-4200002*τ-393693:=by
 obtain ⟨f9,f10,f13,f14,f15,f16,⟨_,f18_1⟩,⟨_,f21_1⟩,⟨g1,_⟩,⟨_,g3_1⟩⟩:=b
 by_contra! bad0
 have bad : 0<=-1899995*H-2100005*a-107903*i-426875*m+850122*x0-2585784*xC+121447*y-5328440*ρ+4200002*τ+393692:=by clear*-bad0;omega
 linarith
lemma bxSone0k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 3 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:True) :
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-121447*(y)-2068626*(τ)+2585784*(ucQ76 1 τ)+107903*(i)+426875*(m)-850122*((a%2))-393693:=by
 have e:=bxLone0k3 _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone3 s d b c);linarith only[e]
lemma bxLone0k4 (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ)(b:bxHone4 H a i m t x0 x1 x2 x3 xC y ρ τ φ) :
 0<=1899995*H+2100005*a+107903*i+426875*m-850122*x0+2585784*xC-121447*y+5328440*ρ-4200002*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,_,f17,⟨f18,f18_1⟩,f19,f20,f23,f29,f30,⟨f111,_⟩,f112,⟨gC,gC_1⟩,⟨g1,g1_1⟩,⟨g2,g2_1⟩,_⟩:=b
 by_contra! bad0
 have bad : 0<=-1899995*H-2100005*a-107903*i-426875*m+850122*x0-2585784*xC+121447*y-5328440*ρ+4200002*τ-1:=by clear*-bad0;omega
 rcases f30 with f30|f30|f30<;>[(cases bpT ρ 1<;>[(rcases f23 with f23|f23|f23|⟨f23,f23_1⟩<;>[linarith;(cases bpT H 1<;>[(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>linarith)]);(rcases f19 with f19|f19<;>[linarith;(cases bpT a 2<;>[(cases bpT τ 1<;>linarith);(cases bpT x1 1<;>linarith)])])]);(cases bpT x1 1<;>linarith);linarith]);(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x3 1<;>[(cases bpT t 1<;>linarith);linarith]);linarith])]);(rcases f20 with f20|f20|f20<;>[linarith;(rcases f19 with f19|f19<;>[(rcases f29 with f29|f29|f29<;>[linarith;linarith;(cases bpT t 1<;>linarith)]);linarith]);(rcases f19 with f19|f19<;>[(cases bpT x1 2<;>[(cases bpT x3 0<;>[(cases bpT ρ (-1)<;>[linarith;(cases bpT a 3<;>linarith)]);linarith]);(cases bpT ρ (-1)<;>[(cases bpT a 6<;>[linarith;(cases bpT x1 3<;>[linarith;(cases bpT ρ (-2)<;>linarith)])]);linarith])]);(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>linarith)])])])]);(rcases f20 with f20|f20|f20<;>[linarith;(rcases f19 with f19|f19<;>[(rcases f29 with f29|f29|f29<;>[linarith;linarith;(cases bpT t 1<;>linarith)]);linarith]);(rcases f19 with f19|f19<;>[(cases bpT x1 1<;>[(cases bpT ρ 0<;>linarith);linarith]);(cases bpT t 1<;>linarith)])])]
lemma bxSone0k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 4 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:True) :
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-121447*(y)-2068626*(τ)+2585784*(ucQ76 1 τ)+107903*(i)+426875*(m)-850122*((a%2))+0:=by
 have e:=bxLone0k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone4 s d b c);linarith only[e]
lemma bxCone0 {j:ℕ}(b:True) :
 uAC676 ⟨266422,1899995,-31371,-121447,-2068626,2585784,0⟩ bxRone0 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info;have cap:=s.kind
 interval_cases k
 .have v:=bxSone0k0 s div info b
  norm_num [bxRone0,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=bxSone0k1 s div info b
  norm_num [bxRone0,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=bxSone0k2 s div info b
  by_cases ap : (1:ℤ)<= a <;> norm_num [bxRone0,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=bxSone0k3 s div info b
  norm_num [bxRone0,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=bxSone0k4 s div info b
  norm_num [bxRone0,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
lemma bxEone0 {W A R H a S U C B n0 n1 v d E i m:ℤ}(b:Bounds W A R H a S U C B)(uc:4*U<=W+n0+n1)(c:bxRone0.total
  ((⟨266422,1899995,-31371,-121447,-2068626,2585784,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A a (262144+U) C B) n0 n1 v d E i m):
  boostedPaid76 bxRone0
   4200000 0 W n0 n1 v d E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b;unfold boostedPaid76;simp only[bxRone0,Rate.total,Mix.eval] at c ⊢;norm_num;rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,c,uc]
def bxRone1:Rate:=⟨11839362,5727531,393693,1250057,107903,38338,426875⟩
lemma bxLone1k0 (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ)(b:bxHone0 H a i m t x0 x1 x2 x3 xC y ρ τ φ) :
 0<=1492232*H+2507768*a+107903*i+426875*m-1250057*x0+2115285*xC-3823*y+6269420*ρ-4199995*τ+11839362:=by
 obtain ⟨⟨_,f4_1⟩,_,_,f9,f10,⟨_,f11_1⟩,f13,f14,f15,⟨_,f18_1⟩,_,_,_,⟨_,gC_1⟩⟩:=b
 by_contra! bad0
 have bad : 0<=-1492232*H-2507768*a-107903*i-426875*m+1250057*x0-2115285*xC+3823*y-6269420*ρ+4199995*τ-11839363:=by clear*-bad0;omega
 linarith
lemma bxSone1k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 0 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:True) :
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3823*(y)-1692227*(τ)+2115285*(ucQ76 1 τ)+107903*(i)+426875*(m)-1250057*((a%2))+11839362:=by
 have e:=bxLone1k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone0 s d b c);linarith only[e]
lemma bxLone1k1 (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ)(b:bxHone1 H a i m t x0 x1 x2 xC y ρ τ φ) :
 0<=1492232*H+2507768*a+107903*i+426875*m-1250057*x0+2115285*xC-3823*y+6269420*ρ-4199995*τ+5727531:=by
 obtain ⟨⟨_,f4_1⟩,f5,_,f7,f9,f10,⟨_,f11_1⟩,f13,f14,f15,⟨_,f18_1⟩,_,_,f22,f25,⟨_,gC_1⟩⟩:=b
 by_contra! bad0
 have bad : 0<=-1492232*H-2507768*a-107903*i-426875*m+1250057*x0-2115285*xC+3823*y-6269420*ρ+4199995*τ-5727532:=by clear*-bad0;omega
 rcases f25 with f25|⟨f25,f25_1⟩<;>[(rcases f22 with f22|f22|f22<;>linarith);linarith]
lemma bxSone1k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 1 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:True) :
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3823*(y)-1692227*(τ)+2115285*(ucQ76 1 τ)+107903*(i)+426875*(m)-1250057*((a%2))+5727531:=by
 have e:=bxLone1k1 _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone1 s d b c);linarith only[e]
lemma bxLone1k2 (H a i m t x0 x1 x2 xA xC y ρ τ φ:ℤ)(b:bxHone2 H a i m t x0 x1 x2 xA xC y ρ τ φ) :
 0<=1492232*H+2507768*a+107903*i+426875*m-1250057*x0-38338*xA+2115285*xC-3823*y+6269420*ρ-4199995*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,f7,f9,f10,f13,f14,f15,f16,⟨f18,f18_1⟩,f19,f20,f23,f25,f26,⟨f111,f111_1⟩,f112,_,⟨g1,_⟩,⟨_,g2_1⟩⟩:=b
 by_contra! bad0
 have bad : 0<=-1492232*H-2507768*a-107903*i-426875*m+1250057*x0+38338*xA-2115285*xC+3823*y-6269420*ρ+4199995*τ-1:=by clear*-bad0;omega
 rcases f23 with f23|f23<;>[(rcases f20 with f20|f20|f20|f20<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>linarith)])])]);linarith]);(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>[(cases bpT t 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT ρ 1<;>linarith)]);(cases bpT ρ 1<;>linarith)]);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>linarith)])])]);linarith]);(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>[(cases bpT t 1<;>[(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>linarith)])]);linarith])]);(rcases f25 with ⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩<;>[(cases bpT t 1<;>[(rcases f19 with ⟨f19,f19_1⟩|⟨f19,f19_1⟩<;>linarith);(cases bpT ρ 1<;>linarith)]);(cases bpT ρ 1<;>linarith)])]
lemma bxSone1k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 2 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:True) :
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3823*(y)-1692227*(τ)+2115285*(ucQ76 1 τ)+107903*(i)+426875*(m)-1250057*((a%2))-38338*(if (1:ℤ)<= a then (1:ℤ) else 0)+0:=by
 have e:=bxLone1k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone2 s d b c);linarith only[e]
lemma bxLone1k3 (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ)(b:bxHone3 H a i m t x0 x1 x2 xC y ρ τ φ) :
 0<=1492232*H+2507768*a+107903*i+426875*m-1250057*x0+2115285*xC-3823*y+6269420*ρ-4199995*τ-393693:=by
 obtain ⟨f9,f10,f13,f14,f15,f16,⟨_,f18_1⟩,_,⟨g1,_⟩,⟨_,g3_1⟩⟩:=b
 by_contra! bad0
 have bad : 0<=-1492232*H-2507768*a-107903*i-426875*m+1250057*x0-2115285*xC+3823*y-6269420*ρ+4199995*τ+393692:=by clear*-bad0;omega
 linarith
lemma bxSone1k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 3 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:True) :
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3823*(y)-1692227*(τ)+2115285*(ucQ76 1 τ)+107903*(i)+426875*(m)-1250057*((a%2))-393693:=by
 have e:=bxLone1k3 _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone3 s d b c);linarith only[e]
lemma bxLone1k4 (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ)(b:bxHone4 H a i m t x0 x1 x2 x3 xC y ρ τ φ) :
 0<=1492232*H+2507768*a+107903*i+426875*m-1250057*x0+2115285*xC-3823*y+6269420*ρ-4199995*τ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,f17,⟨f18,f18_1⟩,f19,f20,f23,f29,f30,⟨f111,_⟩,f112,⟨gC,gC_1⟩,⟨g1,g1_1⟩,⟨_,g2_1⟩,⟨_,g4_1⟩⟩:=b
 by_contra! bad0
 have bad : 0<=-1492232*H-2507768*a-107903*i-426875*m+1250057*x0-2115285*xC+3823*y-6269420*ρ+4199995*τ-1:=by clear*-bad0;omega
 rcases f30 with f30|f30|f30<;>[(cases bpT ρ 1<;>[(rcases f23 with f23|f23|f23|⟨f23,f23_1⟩<;>[linarith;(cases bpT H 1<;>[(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>linarith)]);(rcases f19 with f19|f19<;>[linarith;(cases bpT a 2<;>[(cases bpT τ 1<;>linarith);(cases bpT x1 1<;>linarith)])])]);(cases bpT x1 1<;>linarith);linarith]);(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x3 1<;>[(cases bpT t 1<;>[linarith;(rcases f23 with f23|f23|f23|⟨f23,f23_1⟩<;>[linarith;(rcases f19 with f19|f19<;>[linarith;(cases bpT xC 3<;>linarith)]);linarith;linarith])]);linarith]);linarith])]);(rcases f20 with f20|f20|f20<;>[linarith;(rcases f19 with f19|f19<;>[(cases bpT t 1<;>[linarith;(rcases f29 with f29|f29|f29<;>linarith)]);linarith]);(rcases f19 with f19|f19<;>[(cases bpT ρ 0<;>[(cases bpT x3 0<;>[(cases bpT a 3<;>[linarith;(cases bpT ρ (-1)<;>[(cases bpT a 6<;>[linarith;(cases bpT x1 3<;>linarith)]);linarith])]);linarith]);linarith]);(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>linarith)])])])]);(rcases f20 with f20|f20|f20<;>[linarith;(rcases f19 with f19|f19<;>[(cases bpT t 1<;>[linarith;(rcases f29 with f29|f29|f29<;>linarith)]);linarith]);(rcases f19 with f19|f19<;>[(cases bpT ρ 0<;>linarith);(cases bpT t 1<;>linarith)])])]
lemma bxSone1k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 4 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:True) :
 0<=313471*((8*a+20*ρ-8*τ))+1492232*(H)-3823*(y)-1692227*(τ)+2115285*(ucQ76 1 τ)+107903*(i)+426875*(m)-1250057*((a%2))+0:=by
 have e:=bxLone1k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone4 s d b c);linarith only[e]
lemma bxCone1 {j:ℕ}(b:True) :
 uAC676 ⟨313471,1492232,0,-3823,-1692227,2115285,0⟩ bxRone1 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info;have cap:=s.kind
 interval_cases k
 .have v:=bxSone1k0 s div info b
  norm_num [bxRone1,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=bxSone1k1 s div info b
  norm_num [bxRone1,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=bxSone1k2 s div info b
  by_cases ap : (1:ℤ)<= a <;> norm_num [bxRone1,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=bxSone1k3 s div info b
  norm_num [bxRone1,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=bxSone1k4 s div info b
  norm_num [bxRone1,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
lemma bxEone1 {W A R H a S U C B n0 n1 v d E i m:ℤ}(b:Bounds W A R H a S U C B)(uc:4*U<=W+n0+n1)(c:bxRone1.total
  ((⟨313471,1492232,0,-3823,-1692227,2115285,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A a (262144+U) C B) n0 n1 v d E i m):
  boostedPaid76 bxRone1
   4199995 0 W n0 n1 v d E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b;unfold boostedPaid76;simp only[bxRone1,Rate.total,Mix.eval] at c ⊢;norm_num;rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,c,uc]
def bxRdeep0:Rate:=⟨5761439,2880727,4477129,1015240,107903,728414,22467⟩
lemma bxLdeep3k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ)(b:bxHdeep1 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ) :
 0<=2533632*H+1466368*a+107903*i+22467*m-1015240*x0+3596438*xC-399113*y+3678920*ρ-3999982*τ+2880727:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,f17,f18,⟨f19,f19_1⟩,f20,f21,f22,f26,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f35,f35_1⟩,f42,f43,f97,⟨f111,_⟩,_,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g3,_⟩,_,⟨g7,g7_1⟩,⟨g8,_⟩⟩:=b
 by_contra! bad0
 have bad : 0<=-2533632*H-1466368*a-107903*i-22467*m+1015240*x0-3596438*xC+399113*y-3678920*ρ+3999982*τ-2880728:=by clear*-bad0;omega
 rcases f26 with f26|⟨f26,f26_1⟩<;>[(rcases f21 with f21|f21|f21|f21<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT x1 2<;>[(cases bpT x4 1<;>[(cases bpT x5 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT ρ 0<;>linarith)])]);linarith]);(cases bpT x6 1<;>[linarith;(cases bpT x3 2<;>[linarith;(cases bpT x4 2<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x3 3<;>[linarith;(cases bpT x1 5<;>[linarith;(cases bpT x4 3<;>[linarith;(cases bpT x5 7<;>[linarith;(cases bpT ρ (-5)<;>linarith)])])])])])])])])])]);linarith]);(rcases f42 with f42|f42|f42|f42|f42|f42|f42|f42<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(cases bpT x1 1<;>[(cases bpT x6 0<;>[linarith;(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);(cases bpT x2 1<;>linarith)]);(cases bpT x3 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x2 1<;>linarith)])])])]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x2 3<;>linarith);linarith])]);(cases bpT x3 0<;>[linarith;(cases bpT x4 1<;>linarith)]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);linarith;linarith])])]);(cases bpT x5 4<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])])])]);(cases bpT x3 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT xC 1<;>linarith)])]);(cases bpT x4 1<;>linarith)]);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(cases bpT x6 0<;>[linarith;(cases bpT x2 2<;>[(cases bpT x3 1<;>[linarith;(cases bpT x5 2<;>[linarith;(cases bpT x6 1<;>[linarith;(cases bpT τ 2<;>linarith)])])]);linarith])])]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);linarith;linarith])])]);(cases bpT x5 4<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])])])])])]);(cases bpT x3 0<;>[(rcases f17 with f17|f17|f17<;>linarith);(cases bpT x4 1<;>linarith)]);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>[linarith;(cases bpT x5 3<;>[linarith;(cases bpT xC 1<;>linarith)])])])]);(cases bpT x5 4<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])])]);linarith;linarith])]);(cases bpT x1 1<;>[(cases bpT x5 0<;>[linarith;(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);(cases bpT x2 1<;>linarith)]);(cases bpT x3 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x2 1<;>linarith)])])])]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x2 3<;>linarith);linarith])]);(cases bpT x3 0<;>[linarith;(cases bpT x4 1<;>linarith)]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);linarith;linarith])])]);(cases bpT x5 4<;>[linarith;(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])])]);(cases bpT x3 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x5 0<;>[linarith;(cases bpT xC 1<;>linarith)])]);(cases bpT x4 1<;>linarith)]);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT x6 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x2 2<;>linarith)]);(cases bpT x2 1<;>linarith)]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);linarith;linarith])])]);(cases bpT x5 4<;>[linarith;(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])])])])]);(cases bpT x3 0<;>[(rcases f17 with f17|f17|f17<;>linarith);(cases bpT x4 1<;>linarith)]);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>[linarith;(cases bpT x5 3<;>[linarith;(cases bpT x6 2<;>linarith)])])])]);(cases bpT x5 4<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])]);linarith;linarith])])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x6 0<;>[linarith;(cases bpT ρ 0<;>linarith)]);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);linarith]);linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith;(cases bpT x1 1<;>[(cases bpT x6 0<;>[linarith;(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);(cases bpT x2 1<;>linarith)]);(cases bpT x3 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x2 1<;>linarith)])])])]);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x2 3<;>linarith);linarith])]);(cases bpT x3 0<;>[linarith;(cases bpT x4 1<;>linarith)]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);linarith;linarith])])]);(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])])]);(cases bpT x3 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT xC 1<;>linarith)])]);(cases bpT x4 1<;>linarith)]);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(cases bpT x5 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(rcases f17 with f17|f17|f17<;>linarith)]);(cases bpT xC 1<;>[(cases bpT x3 1<;>[linarith;(cases bpT x6 1<;>[linarith;(cases bpT τ 2<;>linarith)])]);(cases bpT τ 3<;>linarith)])])]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);linarith;linarith])])]);(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])])])])]);(cases bpT x3 0<;>[(rcases f17 with f17|f17|f17<;>linarith);(cases bpT x4 1<;>linarith)]);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>[linarith;(cases bpT xC 1<;>linarith)])])]);(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])]);linarith;linarith])]);(cases bpT t 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT ρ 0<;>linarith);(cases bpT ρ 1<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>[(cases bpT x6 0<;>[linarith;(cases bpT x2 1<;>linarith)]);linarith]);(cases bpT x2 3<;>[linarith;(cases bpT x3 (-4)<;>[(cases bpT x6 (-2)<;>[(rcases f18 with f18|f18|f18<;>linarith);linarith]);linarith])]);linarith])])]);(cases bpT x1 1<;>[(cases bpT x4 1<;>linarith);(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[(cases bpT x2 1<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT x2 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x2 3<;>[linarith;(cases bpT t 2<;>[(cases bpT x4 1<;>linarith);(cases bpT x1 2<;>linarith)])]);linarith])]);(cases bpT x3 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 1<;>linarith)]);(cases bpT x4 1<;>linarith)]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);linarith;linarith])])]);(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])]);(cases bpT x3 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 1<;>[linarith;(cases bpT xC 1<;>[linarith;(cases bpT x2 2<;>linarith)])])]);(cases bpT x4 1<;>linarith)]);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT ρ 0<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);(cases bpT x2 2<;>[(cases bpT x3 1<;>[linarith;(cases bpT τ 2<;>linarith)]);(rcases f17 with f17|f17|f17<;>[linarith;(cases bpT x2 3<;>linarith);linarith])])]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x4 2<;>[linarith;(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>linarith);linarith;linarith])])]);(cases bpT x1 4<;>[(cases bpT t 4<;>linarith);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])])])])]);(rcases f17 with f17|f17|f17<;>[(cases bpT x2 2<;>[(cases bpT x4 1<;>linarith);linarith]);(cases bpT x2 3<;>[linarith;(cases bpT t 2<;>[(cases bpT x4 1<;>linarith);(cases bpT x1 2<;>linarith)])]);linarith]);(cases bpT x3 2<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 4<;>[linarith;(cases bpT x6 2<;>linarith)])])]);(cases bpT x1 4<;>[(cases bpT t 4<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith);linarith]);(cases bpT t 5<;>[(cases bpT ρ (-1)<;>linarith);(cases bpT x1 5<;>linarith)])])]);linarith;linarith])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT x1 2<;>[(cases bpT x4 1<;>[(cases bpT x5 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT ρ 0<;>linarith)])]);linarith]);(cases bpT x6 1<;>[linarith;(cases bpT x3 2<;>[linarith;(cases bpT x4 2<;>[linarith;(cases bpT x6 2<;>[linarith;(cases bpT x3 3<;>[linarith;(cases bpT x1 5<;>[linarith;(cases bpT x4 3<;>[linarith;(cases bpT x5 7<;>[linarith;(cases bpT ρ (-5)<;>linarith)])])])])])])])])])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;linarith;(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT x5 4<;>linarith);(cases bpT x1 5<;>[linarith;(cases bpT t 6<;>[(cases bpT x4 3<;>linarith);(cases bpT x1 6<;>[linarith;(cases bpT t 7<;>[linarith;(cases bpT x1 7<;>[linarith;(cases bpT t 8<;>linarith)])])])])])])])])]);(cases bpT x4 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT x3 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT x5 4<;>linarith);(cases bpT x1 5<;>[linarith;(cases bpT t 6<;>[(cases bpT x4 3<;>linarith);(cases bpT x1 6<;>[linarith;(cases bpT t 7<;>[linarith;(cases bpT x1 7<;>[linarith;(cases bpT t 8<;>linarith)])])])])])])])])])])]);(cases bpT x4 1<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT x5 4<;>linarith);(cases bpT x1 5<;>[linarith;(cases bpT t 6<;>[(cases bpT x4 3<;>linarith);(cases bpT x1 6<;>[linarith;(cases bpT t 7<;>[linarith;(cases bpT x1 7<;>[linarith;(cases bpT t 8<;>linarith)])])])])])])]);linarith;linarith])])])])]);(cases bpT x2 1<;>[linarith;(rcases f42 with f42|f42|f42|f42|f42|f42|f42|f42<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x5 0<;>[linarith;(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;linarith;(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT x5 4<;>linarith);(cases bpT x1 5<;>[linarith;(cases bpT t 6<;>[(cases bpT x4 3<;>linarith);(cases bpT x1 6<;>[linarith;(cases bpT t 7<;>[linarith;(cases bpT x1 7<;>[linarith;(cases bpT t 8<;>linarith)])])])])])])])])]);(cases bpT x4 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT x6 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT x5 4<;>linarith);(cases bpT x1 5<;>[linarith;(cases bpT t 6<;>[(cases bpT x4 3<;>linarith);(cases bpT x1 6<;>[linarith;(cases bpT t 7<;>[linarith;(cases bpT x1 7<;>[linarith;(cases bpT t 8<;>linarith)])])])])])])])])])])]);(cases bpT x4 1<;>linarith);(cases bpT x6 2<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[linarith;(cases bpT x1 5<;>[linarith;(cases bpT t 6<;>[(cases bpT x4 3<;>linarith);(cases bpT x1 6<;>[linarith;(cases bpT t 7<;>[linarith;(cases bpT x1 7<;>[linarith;(cases bpT t 8<;>linarith)])])])])])])])]);linarith;linarith])])])]);(cases bpT t 1<;>[(cases bpT x3 0<;>linarith);(cases bpT x1 1<;>[linarith;(rcases f97 with f97|f97|f97|f97|f97|f97|f97|f97|f97|f97<;>[linarith;linarith;(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT ρ (-1)<;>[linarith;(cases bpT x3 2<;>linarith)]);(cases bpT x1 5<;>[linarith;(cases bpT t 6<;>[(cases bpT x4 3<;>linarith);(cases bpT x1 6<;>[linarith;(cases bpT t 7<;>[linarith;(cases bpT x1 7<;>[linarith;(cases bpT t 8<;>linarith)])])])])])])])])]);(cases bpT x4 1<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>[(cases bpT x3 1<;>linarith);(cases bpT x1 3<;>[linarith;(cases bpT t 4<;>[(cases bpT x4 2<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT ρ (-1)<;>[linarith;(cases bpT x3 2<;>linarith)]);(cases bpT x1 5<;>[linarith;(cases bpT t 6<;>[(cases bpT x4 3<;>linarith);(cases bpT x1 6<;>[linarith;(cases bpT t 7<;>[linarith;(cases bpT x1 7<;>[linarith;(cases bpT t 8<;>linarith)])])])])])])])])])])]);(cases bpT x4 1<;>linarith);(cases bpT x1 4<;>[linarith;(cases bpT t 5<;>[(cases bpT ρ (-1)<;>[linarith;(cases bpT x3 2<;>linarith)]);(cases bpT x1 5<;>[linarith;(cases bpT t 6<;>[(cases bpT x4 3<;>linarith);(cases bpT x1 6<;>[linarith;(cases bpT t 7<;>[linarith;(cases bpT x1 7<;>[linarith;(cases bpT t 8<;>linarith)])])])])])])]);linarith;linarith])])])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x5 1<;>[(cases bpT x6 0<;>[linarith;(cases bpT x1 1<;>[(cases bpT ρ 0<;>linarith);linarith])]);(cases bpT x4 1<;>[linarith;(cases bpT x3 2<;>linarith)])]);linarith])]);(rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases f42 with f42|f42|f42|f42|f42|f42|f42|f42<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x4 1<;>linarith)])])]
lemma bxSdeep3k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 1 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:2<= j) :
 0<=183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(ucQ76 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))+2880727:=by
 have e:=bxLdeep3k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFdeep1 s d b c);linarith only[e]

def bxRone2_78:Rate:=⟨6739800,4109700,0,0,0,0,0⟩
lemma bxLone2_78k0 (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ)(b:bxHone0 H a i m t x0 x1 x2 x3 xC y ρ τ φ) :
 0<=1369885*H+2630115*a+3068440*xC+-109586*y+7013640*ρ+-5260192*τ+6739800:=by
 obtain ⟨⟨c0_0,c0_1⟩,c1,c2,c3,c4,⟨c5_0,c5_1⟩,c6,c7,c8,⟨c9_0,c9_1⟩,c10,c11,c12,⟨c13_0,c13_1⟩⟩:=b
 by_contra! bad0
 have bad : 0<=-1369885*H-2630115*a-3068440*xC+109586*y-7013640*ρ+5260192*τ-6739801:=by clear*-bad0;omega
 (rcases c10 with ⟨c10,c10_1⟩|⟨c10,c10_1⟩ <;> [(rcases c11 with c11|c11 <;> linarith);(rcases c11 with c11|c11 <;> [(rcases c12 with c12|c12|c12 <;> [linarith;linarith;(cases bpT ρ 0 <;> [linarith;(cases bpT x1 1 <;> [linarith;(cases bpT τ 3 <;> [linarith;(cases bpT ρ 1 <;> linarith)])])])]);(rcases c12 with c12|c12|c12 <;> [linarith;linarith;(cases bpT ρ 0 <;> [linarith;(cases bpT x1 1 <;> [linarith;(cases bpT τ 3 <;> [linarith;(cases bpT ρ 1 <;> linarith)])])])])])])
lemma bxSone2_78k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 0 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:True) :
 0<=350682*((8*a+20*ρ-8*τ))+1369885*(H)+(-175341)*(a)+(-109586)*(y)+(-2454736)*(τ)+3068440*(ucQ76 1 τ)+6739800:=by
 have e:=bxLone2_78k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone0 s d b c);linarith only[e]
lemma bxLone2_78k1 (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ)(b:bxHone1 H a i m t x0 x1 x2 xC y ρ τ φ) :
 0<=1369885*H+2630115*a+3068440*xC+-109586*y+7013640*ρ+-5260192*τ+4109700:=by
 obtain ⟨⟨c0_0,c0_1⟩,c1,⟨c2_0,c2_1⟩,c3,c4,c5,⟨c6_0,c6_1⟩,c7,c8,c9,⟨c10_0,c10_1⟩,c11,c12,c13,c14,⟨c15_0,c15_1⟩⟩:=b
 by_contra! bad0
 have bad : 0<=-1369885*H-2630115*a-3068440*xC+109586*y-7013640*ρ+5260192*τ-4109701:=by clear*-bad0;omega
 (rcases c11 with ⟨c11,c11_1⟩|⟨c11,c11_1⟩ <;> [(rcases c12 with c12|c12 <;> [linarith;(rcases c14 with c14|⟨c14,c14_1⟩ <;> [(rcases c13 with c13|c13|c13 <;> [(cases bpT a 2 <;> [linarith;(cases bpT ρ (-1) <;> [(cases bpT a 5 <;> [linarith;(cases bpT ρ (-2) <;> linarith)]);linarith])]);linarith;linarith]);linarith])]);(rcases c12 with c12|c12 <;> [(rcases c14 with c14|⟨c14,c14_1⟩ <;> [(rcases c13 with c13|c13|c13 <;> [linarith;linarith;(cases bpT ρ 1 <;> [(cases bpT a 1 <;> [linarith;(cases bpT ρ 0 <;> [linarith;(cases bpT x2 1 <;> linarith)])]);(cases bpT x2 2 <;> linarith)])]);linarith]);(rcases c14 with c14|⟨c14,c14_1⟩ <;> [(rcases c13 with c13|c13|c13 <;> [linarith;linarith;(cases bpT ρ 1 <;> [(cases bpT a 1 <;> [linarith;(cases bpT ρ 0 <;> [linarith;(cases bpT x2 1 <;> linarith)])]);(cases bpT x2 2 <;> linarith)])]);linarith])])])
lemma bxSone2_78k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 1 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:True) :
 0<=350682*((8*a+20*ρ-8*τ))+1369885*(H)+(-175341)*(a)+(-109586)*(y)+(-2454736)*(τ)+3068440*(ucQ76 1 τ)+4109700:=by
 have e:=bxLone2_78k1 _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone1 s d b c);linarith only[e]
lemma bxLone2_78k2 (H a i m t x0 x1 x2 xA xC y ρ τ φ:ℤ)(b:bxHone2 H a i m t x0 x1 x2 xA xC y ρ τ φ) :
 0<=1369885*H+2630115*a+3068440*xC+-109586*y+7013640*ρ+-5260192*τ:=by
 obtain ⟨⟨c0_0,c0_1⟩,⟨c1_0,c1_1⟩,c2,c3,c4,c5,c6,c7,c8,c9,⟨c10_0,c10_1⟩,c11,c12,c13,c14,c15,⟨c16_0,c16_1⟩,c17,c18,⟨c19_0,c19_1⟩,⟨c20_0,c20_1⟩⟩:=b
 by_contra! bad0
 have bad : 0<=-1369885*H-2630115*a-3068440*xC+109586*y-7013640*ρ+5260192*τ-1:=by clear*-bad0;omega
 (rcases c11 with ⟨c11,c11_1⟩|⟨c11,c11_1⟩ <;> [(rcases c13 with c13|c13 <;> linarith);(rcases c13 with c13|c13 <;> [(rcases c14 with ⟨c14,c14_1⟩|⟨c14,c14_1,c14_2⟩ <;> [(rcases c18 with c18|c18|c18 <;> [(rcases c12 with c12|c12|c12|c12 <;> [linarith;(cases bpT ρ 1 <;> linarith);linarith;linarith]);(rcases c12 with c12|c12|c12|c12 <;> linarith);linarith]);(rcases c18 with c18|c18|c18 <;> [(rcases c12 with c12|c12|c12|c12 <;> linarith);(rcases c12 with c12|c12|c12|c12 <;> linarith);linarith])]);(rcases c14 with ⟨c14,c14_1⟩|⟨c14,c14_1,c14_2⟩ <;> [(rcases c18 with c18|c18|c18 <;> [(rcases c12 with c12|c12|c12|c12 <;> [linarith;(cases bpT ρ 1 <;> linarith);linarith;linarith]);linarith;linarith]);linarith])])])
lemma bxSone2_78k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 2 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:True) :
 0<=350682*((8*a+20*ρ-8*τ))+1369885*(H)+(-175341)*(a)+(-109586)*(y)+(-2454736)*(τ)+3068440*(ucQ76 1 τ)+0:=by
 have e:=bxLone2_78k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone2 s d b c);linarith only[e]
lemma bxLone2_78k3 (H a i m t x0 x1 x2 xC y ρ τ φ:ℤ)(b:bxHone3 H a i m t x0 x1 x2 xC y ρ τ φ) :
 0<=1369885*H+2630115*a+3068440*xC+-109586*y+7013640*ρ+-5260192*τ:=by
 obtain ⟨c0,c1,c2,c3,c4,c5,⟨c6_0,c6_1⟩,⟨c7_0,c7_1⟩,⟨c8_0,c8_1⟩,⟨c9_0,c9_1⟩⟩:=b
 by_contra! bad0
 have bad : 0<=-1369885*H-2630115*a-3068440*xC+109586*y-7013640*ρ+5260192*τ-1:=by clear*-bad0;omega
 linarith
lemma bxSone2_78k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 3 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:True) :
 0<=350682*((8*a+20*ρ-8*τ))+1369885*(H)+(-175341)*(a)+(-109586)*(y)+(-2454736)*(τ)+3068440*(ucQ76 1 τ)+0:=by
 have e:=bxLone2_78k3 _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone3 s d b c);linarith only[e]
lemma bxLone2_78k4 (H a i m t x0 x1 x2 x3 xC y ρ τ φ:ℤ)(b:bxHone4 H a i m t x0 x1 x2 x3 xC y ρ τ φ) :
 0<=1369885*H+2630115*a+3068440*xC+-109586*y+7013640*ρ+-5260192*τ:=by
 obtain ⟨⟨c0_0,c0_1⟩,⟨c1_0,c1_1⟩,c2,⟨c3_0,c3_1⟩,c4,c5,c6,⟨c7_0,c7_1⟩,⟨c8_0,c8_1⟩,c9,c10,c11,c12,c13,⟨c14_0,c14_1⟩,c15,c16,c17,c18,c19,⟨c20_0,c20_1⟩,c21,⟨c22_0,c22_1⟩,⟨c23_0,c23_1⟩,⟨c24_0,c24_1⟩,⟨c25_0,c25_1⟩⟩:=b
 by_contra! bad0
 have bad : 0<=-1369885*H-2630115*a-3068440*xC+109586*y-7013640*ρ+5260192*τ-1:=by clear*-bad0;omega
 (rcases c15 with c15|c15 <;> [(rcases c13 with c13|c13|c13 <;> [(rcases c16 with c16|c16|c16 <;> [linarith;(rcases c18 with c18|c18|c18 <;> [(rcases c19 with c19|c19|c19 <;> [linarith;(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> [(cases bpT x1 2 <;> [linarith;(cases bpT ρ (-1) <;> [(cases bpT x1 3 <;> [linarith;(cases bpT x3 (-1) <;> linarith)]);linarith])]);linarith])]);(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> [(cases bpT x1 2 <;> [linarith;(cases bpT ρ (-1) <;> [(cases bpT x1 3 <;> [linarith;(cases bpT x3 (-1) <;> linarith)]);linarith])]);linarith])]);(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> [(cases bpT x1 2 <;> [linarith;(cases bpT ρ (-1) <;> [(cases bpT x1 3 <;> [linarith;(cases bpT x3 (-1) <;> linarith)]);linarith])]);linarith])]);(cases bpT x1 3 <;> [linarith;(cases bpT x3 (-1) <;> linarith)])]);(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);linarith])]);linarith;(rcases c19 with c19|c19|c19 <;> [linarith;(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [(cases bpT y 1 <;> [linarith;(cases bpT t 1 <;> linarith)]);linarith;(cases bpT y 1 <;> [linarith;(cases bpT t 1 <;> linarith)]);linarith]);(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [(cases bpT y 1 <;> [linarith;(cases bpT t 1 <;> linarith)]);linarith;(cases bpT y 1 <;> [linarith;(cases bpT t 1 <;> linarith)]);linarith])])]);(rcases c18 with c18|c18|c18 <;> [(rcases c19 with c19|c19|c19 <;> [linarith;(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> [(cases bpT x0 1 <;> [(cases bpT x1 2 <;> [linarith;(cases bpT ρ (-1) <;> [(cases bpT x1 3 <;> [linarith;(cases bpT x3 (-1) <;> linarith)]);linarith])]);(cases bpT ρ (-1) <;> [(cases bpT x1 3 <;> linarith);linarith])]);linarith])]);(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> [(cases bpT x0 1 <;> [(cases bpT x1 2 <;> [linarith;(cases bpT ρ (-1) <;> [(cases bpT x1 3 <;> [linarith;(cases bpT x3 (-1) <;> linarith)]);linarith])]);(cases bpT ρ (-1) <;> [(cases bpT x1 3 <;> linarith);linarith])]);linarith])]);(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> [(cases bpT x1 2 <;> [linarith;(cases bpT ρ (-1) <;> [(cases bpT x1 3 <;> [linarith;(cases bpT x3 (-1) <;> linarith)]);linarith])]);linarith])]);(cases bpT x1 3 <;> [linarith;(cases bpT x3 (-1) <;> linarith)])]);(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);linarith])]);linarith;linarith])]);linarith;(rcases c16 with c16|c16|c16 <;> [linarith;(rcases c18 with c18|c18|c18 <;> [(rcases c19 with c19|c19|c19 <;> [linarith;(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> [(cases bpT x1 2 <;> [linarith;(cases bpT ρ (-1) <;> [(cases bpT x1 3 <;> [linarith;(cases bpT x3 (-1) <;> linarith)]);linarith])]);linarith])]);(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> [(cases bpT x1 2 <;> [linarith;(cases bpT ρ (-1) <;> [(cases bpT x1 3 <;> [linarith;(cases bpT x3 (-1) <;> linarith)]);linarith])]);linarith])]);(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> [(cases bpT x1 2 <;> [linarith;(cases bpT ρ (-1) <;> [(cases bpT x1 3 <;> [linarith;(cases bpT x3 (-1) <;> linarith)]);linarith])]);linarith])]);(cases bpT x1 3 <;> [linarith;(cases bpT x3 (-1) <;> linarith)])]);(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);linarith])]);linarith;(rcases c19 with c19|c19|c19 <;> [linarith;(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [(cases bpT y 1 <;> [linarith;(cases bpT t 1 <;> linarith)]);linarith;(cases bpT y 1 <;> [linarith;(cases bpT t 1 <;> linarith)]);linarith]);(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [(cases bpT y 1 <;> [linarith;(cases bpT t 1 <;> linarith)]);linarith;(cases bpT y 1 <;> [linarith;(cases bpT t 1 <;> linarith)]);linarith])])]);(rcases c18 with c18|c18|c18 <;> [(rcases c19 with c19|c19|c19 <;> [linarith;(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> [(cases bpT x0 1 <;> [(cases bpT x1 2 <;> [linarith;(cases bpT ρ (-1) <;> [(cases bpT x1 3 <;> [linarith;(cases bpT x3 (-1) <;> linarith)]);linarith])]);(cases bpT ρ (-1) <;> [(cases bpT x1 3 <;> linarith);linarith])]);linarith])]);(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> [(cases bpT x0 1 <;> [(cases bpT x1 2 <;> [linarith;(cases bpT ρ (-1) <;> [(cases bpT x1 3 <;> [linarith;(cases bpT x3 (-1) <;> linarith)]);linarith])]);(cases bpT ρ (-1) <;> [(cases bpT x1 3 <;> linarith);linarith])]);linarith])]);(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> [(cases bpT x1 2 <;> [linarith;(cases bpT ρ (-1) <;> [(cases bpT x1 3 <;> [linarith;(cases bpT x3 (-1) <;> linarith)]);linarith])]);linarith])]);(cases bpT x1 3 <;> [linarith;(cases bpT x3 (-1) <;> linarith)])]);(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);linarith])]);linarith;linarith])])]);(rcases c13 with c13|c13|c13 <;> [(rcases c16 with c16|c16|c16 <;> [(rcases c18 with c18|c18|c18 <;> [(rcases c19 with c19|c19|c19 <;> [(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [linarith;(cases bpT ρ 1 <;> [(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);linarith]);(cases bpT ρ 1 <;> [(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);linarith]);linarith]);linarith;linarith]);(rcases c19 with c19|c19|c19 <;> [(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [linarith;(cases bpT ρ 1 <;> [(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);linarith]);(cases bpT ρ 1 <;> [(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);linarith]);linarith]);linarith;linarith]);(rcases c19 with c19|c19|c19 <;> [(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [linarith;(cases bpT ρ 1 <;> linarith);(cases bpT ρ 1 <;> linarith);linarith]);linarith;linarith])]);(rcases c18 with c18|c18|c18 <;> [(rcases c19 with c19|c19|c19 <;> [(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [linarith;(cases bpT τ 1 <;> [linarith;(cases bpT ρ 1 <;> [(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);linarith])]);(cases bpT τ 1 <;> [linarith;(cases bpT ρ 1 <;> [(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);linarith])]);linarith]);linarith;linarith]);(rcases c19 with c19|c19|c19 <;> [(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [linarith;(cases bpT ρ 1 <;> [(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);linarith]);(cases bpT ρ 1 <;> [(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);linarith]);linarith]);linarith;linarith]);(rcases c19 with c19|c19|c19 <;> [(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [linarith;(cases bpT τ 1 <;> [linarith;(cases bpT ρ 1 <;> linarith)]);(cases bpT x3 1 <;> [(cases bpT τ 1 <;> [linarith;(cases bpT ρ 1 <;> linarith)]);linarith]);linarith]);linarith;linarith])]);(rcases c18 with c18|c18|c18 <;> [(rcases c19 with c19|c19|c19 <;> [(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [linarith;(cases bpT τ 1 <;> [linarith;(cases bpT ρ 1 <;> [(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);linarith])]);(cases bpT τ 1 <;> [linarith;(cases bpT ρ 1 <;> [(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);linarith])]);linarith]);linarith;linarith]);(rcases c19 with c19|c19|c19 <;> [(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [linarith;(cases bpT ρ 1 <;> [(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);linarith]);(cases bpT ρ 1 <;> [(cases bpT x1 1 <;> [linarith;(cases bpT x3 0 <;> linarith)]);linarith]);linarith]);linarith;linarith]);(rcases c19 with c19|c19|c19 <;> [(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [linarith;(cases bpT τ 1 <;> [linarith;(cases bpT ρ 1 <;> linarith)]);(cases bpT τ 1 <;> [linarith;(cases bpT ρ 1 <;> linarith)]);linarith]);linarith;linarith])])]);(rcases c16 with c16|c16|c16 <;> [(rcases c18 with c18|c18|c18 <;> [(rcases c19 with c19|c19|c19 <;> [(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [linarith;(cases bpT x3 1 <;> [(cases bpT x0 1 <;> [(cases bpT x1 1 <;> linarith);(cases bpT ρ 1 <;> linarith)]);linarith]);(cases bpT x3 1 <;> [(cases bpT x1 1 <;> linarith);linarith]);linarith]);linarith;linarith]);(rcases c19 with c19|c19|c19 <;> [(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [linarith;(cases bpT x3 1 <;> [(cases bpT x0 1 <;> [(cases bpT x1 1 <;> linarith);(cases bpT ρ 1 <;> linarith)]);linarith]);(cases bpT x3 1 <;> [(cases bpT x1 1 <;> linarith);linarith]);linarith]);linarith;linarith]);(rcases c19 with c19|c19|c19 <;> [(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [linarith;(cases bpT x3 1 <;> linarith);(cases bpT x3 1 <;> linarith);linarith]);linarith;linarith])]);(rcases c18 with c18|c18|c18 <;> [(rcases c19 with c19|c19|c19 <;> [(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [linarith;(cases bpT x3 1 <;> [(cases bpT x1 1 <;> linarith);linarith]);(cases bpT x3 1 <;> [(cases bpT x1 1 <;> linarith);linarith]);linarith]);linarith;linarith]);(rcases c19 with c19|c19|c19 <;> [(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [linarith;(cases bpT x3 1 <;> [(cases bpT x1 1 <;> linarith);linarith]);(cases bpT x3 1 <;> [(cases bpT x1 1 <;> linarith);linarith]);linarith]);linarith;linarith]);(rcases c19 with c19|c19|c19 <;> [(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [linarith;(cases bpT x3 1 <;> linarith);(cases bpT x3 1 <;> linarith);linarith]);linarith;linarith])]);(rcases c18 with c18|c18|c18 <;> [(rcases c19 with c19|c19|c19 <;> [(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [linarith;(cases bpT x3 1 <;> [(cases bpT x0 1 <;> [(cases bpT x1 1 <;> linarith);(cases bpT ρ 1 <;> linarith)]);linarith]);(cases bpT x3 1 <;> [(cases bpT x1 1 <;> linarith);linarith]);linarith]);linarith;linarith]);(rcases c19 with c19|c19|c19 <;> [(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [linarith;(cases bpT x3 1 <;> [(cases bpT x0 1 <;> [(cases bpT x1 1 <;> linarith);(cases bpT ρ 1 <;> linarith)]);linarith]);(cases bpT x3 1 <;> [(cases bpT x1 1 <;> linarith);linarith]);linarith]);linarith;linarith]);(rcases c19 with c19|c19|c19 <;> [(rcases c17 with c17|c17|c17|⟨c17,c17_1⟩ <;> [linarith;(cases bpT x3 1 <;> linarith);(cases bpT x3 1 <;> linarith);linarith]);linarith;linarith])])]);(rcases c16 with c16|c16|c16 <;> [(rcases c18 with c18|c18|c18 <;> [(rcases c19 with c19|c19|c19 <;> linarith);(rcases c19 with c19|c19|c19 <;> linarith);linarith]);(rcases c18 with c18|c18|c18 <;> [(rcases c19 with c19|c19|c19 <;> linarith);(rcases c19 with c19|c19|c19 <;> linarith);linarith]);(rcases c18 with c18|c18|c18 <;> [(rcases c19 with c19|c19|c19 <;> linarith);(rcases c19 with c19|c19|c19 <;> linarith);linarith])])])])
lemma bxSone2_78k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}(s:Site 4 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:True) :
 0<=350682*((8*a+20*ρ-8*τ))+1369885*(H)+(-175341)*(a)+(-109586)*(y)+(-2454736)*(τ)+3068440*(ucQ76 1 τ)+0:=by
 have e:=bxLone2_78k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFone4 s d b c);linarith only[e]
lemma bxCone2_78 {j:ℕ}(b:True) :
 uAC676 ⟨350682,1369885,-175341,-109586,-2454736,3068440,0⟩ bxRone2_78 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info;have cap:=s.kind
 interval_cases k
 .have v:=bxSone2_78k0 s div info b
  norm_num [bxRone2_78,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=bxSone2_78k1 s div info b
  norm_num [bxRone2_78,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=bxSone2_78k2 s div info b
  by_cases ap : (1:ℤ)<= a <;> norm_num [bxRone2_78,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=bxSone2_78k3 s div info b
  norm_num [bxRone2_78,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=bxSone2_78k4 s div info b
  norm_num [bxRone2_78,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
lemma bxEone2_78 {W A R H a S U C B n0 n1 v d E i m:ℤ}(b:Bounds W A R H a S U C B)(uc:4*U<=W+n0+n1)(c:bxRone2_78.total
  ((⟨350682,1369885,-175341,-109586,-2454736,3068440,0⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A a (262144+U) C B) n0 n1 v d E i m):
  boostedPaid76 bxRone2_78 5260150 0 W n0 n1 v d E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b;unfold boostedPaid76;simp only[bxRone2_78,Rate.total,Mix.eval] at c ⊢;norm_num;rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,c,uc]

end ProximityPrize.SubmissionBinaryLower.ufn.J60
