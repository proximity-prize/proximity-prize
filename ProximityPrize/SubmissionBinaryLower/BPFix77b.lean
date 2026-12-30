import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.MoreEdge72row15_72275
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def bxHj10(H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ):Prop:=
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<= τ))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x1+τ/\0<=2*x1-τ))/\
 ((0<=H+1))/\
 ((0<=8*a+20*ρ-8*τ+12))/\
 ((0<=xC))/\
 ((0<=xC-τ+2))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<=y-1))/\
 ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ+13))/\
 ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16))/\
 ((0<=t-2*x2/\0<=-t+2*x2+1))/\
 ((0<=t-2*x2+φ))/\
 ((0<= φ+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ))/\
 ((0<=a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+16)\/(0<=-3*H+7*a+20*ρ-24*τ+13)\/(0<=5*a+20*ρ-40*τ+20))/\
 ((0<=a-x0-2*x5/\0<=-a+x0+2*x5))/\
 ((0<=a-2*x5/\0<=-a+2*x5+1))
lemma bxFj10{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 0 5 a H ρ τ y t φ i m)(dv:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(e:j=1) :
  bxHj10 H a i m t (a%2) (τ/2) (t/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have ai:=s.intt;have mh:=s.low (by decide)
 have c:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl;have f:=b.floor.second e;have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-ai;omega
 have f7:0<=a:=by clear*-ha;omega
 have f8:0<= τ:=by clear*-ht;omega
 have f9:0<=i:=by clear*-hn;omega
 have p:0<=m:=by clear*-mn;omega
 have q:0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-dv;omega
 have r:0<=H+1:=by clear*-mh;omega
 have v:0<=(8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have w:0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have x:0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have aa:0<=y/\0<=1-y:=by clear*-c;split_ifs at c <;> omega
 have ab:0<=-τ/\0<=-y\/0<= τ-1/\0<=y-1:=by clear*-c;split_ifs at c <;> omega
 have ac:0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have ad:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have ae:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have af:0<= φ+t-2*(t/2):=by clear*-f;omega
 have ag:0<= φ+1:=by clear*-f;omega
 have ah:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<= φ+(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases k:uiu a ρ τ y t
  .have law:=(b.law k).second e
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at k;omega
 have n:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have l:=b.floor.firstEven (by omega);unfold zz at l;clear*-l;omega
 have o:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by
  have g (h:0<τ):=s.uv5 (by decide) h
  norm_num [ubQ.uhx,ubQ.ufX] at g;clear*-g;omega
 have g1:(a%2)=a-2*(a/2):=by clear*-;omega
 have g6:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 unfold bxHj10;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .clear*-aa;omega
 .clear*-ab;omega
 .clear*-ac;omega
 .clear*-ad;omega
 .clear*-ae;omega
 .clear*-af;omega
 .clear*-ag;omega
 .clear*-ah;omega
 .clear*-n;omega
 .clear*-o;omega
 .clear*-g1;omega
 .clear*-g6;omega
def bxHj11(H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ:ℤ):Prop:=
 ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<= τ))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x2+τ/\0<=2*x2-τ))/\
 ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
 ((0<=H+1))/\
 ((0<=8*a+20*ρ-8*τ+8))/\
 ((0<=xC))/\
 ((0<=xC-τ+2))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<=y-1))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0<=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15))/\
 ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
 ((0<=7*a+20*ρ-8*τ+11)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
 ((0<=8*a+20*ρ-8*τ+7)\/(0<=H-a-1/\0<= τ-1))/\
 ((0<=8*a+20*ρ-8*τ+3)\/(0<=-8*a-20*ρ+8*τ-5)\/(0<= τ-1)\/(0<=-τ-1)\/(0<=a-8)\/(0<=-a+6)\/(0<=H-5))/\
 ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
 ((0<=t-2*x5/\0<=-t+2*x5+1))/\
 ((0<=t-2*x5+φ))/\
 ((0<= φ+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=-τ+3)\/(0<= τ-5)\/(0<=xC-τ))/\
 ((0<=2*x2-τ/\0<=-2*x2+τ))/\
 ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
 ((0<=a-2*x1/\0<=-a+2*x1+1))/\
 ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
 ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ+1))/\
 ((0<=t-2*x5/\0<=-t+2*x5+1))
lemma bxFj11{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 1 5 a H ρ τ y t φ i m)(g:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(e:j=1) :
  bxHj11 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have ao:=s.intt;have mh:=s.low (by decide)
 have c:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl;have l (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at l;have f:=b.floor.second e;have ze:=b.floor.firstEven (by omega)
 unfold zz at ze;have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-ao;omega
 have f7:0<=a:=by clear*-ha;omega
 have f8:0<= τ:=by clear*-ht;omega
 have f9:0<=i:=by clear*-hn;omega
 have q:0<=m:=by clear*-mn;omega
 have r:0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-g;omega
 have v:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have w:0<=H+1:=by clear*-mh;omega
 have x:0<=(8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have z:0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have aa:0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have ab:0<=y/\0<=1-y:=by clear*-c;split_ifs at c <;> omega
 have ac:0<=-τ/\0<=-y\/0<= τ-1/\0<=y-1:=by clear*-c;split_ifs at c <;> omega
 have ad:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-l;omega
 have ae:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have af:0<=(8*a+20*ρ-8*τ)-a+11\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have ag:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<= τ-1:=by clear*-d pos;omega
 have ah:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<= τ-(1)\/0<=(-1)-τ\/0<=a-(8)\/0<=(6)-a\/0<=H-5:=by clear*-first;omega
 have ai:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have aj:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have ak:0<= φ+t-2*(t/2):=by clear*-f;omega
 have al:0<= φ+1:=by clear*-f;omega
 have am:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<= φ+(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases k:uiu a ρ τ y t
  .have law:=(b.law k).second e
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at k;omega
 have p:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have n:0<=3-τ\/0<= τ-5\/0<=(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have an : τ = 2*(τ/2):=by clear*-g;omega
 have g1:(a%2)=a-2*(a/2):=by clear*-;omega
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 have g4:0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear*-;omega
 have g5:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-;omega
 have g6:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=by clear*-;omega
 unfold bxHj11;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f3;omega
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f8;omega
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
 .clear*-ai;omega
 .clear*-aj;omega
 .clear*-ak;omega
 .clear*-al;omega
 .clear*-am;omega
 .clear*-p;omega
 .clear*-n;omega
 .clear*-an;omega
 .clear*-g1;omega
 .clear*-g2;omega
 .clear*-g4;omega
 .clear*-g5;omega
 .clear*-g6;omega
def bxHj12(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ:ℤ):Prop:=
 ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<= τ))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x2+τ/\0<=2*x2-τ))/\
 ((0<=H))/\
 ((0<=8*a+20*ρ-8*τ))/\
 ((0<=xC))/\
 ((0<=xC-τ+2))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<=y-1))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0<=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5))/\
 ((0<= τ-1)\/(0<=7*a+20*ρ-8*τ))/\
 ((0<=-a/\0<=-xA)\/(0<=a-1/\0<=xA-1/\0<=-xA+1))/\
 ((0<=-xA+1))/\
 ((0<=8*a+20*ρ-8*τ-1)\/(0<=-τ)\/(0<=H-a-1))/\
 ((0<=a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ))/\
 ((0<=t-2*x4/\0<=-t+2*x4+1))/\
 ((0<=t-2*x4+φ))/\
 ((0<= φ+1))/\
 ((0<=a+t-2*x5+y+ρ-2*τ/\0<=-a-t+2*x5-y-ρ+2*τ+1))/\
 ((0<=t+x5-2*x6/\0<=-t-x5+2*x6+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+t+y+ρ-2*τ)\/(0<=-a-t+2*x5-y-ρ+2*τ))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=2*x2-τ/\0<=-2*x2+τ))/\
 ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
 ((0<=a-2*x1/\0<=-a+2*x1+1))/\
 ((0<=t-2*x4/\0<=-t+2*x4+1))/\
 ((0<=t+x5-2*x6/\0<=-t-x5+2*x6+1))
lemma bxFj12{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 2 5 a H ρ τ y t φ i m)(h:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(e:j=1) :
  bxHj12 H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (((a+y+ρ-2*τ+t)/2+t)/2) (τ/4) (if (1:ℤ)<=a then (1:ℤ) else 0) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have am:=s.intt;have mh:=s.mid (by decide)
 have f:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl;have hp:=s.umi;have g:=b.floor.second e;have ze:=b.floor.firstEven (by omega)
 unfold zz at ze;have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-am;omega
 have f7:0<=a:=by clear*-ha;omega
 have f8:0<= τ:=by clear*-ht;omega
 have f9:0<=i:=by clear*-hn;omega
 have l:0<=m:=by clear*-mn;omega
 have n:0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-h;omega
 have o:0<=H:=by clear*-mh;omega
 have p:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have q:0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have r:0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have v:0<=y/\0<=1-y:=by clear*-f;split_ifs at f <;> omega
 have w:0<=-τ/\0<=-y\/0<= τ-1/\0<=y-1:=by clear*-f;split_ifs at f <;> omega
 have x:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have z:0<= τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=by clear*-pol;omega
 have aa:0<=-a/\0<=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have ab:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs <;> omega
 have ac:0<=(8*a+20*ρ-8*τ)-1\/0<=-τ\/0<=H-a-1:=by clear*-pos d;omega
 have ad:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have ae:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have af:0<= φ+t-2*(t/2):=by clear*-g;omega
 have ag:0<= φ+1:=by clear*-g;omega
 have ah:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have ai:0<=(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have aj:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-b e ha;by_cases c:uiu a ρ τ y t
  .have law:=(b.law c).parity.2
   simp only[zz,root1] at law;omega
  unfold uiu ufA at c;omega
 have ak:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<= φ+(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases c:uiu a ρ τ y t
  .have law:=(b.law c).second e
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at c;omega
 have k:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have al : τ = 2*(τ/2):=by clear*-h;omega
 have g1:(a%2)=a-2*(a/2):=by clear*-;omega
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 have g5:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=by clear*-;omega
 have g7:0<=((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)):=by clear*-;omega
 unfold bxHj12;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f3;omega
 .clear*-f4;omega
 .clear*-f5;omega
 .clear*-f6;omega
 .clear*-f7;omega
 .clear*-f8;omega
 .clear*-f9;omega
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
 .clear*-k;omega
 .clear*-al;omega
 .clear*-g1;omega
 .clear*-g2;omega
 .clear*-g5;omega
 .clear*-g7;omega
def bxHj13(H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ):Prop:=
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x1+τ/\0<=2*x1-τ))/\
 ((0<=H))/\
 ((0<=8*a+20*ρ-8*τ-16))/\
 ((0<=xC))/\
 ((0<=xC-τ+2))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<= τ-1/\0<=y-1))/\
 ((0<=a-1/\0<=-a+1))/\
 ((0<= φ+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<= τ))/\
 ((0<=a-2*x2+y+ρ-2*τ/\0<=-a+2*x2-y-ρ+2*τ))/\
 ((0<=-τ+3)\/(0<= τ-5)\/(0<=xC-τ))/\
 ((0<=4*x3-xC/\0<=-4*x3+xC))/\
 ((0<=a-x0-2*x4/\0<=-a+x0+2*x4))/\
 ((0<=-4*x3+τ/\0<=4*x3-τ+3))/\
 ((0<=a-2*x4/\0<=-a+2*x4+1))
lemma bxFj13{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 3 5 a H ρ τ y t φ i m)(g:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(f:j=1) :
  bxHj13 H a i m t (a%2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have mn:=s.mn;have hn:=s.nn;have af:=s.intt;have mh:=s.mid (by decide)
 have c:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl;have k:=b.floor.second f;have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-af;omega
 have f9:0<=i:=by clear*-hn;omega
 have q:0<=m:=by clear*-mn;omega
 have r:0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-g;omega
 have v:0<=H:=by clear*-mh;omega
 have w:0<=(8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have x:0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have z:0<=(ucQ76 2 τ)-τ+2:=by unfold ucQ76 ucQ;split_ifs <;> omega
 have aa:0<=y/\0<=1-y:=by clear*-c;split_ifs at c <;> omega
 have ab:0<=-τ/\0<=-y\/0<= τ-1/\0<=y-1:=by clear*-c;split_ifs at c <;> omega
 have ac:0<=a-1/\0<=-(a-1):=by clear*-sim;omega
 have ad:0<= φ+1:=by clear*-k;omega
 have ae:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<= φ+(a+y+ρ-2*τ):=by
  clear*-b f ha;by_cases h:uiu a ρ τ y t
  .have law:=(b.law h).second f
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at h;omega
 have n:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have e:=s.intt;clear*-e;omega
 have o:0<= τ:=by exact s.ht
 have p:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have e:=b.floor.firstEven (by omega);unfold zz at e;clear*-e;omega
 have l:0<=3-τ\/0<= τ-5\/0<=(ucQ76 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold ucQ76 ucQ;split_ifs <;> omega
 have gC:(ucQ76 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-g gq;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=by clear*-;omega
 have g4:0<= τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=by clear*-;omega
 have g5:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 unfold bxHj13;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .clear*-f6;omega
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
 .clear*-n;omega
 .clear*-o;omega
 .clear*-p;omega
 .clear*-l;omega
 .clear*-gC;omega
 .clear*-g1;omega
 .clear*-g4;omega
 .clear*-g5;omega
def bxHj14(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ):Prop:=
 ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<= τ))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x2+τ/\0<=2*x2-τ))/\
 ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
 ((0<=H))/\
 ((0<=8*a+20*ρ-8*τ))/\
 ((0<=xC))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ)\/(0<=-y))/\
 ((0<=-τ)\/(0<=8*a+20*ρ-8*τ-1)\/(0<=-x0)\/(0<=-ρ-2/\0<=3*a-8*τ))/\
 ((0<=8*a+20*ρ-8*τ-1)\/(0<= τ-1)\/(0<=-a))/\
 ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0<=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ))/\
 ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
 ((0<=t-2*x5/\0<=-t+2*x5+1))/\
 ((0<=t-2*x5+φ))/\
 ((0<= φ+1))/\
 ((0<=a+t-2*x6+y+ρ-2*τ/\0<=-a-t+2*x6-y-ρ+2*τ+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
 ((0<=4*x7-xC/\0<=-4*x7+xC))/\
 ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
 ((0<=a-2*x1/\0<=-a+2*x1+1))/\
 ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
 ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ+1))/\
 ((0<=t-2*x5/\0<=-t+2*x5+1))/\
 ((0<=-4*x7+τ/\0<=4*x7-τ+3))
lemma bxFj14{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 4 5 a H ρ τ y t φ i m)(g:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(e:j=1) :
  bxHj14 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (τ/4) (ucQ76 2 τ) y ρ τ φ:=by
 have ha:=s.ha;have ht:=s.ht;have mn:=s.mn;have hn:=s.nn;have ak:=s.intt;have mh:=s.mid (by decide)
 have k:=s.uuO;obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl;obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl;have f:=b.floor.second e;have ze:=b.floor.firstEven (by omega)
 unfold zz at ze;have f3:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have f4:0<=(a%2)/\0<=1-(a%2):=by omega
 have f5:0<=a-(a%2):=by clear*-ha;omega
 have f6:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=by clear*-ak;omega
 have f7:0<=a:=by clear*-ha;omega
 have f8:0<= τ:=by clear*-ht;omega
 have f9:0<=i:=by clear*-hn;omega
 have p:0<=m:=by clear*-mn;omega
 have q:0<= τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=by clear*-g;omega
 have r:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have v:0<=H:=by clear*-mh;omega
 have w:0<=(8*a+20*ρ-8*τ):=by clear*-d;omega
 have x:0<=(ucQ76 2 τ):=by unfold ucQ76 ucQ;split_ifs <;> omega
 have z:0<=y/\0<=1-y:=by clear*-yl yh;omega
 have aa:0<=-τ\/0<=-y:=by clear*-yu;omega
 have ab:0<=-τ\/0<=(8*a+20*ρ-8*τ)-1\/0<=-(a%2)\/0<=-ρ-2/\0<=3*a-8*τ:=by clear*-pos d;omega
 have ac:0<=(8*a+20*ρ-8*τ)-1\/0<= τ-1\/0<=-a:=by have o:=s.ht;clear*-d e0 o;omega
 have ad:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-k;omega
 have ae:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have af:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have ag:0<= φ+t-2*(t/2):=by clear*-f;omega
 have ah:0<= φ+1:=by clear*-f;omega
 have ai:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have aj:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<= φ+(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases h:uiu a ρ τ y t
  .have law:=(b.law h).second e
   simp only[zz,root1,fee64,ufA] at law;omega
  unfold uiu ufA at h;omega
 have l:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have c:=s.intt;clear*-c;omega
 have n:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have c:=b.floor.firstEven (by omega);unfold zz at c;clear*-c;omega
 have gC:(ucQ76 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-g gq;unfold ucQ76 ucQ;split_ifs <;> omega
 have g1:(a%2)=a-2*(a/2):=by clear*-;omega
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=by clear*-;omega
 have g4:0<= ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=by clear*-;omega
 have g5:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-;omega
 have g6:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=by clear*-;omega
 have g8:0<= τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=by clear*-;omega
 unfold bxHj14;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
 .clear*-l;omega
 .clear*-n;omega
 .clear*-gC;omega
 .clear*-g1;omega
 .clear*-g2;omega
 .clear*-g4;omega
 .clear*-g5;omega
 .clear*-g6;omega
 .clear*-g8;omega
def bxRj10:Rate:=⟨11839362,1850984,393693,611756,107903,38338,426875⟩
lemma bxLj10k0(H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ)(b:bxHj10 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=925496*H+3074504*a+107903*i+426875*m-611756*x0+384310*y+7686260*ρ-4199993*τ+1850978*φ+11839362:=by
 obtain ⟨⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,_,f9,f10,_,f13,f14,_,_,⟨f19,f19_1⟩,f20,_,f23,_,_,f28,f39,_,f116,_,_⟩:=b
 by_contra! bad0
 have bad:0<=-925496*H-3074504*a-107903*i-426875*m+611756*x0-384310*y-7686260*ρ+4199993*τ-1850978*φ-11839363:=by clear*-bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(rcases f23 with f23|f23|f23<;>[linarith;(rcases f39 with f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f116 with f116|f116|f116|f116<;>linarith);linarith;linarith;linarith;linarith;(rcases f116 with f116|f116|f116|f116<;>linarith)]);(rcases f39 with f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39<;>linarith)])]
lemma bxSj10k0{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 0 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:j=1) :
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125489*(τ)+1850978*(φ)+107903*(i)+426875*(m)-611756*((a%2))+11839362:=by
 have e:=bxLj10k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFj10 s d b c);linarith only[e]
lemma bxLj10k1(H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ:ℤ)(b:bxHj11 H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ) :
 0<=925496*H+3074504*a+107903*i+426875*m-611756*x0+384310*y+7686260*ρ-4199993*τ+1850978*φ+1850984:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,_,f16,⟨f19,f19_1⟩,f20,f21,f23,f24,f26,f27,⟨f31,f31_1⟩,⟨f32,f32_1⟩,f33,f34,f45,⟨f111,_⟩,f104,⟨gdv,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g4,_⟩,⟨g5,_⟩,⟨_,g6_1⟩⟩:=b
 by_contra! bad0
 have bad:0<=-925496*H-3074504*a-107903*i-426875*m+611756*x0-384310*y-7686260*ρ+4199993*τ-1850978*φ-1850985:=by clear*-bad0;omega
 rcases f26 with f26|⟨f26,f26_1⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x5 0<;>[linarith;(cases bpT ρ (-1)<;>[(rcases f24 with f24|f24<;>[(cases bpT x1 2<;>[linarith;(cases bpT x5 1<;>[linarith;(rcases f27 with f27|f27|f27|f27|f27|f27|f27<;>[(cases bpT x3 (-1)<;>[(cases bpT a 8<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT x5 2<;>[linarith;(cases bpT ρ (-4)<;>[(cases bpT x3 (-2)<;>[(cases bpT x5 3<;>linarith);linarith]);(cases bpT x1 5<;>[(cases bpT x4 3<;>linarith);(cases bpT t 5<;>linarith)])])])])]);(cases bpT x0 1<;>linarith)]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 3<;>[linarith;(cases bpT ρ (-2)<;>linarith)])]);linarith;linarith;(cases bpT x1 4<;>[linarith;(cases bpT x5 2<;>[linarith;(cases bpT ρ (-4)<;>[(cases bpT x3 (-2)<;>[(cases bpT x5 3<;>linarith);linarith]);(cases bpT x1 5<;>[(cases bpT x4 3<;>linarith);(cases bpT t 5<;>linarith)])])])]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 3<;>[linarith;(cases bpT ρ (-2)<;>linarith)])]);linarith])])]);(cases bpT t 4<;>[linarith;(cases bpT x5 2<;>linarith)])]);(cases bpT x3 0<;>[(cases bpT a 2<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x4 1<;>linarith)])]);linarith])])]);(rcases f23 with f23|f23|f23<;>[linarith;(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT t 2<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>[linarith;(cases bpT x2 1<;>linarith)]);(cases bpT τ 2<;>[(cases bpT x2 1<;>linarith);linarith])]);(cases bpT x5 1<;>[linarith;(cases bpT xC 1<;>[(cases bpT H 1<;>[(cases bpT x1 2<;>linarith);(cases bpT x1 2<;>linarith)]);(cases bpT τ 3<;>[(cases bpT H 1<;>[(cases bpT x1 2<;>linarith);(cases bpT x1 2<;>linarith)]);(cases bpT x2 2<;>linarith)])])])]);(cases bpT x2 1<;>linarith);linarith]);(cases bpT x2 1<;>linarith);linarith;(rcases f21 with f21|f21|f21|f21<;>linarith);linarith;(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT x4 1<;>[(cases bpT t 2<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>linarith);linarith]);linarith]);linarith]);(cases bpT x2 1<;>linarith);linarith])]);(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x5 2<;>[(cases bpT x1 2<;>[(cases bpT t 2<;>linarith);(cases bpT x3 0<;>linarith)]);(cases bpT ρ (-1)<;>[(rcases f104 with f104|f104|f104<;>[(cases bpT x2 2<;>[(cases bpT x5 3<;>linarith);linarith]);linarith;(cases bpT x2 2<;>[(cases bpT x5 3<;>linarith);linarith])]);linarith])])]);(cases bpT x2 1<;>[linarith;(cases bpT x5 0<;>[linarith;(cases bpT φ 2<;>[(cases bpT t 1<;>[linarith;(cases bpT ρ 1<;>[(cases bpT t 2<;>[linarith;(cases bpT x5 1<;>[linarith;(cases bpT φ 1<;>[(cases bpT t 3<;>[linarith;(cases bpT φ 0<;>[(cases bpT t 4<;>[linarith;(cases bpT x5 2<;>linarith)]);(cases bpT x5 2<;>[(cases bpT H 4<;>linarith);linarith])])]);(cases bpT H 2<;>linarith)])])]);linarith])]);(cases bpT ρ 1<;>linarith)])])]);(cases bpT x2 1<;>linarith);linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x4 1<;>[(cases bpT x5 2<;>[(cases bpT x3 0<;>linarith);(cases bpT x1 2<;>[linarith;(cases bpT ρ (-1)<;>linarith)])]);linarith])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x3 0<;>[(cases bpT x1 2<;>[linarith;(cases bpT x5 3<;>linarith)]);linarith])]);(cases bpT x2 1<;>[linarith;(cases bpT ρ 1<;>[(cases bpT x5 1<;>[linarith;(cases bpT φ 1<;>[(cases bpT t 3<;>[linarith;(cases bpT φ 0<;>[(cases bpT t 4<;>[linarith;(cases bpT x5 2<;>linarith)]);(cases bpT x5 2<;>[(cases bpT H 4<;>linarith);linarith])])]);(cases bpT t 3<;>linarith)])]);linarith])]);(cases bpT x2 1<;>linarith);linarith;linarith;(cases bpT x2 1<;>linarith)])])]
lemma bxSj10k1{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 1 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:j=1) :
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125489*(τ)+1850978*(φ)+107903*(i)+426875*(m)-611756*((a%2))+1850984:=by
 have e:=bxLj10k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFj11 s d b c);linarith only[e]
lemma bxLj10k2(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ:ℤ)(b:bxHj12 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ) :
 0<=925496*H+3074504*a+107903*i+426875*m-611756*x0-38338*xA+384310*y+7686260*ρ-4199993*τ+1850978*φ:=by
 obtain ⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,_,_,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,f28,⟨f35,f35_1⟩,⟨f36,f36_1⟩,f37,f38,⟨f39,f39_1⟩,⟨f42,_⟩,f48,f49,⟨f111,_⟩,_,⟨g1,_⟩,⟨g2,g2_1⟩,⟨_,g5_1⟩,⟨_,g7_1⟩⟩:=b
 by_contra! bad0
 have bad:0<=-925496*H-3074504*a-107903*i-426875*m+611756*x0+38338*xA-384310*y-7686260*ρ+4199993*τ-1850978*φ-1:=by clear*-bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(rcases f22 with f22|f22<;>[linarith;(cases bpT t 1<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT x4 0<;>linarith);linarith]);(cases bpT x1 1<;>[(cases bpT ρ 0<;>[linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>linarith)]);(cases bpT t 2<;>[(cases bpT x3 1<;>linarith);(cases bpT x1 2<;>[(cases bpT x4 1<;>linarith);(cases bpT t 3<;>[(cases bpT x4 1<;>linarith);(cases bpT x1 3<;>linarith)])])])])])]);(rcases f28 with f28|f28|f28<;>[(rcases f21 with f21|f21|f21|f21<;>[linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x5 0<;>[linarith;(cases bpT ρ 1<;>linarith)]);(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT ρ 1<;>linarith);linarith;linarith;linarith;linarith])]);(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>linarith);(cases bpT x4 1<;>[linarith;(cases bpT x6 2<;>[(cases bpT x5 1<;>[(cases bpT x3 0<;>linarith);linarith]);(cases bpT x1 1<;>[linarith;(cases bpT x2 1<;>linarith)])])]);linarith;linarith;linarith;linarith]);(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>linarith);(cases bpT x4 1<;>[linarith;(cases bpT x1 1<;>[(cases bpT ρ 1<;>linarith);(cases bpT x5 2<;>linarith)])]);linarith;linarith;linarith;linarith])])]);linarith;linarith]);linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x3 0<;>[(cases bpT x4 1<;>linarith);linarith]);(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x3 0<;>[(cases bpT x5 0<;>[linarith;(cases bpT x4 1<;>linarith)]);linarith]);linarith;linarith;linarith;linarith])]);(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x1 2<;>linarith)]);(cases bpT x4 1<;>[linarith;(cases bpT x1 1<;>[(cases bpT ρ 1<;>linarith);(cases bpT τ 2<;>linarith)])]);linarith;linarith;linarith;linarith]);(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT x1 2<;>linarith)]);(cases bpT x4 1<;>[linarith;(cases bpT x1 1<;>[(cases bpT ρ 1<;>linarith);(cases bpT x5 2<;>[linarith;(cases bpT ρ 0<;>linarith)])])]);linarith;linarith;linarith;linarith])])])])]
lemma bxSj10k2{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 2 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:j=1) :
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125489*(τ)+1850978*(φ)+107903*(i)+426875*(m)-611756*((a%2))-38338*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have e:=bxLj10k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFj12 s d b c);linarith only[e]
lemma bxLj10k3(H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ)(b:bxHj13 H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ) :
 0<=925496*H+3074504*a+107903*i+426875*m-611756*x0+384310*y+7686260*ρ-4199993*τ+1850978*φ-393693:=by
 obtain ⟨⟨f6,f6_1⟩,f9,f10,_,f13,f14,_,_,⟨f19,f19_1⟩,_,⟨f22,f22_1⟩,f27,f38,_,f112,_,_,_,⟨g1,_⟩,_,⟨_,g5_1⟩⟩:=b
 by_contra! bad0
 have bad:0<=-925496*H-3074504*a-107903*i-426875*m+611756*x0-384310*y-7686260*ρ+4199993*τ-1850978*φ+393692:=by clear*-bad0;omega
 rcases f38 with f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38<;>linarith
lemma bxSj10k3{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 3 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:j=1) :
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125489*(τ)+1850978*(φ)+107903*(i)+426875*(m)-611756*((a%2))-393693:=by
 have e:=bxLj10k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFj13 s d b c);linarith only[e]
lemma bxLj10k4(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ)(b:bxHj14 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ) :
 0<=925496*H+3074504*a+107903*i+426875*m-611756*x0+384310*y+7686260*ρ-4199993*τ+1850978*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,⟨f19,f19_1⟩,f20,f24,f30,f31,⟨f33,f33_1⟩,⟨f34,f34_1⟩,f35,f36,⟨f37,f37_1⟩,f47,⟨_,f111_1⟩,⟨f113,f113_1⟩,⟨gC,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,_,⟨g5,_⟩,⟨_,g6_1⟩,⟨g8,_⟩⟩:=b
 by_contra! bad0
 have bad:0<=-925496*H-3074504*a-107903*i-426875*m+611756*x0-384310*y-7686260*ρ+4199993*τ-1850978*φ-1:=by clear*-bad0;omega
 rcases f31 with f31|f31|f31<;>[(rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47<;>[(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x4 1<;>linarith)]);linarith;(cases bpT x4 1<;>linarith)])]);linarith;(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT x6 0<;>[linarith;(cases bpT x0 1<;>linarith)])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT τ 1<;>linarith)])])]);linarith;linarith;linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT τ 1<;>[(cases bpT x5 0<;>[linarith;(cases bpT ρ 0<;>[linarith;(cases bpT x4 1<;>linarith)])]);(rcases f20 with f20|f20<;>[linarith;(cases bpT x2 1<;>linarith)])]);(rcases f20 with f20|f20<;>[linarith;(rcases f24 with f24|f24|f24|⟨f24,f24_1⟩<;>[linarith;(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>linarith);linarith])]);(cases bpT x5 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);linarith])])]);(rcases f20 with f20|f20<;>[(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x4 1<;>linarith)]);linarith;(cases bpT x4 1<;>linarith)])]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>[(cases bpT x4 0<;>linarith);linarith]);linarith])]);(cases bpT x2 1<;>linarith);(cases bpT x4 0<;>linarith)])])]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT x6 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>[(cases bpT t 1<;>[linarith;(cases bpT τ 1<;>linarith)]);linarith]);linarith])])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT τ 1<;>linarith)])])]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT x6 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>linarith);linarith])])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT τ 1<;>linarith)])])]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT x6 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>linarith);linarith])])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT τ 1<;>linarith)])])]);(rcases f30 with f30|f30|f30<;>[(cases bpT x4 1<;>linarith);linarith;(cases bpT x4 1<;>linarith)])]);(rcases f30 with f30|f30|f30<;>[(cases bpT t 1<;>[(cases bpT x5 0<;>linarith);(cases bpT x1 1<;>[(rcases f20 with f20|f20<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x4 1<;>linarith)]);linarith]);(cases bpT x3 0<;>[(cases bpT x5 1<;>[linarith;(cases bpT ρ (-1)<;>[(cases bpT a 6<;>[linarith;(cases bpT x1 3<;>[linarith;(cases bpT x5 2<;>linarith)])]);linarith])]);linarith])])]);linarith;(cases bpT x5 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);linarith])])]);(rcases f30 with f30|f30|f30<;>[(cases bpT x4 1<;>[(cases bpT x5 0<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x3 0<;>[(cases bpT x4 2<;>linarith);linarith])])])]);linarith;(cases bpT x5 0<;>[linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);linarith])])])]
lemma bxSj10k4{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 4 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:j=1) :
 0<=384313*((8*a+20*ρ-8*τ))+925496*(H)+384310*(y)-1125489*(τ)+1850978*(φ)+107903*(i)+426875*(m)-611756*((a%2))+0:=by
 have e:=bxLj10k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFj14 s d b c);linarith only[e]
lemma bxCj10{j:ℕ}(b:j=1) :
 uAC676 ⟨384313,925496,0,384310,-1125489,0,1850978⟩ bxRj10 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info;have cap:=s.kind
 interval_cases k
 .have v:=bxSj10k0 s div info b
  norm_num [bxRj10,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=bxSj10k1 s div info b
  norm_num [bxRj10,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=bxSj10k2 s div info b
  by_cases ap:(1:ℤ)<=a <;> norm_num [bxRj10,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=bxSj10k3 s div info b
  norm_num [bxRj10,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=bxSj10k4 s div info b
  norm_num [bxRj10,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
lemma bxEj10{W A R H a S U C B n0 n1 v d E i m:ℤ}(b:Bounds W A R H a S U C B)(uc:4*U<=W+n0+n1)(c:bxRj10.total
  ((⟨384313,925496,0,384310,-1125489,0,1850978⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A a (262144+U) C B) n0 n1 v d E i m):
  boostedPaid76 bxRj10
   4199996 0 W n0 n1 v d E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b;unfold boostedPaid76;simp only[bxRj10,Rate.total,Mix.eval] at c ⊢;norm_num;rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,c,uc]
def bxRj11:Rate:=⟨5530656,1514610,7480163,100359,107903,38338,426875⟩
lemma bxLj11k0(H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ)(b:bxHj10 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0<=1139432*H+2860568*a+107903*i+426875*m-100359*x0+206743*xC+331725*y+7151420*ρ-4199996*τ+1514604*φ+5530656:=by
 obtain ⟨⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f22,f23,⟨_,f26_1⟩,f27,f28,f39,⟨f113,f113_1⟩,f116,⟨_,g1_1⟩,⟨g6,_⟩⟩:=b
 by_contra! bad0
 have bad:0<=-1139432*H-2860568*a-107903*i-426875*m+100359*x0-206743*xC-331725*y-7151420*ρ+4199996*τ-1514604*φ-5530657:=by clear*-bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x2 0<;>[linarith;(rcases f22 with f22|f22<;>[linarith;(cases bpT x3 1<;>[linarith;(cases bpT x5 2<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x2 1<;>linarith)])])])])]);(rcases f23 with f23|f23|f23<;>[linarith;(rcases f39 with f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f116 with f116|f116|f116|f116<;>linarith);linarith;linarith;linarith;linarith;(rcases f116 with f116|f116|f116|f116<;>linarith)]);(rcases f39 with f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x1 1<;>linarith);(cases bpT x1 1<;>linarith);linarith;linarith;linarith;linarith])])]
lemma bxSj11k0{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 0 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:j=1) :
 0<=357571*((8*a+20*ρ-8*τ))+1139432*(H)+331725*(y)-1339428*(τ)+206743*(ucQ76 2 τ)+1514604*(φ)+107903*(i)+426875*(m)-100359*((a%2))+5530656:=by
 have e:=bxLj11k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFj10 s d b c);linarith only[e]
lemma bxLj11k1(H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ:ℤ)(b:bxHj11 H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ) :
 0<=1139432*H+2860568*a+107903*i+426875*m-100359*x0+206743*xC+331725*y+7151420*ρ-4199996*τ+1514604*φ+1514610:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f21,f23,f24,f26,f27,⟨f31,f31_1⟩,⟨f32,f32_1⟩,f33,f34,f45,⟨f111,_⟩,_,_,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g4,_⟩,⟨g5,_⟩,_⟩:=b
 by_contra! bad0
 have bad:0<=-1139432*H-2860568*a-107903*i-426875*m+100359*x0-206743*xC-331725*y-7151420*ρ+4199996*τ-1514604*φ-1514611:=by clear*-bad0;omega
 rcases f26 with f26|⟨f26,f26_1⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x5 0<;>[linarith;(cases bpT ρ (-1)<;>[(rcases f24 with f24|f24<;>[(cases bpT x1 2<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x5 1<;>[linarith;(rcases f27 with f27|f27|f27|f27|f27|f27|f27<;>[(cases bpT x3 (-1)<;>[(cases bpT a 8<;>[linarith;(cases bpT x1 4<;>[linarith;(cases bpT t 4<;>[linarith;(cases bpT x5 2<;>[linarith;(cases bpT ρ (-4)<;>[(cases bpT x3 (-2)<;>[(cases bpT x5 3<;>linarith);linarith]);(cases bpT x1 5<;>[(cases bpT x4 3<;>linarith);(cases bpT t 5<;>linarith)])])])])])]);(cases bpT x0 1<;>[(cases bpT H 0<;>[linarith;(cases bpT a 5<;>linarith)]);linarith])]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 3<;>[linarith;(cases bpT ρ (-2)<;>linarith)])]);linarith;linarith;(cases bpT x1 4<;>[linarith;(cases bpT t 4<;>[linarith;(cases bpT x5 2<;>[linarith;(cases bpT ρ (-4)<;>[(cases bpT x3 (-2)<;>[(cases bpT x5 3<;>linarith);linarith]);(cases bpT x1 5<;>[(cases bpT x4 3<;>linarith);(cases bpT t 5<;>linarith)])])])])]);(cases bpT x1 3<;>[(cases bpT x4 2<;>linarith);(cases bpT t 3<;>[linarith;(cases bpT ρ (-2)<;>linarith)])]);linarith])])])]);linarith]);(cases bpT x3 0<;>[(cases bpT a 2<;>[linarith;(cases bpT x1 1<;>[linarith;(cases bpT x4 1<;>linarith)])]);linarith])])]);(rcases f23 with f23|f23|f23<;>[linarith;(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT t 2<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>[linarith;(cases bpT x2 1<;>linarith)]);(cases bpT τ 2<;>[(cases bpT x2 1<;>linarith);linarith])]);(cases bpT x5 1<;>[linarith;(cases bpT xC 1<;>[(cases bpT H 1<;>[(cases bpT x1 2<;>[linarith;(cases bpT t 3<;>linarith)]);linarith]);(cases bpT τ 3<;>[(cases bpT H 1<;>[(cases bpT x1 2<;>linarith);linarith]);(cases bpT x2 2<;>linarith)])])])]);(cases bpT x2 1<;>linarith);linarith]);(cases bpT x2 1<;>[linarith;(cases bpT x5 0<;>[linarith;(cases bpT x3 1<;>[(cases bpT ρ 1<;>linarith);linarith])])]);linarith;(rcases f21 with f21|f21|f21|f21<;>linarith);linarith;(rcases f21 with f21|f21|f21|f21<;>[linarith;(cases bpT x4 1<;>[(cases bpT t 2<;>[(cases bpT x1 1<;>[(cases bpT t 1<;>linarith);(cases bpT τ 2<;>linarith)]);(cases bpT x5 1<;>[linarith;(cases bpT H 0<;>linarith)])]);linarith]);(cases bpT x2 1<;>linarith);linarith])]);(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x5 1<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x3 0<;>[(cases bpT t 4<;>[linarith;(cases bpT x5 2<;>[linarith;(cases bpT ρ (-1)<;>linarith)])]);linarith])])])])]);(cases bpT x2 1<;>[linarith;(cases bpT x5 0<;>[linarith;(cases bpT φ 2<;>[(cases bpT t 1<;>[linarith;(cases bpT ρ 1<;>[(cases bpT t 2<;>[linarith;(cases bpT x5 1<;>[linarith;(cases bpT φ 1<;>[(cases bpT t 3<;>linarith);(cases bpT H 2<;>linarith)])])]);linarith])]);(cases bpT x4 (-1)<;>[(cases bpT x2 2<;>linarith);(cases bpT t 1<;>[linarith;(cases bpT H 0<;>[linarith;(cases bpT a 2<;>[(cases bpT ρ 1<;>linarith);linarith])])])])])])]);(cases bpT x2 1<;>linarith);linarith;(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>[linarith;(cases bpT x5 0<;>[linarith;(cases bpT φ 3<;>[(cases bpT t 1<;>[linarith;(cases bpT H 0<;>[(cases bpT x1 1<;>[linarith;(cases bpT x4 0<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x5 1<;>linarith)])])])]);(cases bpT a 2<;>[(cases bpT ρ 1<;>linarith);(cases bpT x1 1<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x5 1<;>[linarith;(cases bpT ρ 0<;>[(cases bpT x3 0<;>[(cases bpT t 4<;>[linarith;(cases bpT x5 2<;>[linarith;(cases bpT x1 2<;>linarith)])]);linarith]);linarith])])])])])])]);(cases bpT x4 (-1)<;>linarith)])])])])])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[linarith;(rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x2 1<;>linarith);(cases bpT x2 1<;>[linarith;(cases bpT ρ 1<;>[(cases bpT x5 1<;>[linarith;(cases bpT φ 1<;>[(cases bpT t 3<;>linarith);linarith])]);linarith])]);(cases bpT x2 1<;>linarith);linarith;linarith;linarith])])]
lemma bxSj11k1{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 1 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:j=1) :
 0<=357571*((8*a+20*ρ-8*τ))+1139432*(H)+331725*(y)-1339428*(τ)+206743*(ucQ76 2 τ)+1514604*(φ)+107903*(i)+426875*(m)-100359*((a%2))+1514610:=by
 have e:=bxLj11k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFj11 s d b c);linarith only[e]
lemma bxLj11k2(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ:ℤ)(b:bxHj12 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ) :
 0<=1139432*H+2860568*a+107903*i+426875*m-100359*x0-38338*xA+206743*xC+331725*y+7151420*ρ-4199996*τ+1514604*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,_⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,_,⟨f35,f35_1⟩,⟨f36,f36_1⟩,f37,f38,⟨f39,f39_1⟩,⟨f42,f42_1⟩,f48,f49,⟨f111,_⟩,⟨gdv,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,_,_⟩:=b
 by_contra! bad0
 have bad:0<=-1139432*H-2860568*a-107903*i-426875*m+100359*x0+38338*xA-206743*xC-331725*y-7151420*ρ+4199996*τ-1514604*φ-1:=by clear*-bad0;omega
 rcases f21 with f21|f21|f21|f21<;>[(rcases f22 with f22|f22<;>[linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT x4 0<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith)]);(cases bpT t 1<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x1 1<;>[(cases bpT ρ 0<;>linarith);(cases bpT x3 1<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x4 1<;>linarith)])])])]);linarith])])])]);(rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49<;>[(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT t 1<;>[(cases bpT x4 0<;>linarith);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith)]);linarith]);linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>[(cases bpT x4 0<;>linarith);linarith]);linarith]);linarith]);linarith;linarith;linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>[(cases bpT x4 0<;>linarith);linarith]);linarith]);(cases bpT x2 1<;>linarith)]);(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(cases bpT x3 0<;>[(rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT x4 1<;>linarith);(cases bpT x5 0<;>[(cases bpT x3 (-1)<;>linarith);(cases bpT x4 1<;>linarith)])]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>[(cases bpT x4 0<;>linarith);linarith]);linarith])]);(cases bpT x4 1<;>[linarith;(cases bpT x6 1<;>[linarith;(cases bpT ρ 1<;>linarith)])])]);(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>linarith);linarith]);linarith]);(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>[(cases bpT x4 0<;>linarith);linarith]);linarith]);linarith]);(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>[(cases bpT x4 0<;>linarith);linarith]);linarith]);linarith]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>linarith)]);(rcases f22 with f22|f22<;>[linarith;(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x4 0<;>linarith);linarith]);(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[(cases bpT ρ 0<;>linarith);(cases bpT x3 1<;>[linarith;(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x4 1<;>linarith)])])])])]);linarith])])]);(rcases f26 with ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩<;>[(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT x4 0<;>linarith);linarith]);(rcases f22 with f22|f22<;>[linarith;(rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>[linarith;(cases bpT x1 1<;>[(cases bpT ρ 0<;>linarith);(cases bpT x3 1<;>[linarith;(cases bpT t 2<;>linarith)])])]);linarith])])])]
lemma bxSj11k2{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 2 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:j=1) :
 0<=357571*((8*a+20*ρ-8*τ))+1139432*(H)+331725*(y)-1339428*(τ)+206743*(ucQ76 2 τ)+1514604*(φ)+107903*(i)+426875*(m)-100359*((a%2))-38338*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have e:=bxLj11k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFj12 s d b c);linarith only[e]
lemma bxLj11k3(H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ)(b:bxHj13 H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ) :
 0<=1139432*H+2860568*a+107903*i+426875*m-100359*x0+206743*xC+331725*y+7151420*ρ-4199996*τ+1514604*φ-7480163:=by
 obtain ⟨⟨f6,f6_1⟩,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,⟨f22,f22_1⟩,f27,f38,⟨_,f111_1⟩,f112,⟨f113,f113_1⟩,f104,⟨gC,_⟩,⟨g1,_⟩,⟨g4,_⟩,⟨_,g5_1⟩⟩:=b
 by_contra! bad0
 have bad:0<=-1139432*H-2860568*a-107903*i-426875*m+100359*x0-206743*xC-331725*y-7151420*ρ+4199996*τ-1514604*φ+7480162:=by clear*-bad0;omega
 rcases f20 with ⟨f20,f20_1⟩|⟨f20,f20_1⟩<;>[(cases bpT t 1<;>[linarith;(cases bpT ρ 1<;>linarith)]);(rcases f38 with f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases bpT τ 2<;>[(cases bpT x1 1<;>linarith);linarith]);(cases bpT x1 1<;>[linarith;(cases bpT x2 0<;>[(cases bpT ρ 2<;>[linarith;(rcases f104 with f104|f104|f104<;>[(cases bpT x1 2<;>linarith);linarith;(cases bpT φ 4<;>[(cases bpT x2 (-1)<;>[(cases bpT t 2<;>linarith);linarith]);(cases bpT xC 5<;>linarith)])])]);linarith])]);linarith;(cases bpT x1 1<;>linarith);linarith;(cases bpT x1 1<;>[linarith;(cases bpT x2 0<;>[(cases bpT ρ 2<;>[linarith;(rcases f104 with f104|f104|f104<;>linarith)]);linarith])])])]
lemma bxSj11k3{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 3 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:j=1) :
 0<=357571*((8*a+20*ρ-8*τ))+1139432*(H)+331725*(y)-1339428*(τ)+206743*(ucQ76 2 τ)+1514604*(φ)+107903*(i)+426875*(m)-100359*((a%2))-7480163:=by
 have e:=bxLj11k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFj13 s d b c);linarith only[e]
lemma bxLj11k4(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ)(b:bxHj14 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ) :
 0<=1139432*H+2860568*a+107903*i+426875*m-100359*x0+206743*xC+331725*y+7151420*ρ-4199996*τ+1514604*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,_,⟨f12,f12_1⟩,f13,f14,f15,⟨f19,f19_1⟩,f20,_,f30,f31,⟨f33,f33_1⟩,⟨f34,f34_1⟩,f35,f36,⟨f37,f37_1⟩,f47,⟨f111,f111_1⟩,⟨_,f113_1⟩,⟨gC,_⟩,_,⟨_,g2_1⟩,⟨g4,_⟩,⟨g5,_⟩,_,⟨g8,_⟩⟩:=b
 by_contra! bad0
 have bad:0<=-1139432*H-2860568*a-107903*i-426875*m+100359*x0-206743*xC-331725*y-7151420*ρ+4199996*τ-1514604*φ-1:=by clear*-bad0;omega
 rcases f31 with f31|f31|f31<;>[(rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47<;>[(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>linarith);linarith;(cases bpT x4 1<;>linarith)])]);linarith;(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(rcases f20 with f20|f20<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT x0 1<;>linarith)])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT τ 1<;>linarith)])])]);linarith;linarith;linarith;(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(rcases f20 with f20|f20<;>[(cases bpT ρ 0<;>linarith);(cases bpT τ 1<;>[(cases bpT ρ 0<;>linarith);(cases bpT x1 1<;>linarith)])]);(rcases f20 with f20|f20<;>[linarith;(cases bpT x1 1<;>linarith)]);(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);linarith])])]);(rcases f20 with f20|f20<;>[(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>linarith);linarith;(cases bpT x4 1<;>linarith)])]);(cases bpT x5 0<;>[linarith;(cases bpT x4 0<;>[(cases bpT x6 (-1)<;>[linarith;(cases bpT ρ 1<;>linarith)]);(rcases f30 with f30|f30|f30<;>[(cases bpT t 1<;>[linarith;(cases bpT ρ 0<;>linarith)]);linarith;linarith])])])]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>[(rcases f20 with f20|f20<;>linarith);linarith]);linarith])])]);linarith;(cases bpT τ 1<;>[(cases bpT x4 1<;>linarith);linarith])])]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(rcases f20 with f20|f20<;>[(cases bpT ρ 0<;>linarith);(cases bpT ρ 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>linarith);linarith])])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT τ 1<;>linarith)])])]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(rcases f20 with f20|f20<;>[(cases bpT ρ 0<;>linarith);(cases bpT ρ 0<;>[linarith;(cases bpT x6 0<;>[linarith;(cases bpT x0 1<;>[(cases bpT a 1<;>linarith);linarith])])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);(cases bpT τ 1<;>linarith)])])]);(cases bpT x4 1<;>linarith)]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(rcases f20 with f20|f20<;>[(cases bpT x1 1<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x4 1<;>linarith)]);(cases bpT x3 0<;>[(cases bpT y 1<;>[(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x5 1<;>linarith)])]);(cases bpT x5 1<;>[linarith;(cases bpT x3 (-1)<;>[linarith;(cases bpT x6 4<;>[(cases bpT ρ (-1)<;>linarith);linarith])])])]);linarith])]);(cases bpT x1 1<;>[(cases bpT t 1<;>linarith);(cases bpT x3 0<;>[(cases bpT t 2<;>[linarith;(cases bpT x1 2<;>[linarith;(cases bpT x5 1<;>linarith)])]);linarith])])]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);linarith])])]);(cases bpT x5 0<;>[linarith;(rcases f30 with f30|f30|f30<;>[(rcases f20 with f20|f20<;>[(cases bpT ρ 0<;>[linarith;(cases bpT x4 1<;>linarith)]);linarith]);linarith;(rcases f20 with f20|f20<;>[(cases bpT x4 1<;>linarith);linarith])])])]
lemma bxSj11k4{j:ℕ}{a H ρ τ y t φ i m:ℤ}(s:Site 4 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)(b:EarlyInfo68 j a ρ τ y t φ)(c:j=1) :
 0<=357571*((8*a+20*ρ-8*τ))+1139432*(H)+331725*(y)-1339428*(τ)+206743*(ucQ76 2 τ)+1514604*(φ)+107903*(i)+426875*(m)-100359*((a%2))+0:=by
 have e:=bxLj11k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bxFj14 s d b c);linarith only[e]
lemma bxCj11{j:ℕ}(b:j=1) :
 uAC676 ⟨357571,1139432,0,331725,-1339428,206743,1514604⟩ bxRj11 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info;have cap:=s.kind
 interval_cases k
 .have v:=bxSj11k0 s div info b
  norm_num [bxRj11,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=bxSj11k1 s div info b
  norm_num [bxRj11,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=bxSj11k2 s div info b
  by_cases ap:(1:ℤ)<=a <;> norm_num [bxRj11,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 .have v:=bxSj11k3 s div info b
  norm_num [bxRj11,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
 .have v:=bxSj11k4 s div info b
  norm_num [bxRj11,Rate.pen,Rate.node,Mix.eval] at v ⊢;linarith only[v]
lemma bxEj11{W A R H a S U C B n0 n1 v d E i m:ℤ}(b:Bounds W A R H a S U C B)(uc:4*U<=W+n0+n1)(c:bxRj11.total
  ((⟨357571,1139432,0,331725,-1339428,206743,1514604⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A a (262144+U) C B) n0 n1 v d E i m):
  boostedPaid76 bxRj11
   4199998 0 W n0 n1 v d E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b;unfold boostedPaid76;simp only[bxRj11,Rate.total,Mix.eval] at c ⊢;norm_num;rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,c,uc]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
