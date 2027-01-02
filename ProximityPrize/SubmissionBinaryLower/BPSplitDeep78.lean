import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BPSplice78
set_option linter.all false

set_option Elab.async false

local notation:max "Q0" h:max => (by clear * - h;omega)
local notation:max "Q1" => (by clear * - ;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
private lemma y0(a b:ℤ):a<b\/b<=a:=lt_or_ge a b
def dzr(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 b y ρ τ φ:ℤ):Prop:=
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x1+τ/\0<=2*x1-τ))/\
 ((0<=-2*x2+ρ/\0<=2*x2-ρ+1))/\
 ((0<=H+1))/\
 ((0<=8*a+20*ρ-8*τ+12))/\
 ((0<=b))/\
 ((0<=b-τ+2))/\
 ((0<=-τ+3)\/(0<=τ-5)\/(0<=b-τ))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+16)\/(0<=-3*H+7*a+20*ρ-24*τ+13)\/(0<=5*a+20*ρ-40*τ+20))/\
 ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+13))/\
 ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16))/\
 ((0<=a+t-2*x3+y+ρ-2*τ/\0<=-a-t+2*x3-y-ρ+2*τ+1))/\
 ((0<=x3-2*x4/\0<=-x3+2*x4+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+t+y+ρ-2*τ)\/(0<=-a-t+2*x3-y-ρ+2*τ))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=x3)\/(0<=-x3+2*x4))/\
 ((0<=-τ+1)\/(0<=τ-3)\/(0<=-t+1)\/(0<=t-3)\/(0<=-a-y+3)\/(0<=a+y-5)\/(0<=ρ-1)\/(0<=-ρ-1)\/(0<=-y-1)\/(0<=y-2))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=τ))/\
 ((0<=a-2*x5+y+ρ-2*τ/\0<=-a+2*x5-y-ρ+2*τ))/\
 ((0<=t-2*x6/\0<=-t+2*x6))/\
 ((0<=2*x1-τ/\0<=-2*x1+τ))/\
 ((0<=a-x0-2*x8/\0<=-a+x0+2*x8))/\
 ((0<=t-2*x6/\0<=-t+2*x6+1))/\
 ((0<=a-2*x8/\0<=-a+2*x8+1))
lemma fSJ{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(L:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
  dzr H a i m t (a%2) (τ/2) (ρ/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) ((a+y+ρ-2*τ)/2) (t/2) (τ/4) (a/2) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have F:=s.nn
 have K:=s.intt
 have mh:=s.low (by decide)
 have g:=s.node (by decide)
 obtain⟨d,Bk⟩:=s.z rfl
 have M (h:0<τ):=s.uv5 (by decide) h
 norm_num[ubQ.uhx,ubQ.ufX] at M
 have P:0<=(a%2)/\0<=1-(a%2):=by omega
 have Q:0<=a-(a%2):=Q0 ha
 have R:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=Q0 K
 have S:0<=a:=Q0 ha
 have T:0<=i:=Q0 F
 have k:0<=m:=Q0 mn
 have l:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=Q0 L
 have n:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have o:0<=H+1:=Q0 mh
 have p:0<=(8*a+20*ρ-8*τ)+12:=Q0 d
 have q:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have r:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have u:0<=3-τ\/0<=τ-5\/0<=(Ce 2 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have v:0<=y/\0<=1-y:=by clear*-g;split_ifs at g<;>omega
 have w:0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-g;split_ifs at g<;>omega
 have x:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=Q0 M
 have A:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=Q0 Bk
 have B:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=Q0 Bk
 have C:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have D:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have E:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-b c ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).agX.2
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at f
  omega
 have G:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-b c ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).Xd c |>.1
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at f
  omega
 have I:0<=1-τ\/0<=τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0<=ρ-1\/0<=-ρ-1\/0<=-y-1\/0<=y-2:=by have N:=b.bag c;clear*-N;by_contra! O;apply N<;>omega
 have y1:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have e:=s.intt;clear*-e;omega
 have y4:0<=τ:=by exact s.ht
 have y2:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have e:=b.floor.firstEven (by omega);unfold zz at e;clear*-e;omega
 have y3:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have e:=b.floor.secondEven c;clear*-e;omega
 have J:τ=2*(τ/2):=Q0 L
 have U:(a%2)=a-2*(a/2):=Q1
 have V:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=Q1
 have W:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 unfold dzr
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-P;omega
 ·clear*-Q;omega
 ·clear*-R;omega
 ·clear*-S;omega
 ·clear*-T;omega
 ·clear*-k;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-o;omega
 ·clear*-p;omega
 ·clear*-q;omega
 ·clear*-r;omega
 ·clear*-u;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-I;omega
 ·clear*-y1;omega
 ·clear*-y4;omega
 ·clear*-y2;omega
 ·clear*-y3;omega
 ·clear*-J;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
def dzs(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 b y ρ τ φ:ℤ):Prop:=
 ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<=τ))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x2+τ/\0<=2*x2-τ))/\
 ((0<=H+1))/\
 ((0<=8*a+20*ρ-8*τ+8))/\
 ((0<=b))/\
 ((0<=b-τ+2))/\
 ((0<=-τ+3)\/(0<=τ-5)\/(0<=b-τ))/\
 ((0<=-τ+7)\/(0<=τ-9)\/(0<=b-τ))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0<=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15))/\
 ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+11))/\
 ((0<=8*a+20*ρ-8*τ+7)\/(0<=H-a-1/\0<=τ-1))/\
 ((0<=a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ))/\
 ((0<=t-2*x4/\0<=-t+2*x4))/\
 ((0<=a+t-2*x5+y+ρ-2*τ/\0<=-a-t+2*x5-y-ρ+2*τ+1))/\
 ((0<=x5-2*x6/\0<=-x5+2*x6+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+t+y+ρ-2*τ)\/(0<=-a-t+2*x5-y-ρ+2*τ))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=x5)\/(0<=-x5+2*x6))/\
 ((0<=-τ+1)\/(0<=τ-3)\/(0<=-t+1)\/(0<=t-3)\/(0<=-a-y+3)\/(0<=a+y-5)\/(0<=ρ-1)\/(0<=-ρ-1)\/(0<=-y-1)\/(0<=y-2))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=t-2*x4/\0<=-t+2*x4))/\
 ((0<=2*x2-τ/\0<=-2*x2+τ))/\
 ((0<=4*x7-b/\0<=-4*x7+b))/\
 ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
 ((0<=a-2*x1/\0<=-a+2*x1+1))/\
 ((0<=-2*x2+τ/\0<=2*x2-τ+1))/\
 ((0<=a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ+1))/\
 ((0<=a+t-4*x6+y+ρ-2*τ/\0<=-a-t+4*x6-y-ρ+2*τ+3))/\
 ((0<=-4*x7+τ/\0<=4*x7-τ+3))
lemma fSK{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(g:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
  dzs H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) (τ/4) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have M:=s.intt
 have mh:=s.low (by decide)
 have f:=s.node (by decide)
 obtain⟨d,Bk,pos,first,tr⟩:=s.o rfl
 have O (h:0<τ):=s.uv5 (by decide) h
 norm_num[ubQ.uhx,ubQ.ufX] at O
 have Q:=b.floor.firstEven (by omega)
 unfold zz at Q
 have te:=b.floor.secondEven c
 have S:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have T:0<=(a%2)/\0<=1-(a%2):=by omega
 have U:0<=a-(a%2):=Q0 ha
 have V:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=Q0 M
 have W:0<=a:=Q0 ha
 have F:0<=τ:=Q0 ht
 have f9:0<=i:=Q0 hn
 have k:0<=m:=Q0 mn
 have l:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=Q0 g
 have n:0<=H+1:=Q0 mh
 have p:0<=(8*a+20*ρ-8*τ)+8:=Q0 d
 have q:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have r:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have u:0<=3-τ\/0<=τ-5\/0<=(Ce 2 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have v:0<=7-τ\/0<=τ-9\/0<=(Ce 2 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have w:0<=y/\0<=1-y:=by clear*-f;split_ifs at f<;>omega
 have x:0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-f;split_ifs at f<;>omega
 have z:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=Q0 O
 have A:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=Q0 Bk
 have B:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<=τ-1:=by clear*-d pos;omega
 have C:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q0 Q
 have D:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=Q0 te
 have E:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have G:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have I:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-b c ha;by_cases e:uiu a ρ τ y t
  ·have law:=(b.law e).agX.2
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at e
  omega
 have J:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-b c ha;by_cases e:uiu a ρ τ y t
  ·have law:=(b.law e).Xd c |>.1
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at e
  omega
 have K:0<=1-τ\/0<=τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0<=ρ-1\/0<=-ρ-1\/0<=-y-1\/0<=y-2:=by have P:=b.bag c;clear*-P;by_contra! R;apply P<;>omega
 have y1:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have N:=s.intt;clear*-N;omega
 have y3:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have N:=b.floor.secondEven c;clear*-N;omega
 have L:τ=2*(τ/2):=Q0 g
 have gC:(Ce 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-g gq;unfold Ce BG;split_ifs<;>omega
 have g1:(a%2)=a-2*(a/2):=Q1
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 have g3:0<=τ-2*(τ/2)/\0<=1-(τ-2*(τ/2)):=Q1
 have g4:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q1
 have g7:0<=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)/\0<=3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=Q1
 have g8:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 unfold dzs
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-S;omega
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-f9;omega
 ·clear*-k;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-p;omega
 ·clear*-q;omega
 ·clear*-r;omega
 ·clear*-u;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-I;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-y1;omega
 ·clear*-y3;omega
 ·clear*-L;omega
 ·clear*-gC;omega
 ·clear*-g1;omega
 ·clear*-g2;omega
 ·clear*-g3;omega
 ·clear*-g4;omega
 ·clear*-g7;omega
 ·clear*-g8;omega
def dzt(H a i m t x0 x1 x2 x3 x4 x5 b c y ρ τ φ:ℤ):Prop:=
 ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=H))/\
 ((0<=8*a+20*ρ-8*τ))/\
 ((0<=c))/\
 ((0<=c-τ+2))/\
 ((0<=-τ+3)\/(0<=τ-5)\/(0<=c-τ))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0<=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5))/\
 ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ))/\
 ((0<=-a/\0<=-b)\/(0<=a-1/\0<=b-1/\0<=-b+1))/\
 ((0<=-b+1))/\
 ((0<=t-2*x2/\0<=-t+2*x2))/\
 ((0<=-τ+1)\/(0<=τ-3)\/(0<=-t+1)\/(0<=t-3)\/(0<=-a-y+3)\/(0<=a+y-5)\/(0<=ρ-1)\/(0<=-ρ-1)\/(0<=-y-1)\/(0<=y-2))/\
 ((0<=-2*x3+τ/\0<=2*x3-τ))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=τ))/\
 ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
 ((0<=t-2*x2/\0<=-t+2*x2))/\
 ((0<=2*x3-τ/\0<=-2*x3+τ))/\
 ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
 ((0<=a-2*x1/\0<=-a+2*x1+1))
lemma fSL{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(C:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
  dzt H a i m t (a%2) (a/2) (t/2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (if (1:ℤ)<=a then (1:ℤ) else 0) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have P:=s.nn
 have B:=s.intt
 have R:=s.mid (by decide)
 have f:=s.node (by decide)
 obtain⟨d,Bk,pos,mi,tr,no4⟩:=s.d rfl
 have Q:=s.umi
 have S:=b.floor.secondEven c
 have G:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have I:0<=(a%2)/\0<=1-(a%2):=by omega
 have J:0<=a-(a%2):=Q0 ha
 have K:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=Q0 B
 have L:0<=a:=Q0 ha
 have M:0<=i:=Q0 P
 have g:0<=m:=Q0 mn
 have h:0<=H:=Q0 R
 have k:0<=(8*a+20*ρ-8*τ):=Q0 d
 have l:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have n:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have o:0<=3-τ\/0<=τ-5\/0<=(Ce 2 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have p:0<=y/\0<=1-y:=by clear*-f;split_ifs at f<;>omega
 have q:0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-f;split_ifs at f<;>omega
 have r:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=Q0 Q
 have u:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=Q0 Bk
 have v:0<=-a/\0<=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have w:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have x:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=Q0 S
 have z:0<=1-τ\/0<=τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0<=ρ-1\/0<=-ρ-1\/0<=-y-1\/0<=y-2:=by have D:=b.bag c;clear*-D;by_contra! E;apply D<;>omega
 have F:0<=τ-2*(τ/2)/\0<=2*(τ/2)-τ:=Q0 C
 have T:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have e:=s.intt;clear*-e;omega
 have W:0<=τ:=by exact s.ht
 have U:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have e:=b.floor.firstEven (by omega);unfold zz at e;clear*-e;omega
 have V:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have e:=b.floor.secondEven c;clear*-e;omega
 have A:τ=2*(τ/2):=Q0 C
 have N:(a%2)=a-2*(a/2):=Q1
 have O:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 unfold dzt
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-G;omega
 ·clear*-I;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-L;omega
 ·clear*-M;omega
 ·clear*-g;omega
 ·clear*-h;omega
 ·clear*-k;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-o;omega
 ·clear*-p;omega
 ·clear*-q;omega
 ·clear*-r;omega
 ·clear*-u;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-F;omega
 ·clear*-T;omega
 ·clear*-W;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-A;omega
 ·clear*-N;omega
 ·clear*-O;omega
def dzu(H a i m t x0 x1 x2 x3 x4 x5 b y ρ τ φ:ℤ):Prop:=
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x1+τ/\0<=2*x1-τ))/\
 ((0<=H))/\
 ((0<=8*a+20*ρ-8*τ-16))/\
 ((0<=b))/\
 ((0<=b-τ+2))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=a-1/\0<=-a+1))/\
 ((0<=t-2*x2/\0<=-t+2*x2))/\
 ((0<=a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ))/\
 ((0<=2*x1-τ/\0<=-2*x1+τ))/\
 ((0<=4*x4-b/\0<=-4*x4+b))/\
 ((0<=a-x0-2*x5/\0<=-a+x0+2*x5))/\
 ((0<=a-2*x5/\0<=-a+2*x5+1))
lemma fSM{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(c:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(r:2<=j):
  dzu H a i m t (a%2) (τ/2) (t/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have E:=s.nn
 have u:=s.intt
 have G:=s.mid (by decide)
 have v:=s.node (by decide)
 obtain⟨d,sim,tr⟩:=s.tri rfl
 have I:=b.floor.secondEven r
 have x:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=Q0 u
 have z:0<=i:=Q0 E
 have e:0<=m:=Q0 mn
 have f:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=Q0 c
 have g:0<=H:=Q0 G
 have h:0<=(8*a+20*ρ-8*τ)-16:=Q0 d
 have k:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have l:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have n:0<=y/\0<=1-y:=by clear*-v;split_ifs at v<;>omega
 have o:0<=a-1/\0<=-(a-1):=Q0 sim
 have p:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=Q0 I
 have J:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have w:=b.floor.firstEven (by omega);unfold zz at w;clear*-w;omega
 have q:τ=2*(τ/2):=Q0 c
 have C:(Ce 2 τ)=4*(τ/4):=by have D:=s.ht;clear*-c D;unfold Ce BG;split_ifs<;>omega
 have A:(a%2)=a-2*(a/2):=Q1
 have B:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 unfold dzu
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-e;omega
 ·clear*-f;omega
 ·clear*-g;omega
 ·clear*-h;omega
 ·clear*-k;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-o;omega
 ·clear*-p;omega
 ·clear*-J;omega
 ·clear*-q;omega
 ·clear*-C;omega
 ·clear*-A;omega
 ·clear*-B;omega
def dzv(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 b y ρ τ φ:ℤ):Prop:=
 ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<=τ))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x2+τ/\0<=2*x2-τ))/\
 ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
 ((0<=H))/\
 ((0<=8*a+20*ρ-8*τ))/\
 ((0<=b))/\
 ((0<=b-τ+2))/\
 ((0<=-τ+3)\/(0<=τ-5)\/(0<=b-τ))/\
 ((0<=-τ+7)\/(0<=τ-9)\/(0<=b-τ))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ)\/(0<=-y))/\
 ((0<=-τ)\/(0<=8*a+20*ρ-8*τ-1)\/(0<=-x0)\/(0<=-ρ-2/\0<=3*a-8*τ))/\
 ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0<=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ))/\
 ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
 ((0<=t-2*x5/\0<=-t+2*x5))/\
 ((0<=a+t-2*x6+y+ρ-2*τ/\0<=-a-t+2*x6-y-ρ+2*τ+1))/\
 ((0<=x6-2*x7/\0<=-x6+2*x7+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+t+y+ρ-2*τ)\/(0<=-a-t+2*x6-y-ρ+2*τ))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=x6)\/(0<=-x6+2*x7))/\
 ((0<=-τ+1)\/(0<=τ-3)\/(0<=-t+1)\/(0<=t-3)\/(0<=-a-y+3)\/(0<=a+y-5)\/(0<=ρ-1)\/(0<=-ρ-1)\/(0<=-y-1)\/(0<=y-2))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
 ((0<=t-2*x5/\0<=-t+2*x5))/\
 ((0<=2*x2-τ/\0<=-2*x2+τ))/\
 ((0<=4*x8-b/\0<=-4*x8+b))/\
 ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
 ((0<=a-2*x1/\0<=-a+2*x1+1))/\
 ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
 ((0<=a+t-4*x7+y+ρ-2*τ/\0<=-a-t+4*x7-y-ρ+2*τ+3))/\
 ((0<=-4*x8+τ/\0<=4*x8-τ+3))
lemma fSN{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(g:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
  dzv H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) ((a+y+ρ-2*τ+t)/4) (τ/4) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have K:=s.intt
 have mh:=s.mid (by decide)
 have y6:=s.uuO
 obtain⟨⟨yl,yh⟩,yu,d,do0,Bk,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have M:=b.floor.firstEven (by omega)
 unfold zz at M
 have te:=b.floor.secondEven c
 have O:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have P:0<=(a%2)/\0<=1-(a%2):=by omega
 have Q:0<=a-(a%2):=Q0 ha
 have R:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=Q0 K
 have S:0<=a:=Q0 ha
 have T:0<=τ:=Q0 ht
 have U:0<=i:=Q0 hn
 have h:0<=m:=Q0 mn
 have k:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=Q0 g
 have l:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have n:0<=H:=Q0 mh
 have o:0<=(8*a+20*ρ-8*τ):=Q0 d
 have p:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have q:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have r:0<=3-τ\/0<=τ-5\/0<=(Ce 2 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have u:0<=7-τ\/0<=τ-9\/0<=(Ce 2 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have v:0<=y/\0<=1-y:=by clear*-yl yh;omega
 have w:0<=-τ\/0<=-y:=Q0 yu
 have x:0<=-τ\/0<=(8*a+20*ρ-8*τ)-1\/0<=-(a%2)\/0<=-ρ-2/\0<=3*a-8*τ:=by clear*-pos d;omega
 have z:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=Q0 y6
 have A:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q0 M
 have B:0<=t-2*(t/2)/\0<=-(t-2*(t/2)):=Q0 te
 have C:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have D:0<=(((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0<=1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have E:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-b c ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).agX.2
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at f
  omega
 have G:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=((a+y+ρ-2*τ+t)/2)\/0<=2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-b c ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).Xd c |>.1
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at f
  omega
 have I:0<=1-τ\/0<=τ-3\/0<=1-t\/0<=t-3\/0<=3-a-y\/0<=a+y-5\/0<=ρ-1\/0<=-ρ-1\/0<=-y-1\/0<=y-2:=by have L:=b.bag c;clear*-L;by_contra! N;apply L<;>omega
 have y1:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have e:=s.intt;clear*-e;omega
 have y2:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have e:=b.floor.firstEven (by omega);unfold zz at e;clear*-e;omega
 have y3:0<=t-2*(t/2)/\0<=2*(t/2)-t:=by have e:=b.floor.secondEven c;clear*-e;omega
 have J:τ=2*(τ/2):=Q0 g
 have gC:(Ce 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-g gq;unfold Ce BG;split_ifs<;>omega
 have V:(a%2)=a-2*(a/2):=Q1
 have W:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 have F:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=Q1
 have g8:0<=(a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)/\0<=3-((a+y+ρ-2*τ+t)-4*((a+y+ρ-2*τ+t)/4)):=Q1
 have g9:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q1
 unfold dzv
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-O;omega
 ·clear*-P;omega
 ·clear*-Q;omega
 ·clear*-R;omega
 ·clear*-S;omega
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-h;omega
 ·clear*-k;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-o;omega
 ·clear*-p;omega
 ·clear*-q;omega
 ·clear*-r;omega
 ·clear*-u;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-I;omega
 ·clear*-y1;omega
 ·clear*-y2;omega
 ·clear*-y3;omega
 ·clear*-J;omega
 ·clear*-gC;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-g8;omega
 ·clear*-g9;omega
def a8X:tK:=⟨5761439,2880727,4477129,1015240,107903,728414,22467⟩
lemma iwO(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 n y ρ τ φ:ℤ)(p:dzr H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 n y ρ τ φ):
 0<=2533632*H+1466368*a+107903*i+22467*m-1015240*x0+3596438*n-399113*y+3678920*ρ-3999982*τ+5761439:=by
 obtain⟨⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,h,⟨f19,f19_1⟩,d,f,k,j,⟨f27,f27_1⟩,⟨f29,f29_1⟩,g,e,c,⟨y1,_⟩,y4,⟨y2,f113_1⟩,⟨y3,f114_1⟩,⟨gdv,_⟩,⟨g1,g1_1⟩,⟨g7,_⟩,⟨_,g9_1⟩⟩:=p
 by_contra! l
 have o:0<=-2533632*H-1466368*a-107903*i-22467*m+1015240*x0-3596438*n+399113*y-3678920*ρ+3999982*τ-5761440:=Q0 l
 rcases j with j|j|j<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>[(rcases k with k|k<;>linarith);linarith]);(rcases g with g|g|g|g|g|g|g|g<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases e with e|e|e|e|e|e|e|e<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases y0 x4 0<;>[linarith;(cases y0 x6 1<;>[linarith;(cases y0 x8 2<;>[(rcases c with c|c|c|c|c|c|c|c|c|c<;>linarith);(rcases f with f|f|f|f<;>[linarith;(cases y0 t 3<;>[(cases y0 ρ 0<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);linarith]);(cases y0 x4 1<;>[linarith;(cases y0 x6 2<;>linarith)])]);linarith;linarith])])])]);(cases y0 x3 0<;>[linarith;(cases y0 x6 1<;>[linarith;(cases y0 x8 2<;>[(rcases c with c|c|c|c|c|c|c|c|c|c<;>linarith);(rcases f with f|f|f|f<;>[linarith;(cases y0 t 3<;>[(cases y0 ρ 0<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);linarith]);(cases y0 x6 2<;>linarith)]);linarith;linarith])])])])]);(rcases e with e|e|e|e|e|e|e|e<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases y0 x4 0<;>[linarith;(cases y0 x6 1<;>[linarith;(cases y0 x8 2<;>[(rcases c with c|c|c|c|c|c|c|c|c|c<;>linarith);(rcases f with f|f|f|f<;>[linarith;(cases y0 t 3<;>[(cases y0 ρ 0<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);linarith]);(cases y0 x3 3<;>[(cases y0 x4 1<;>[linarith;(cases y0 x5 1<;>linarith)]);(cases y0 x2 0<;>[(cases y0 x4 2<;>[(cases y0 t 4<;>linarith);linarith]);linarith])])]);linarith;linarith])])])]);(cases y0 t 1<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>[linarith;(cases y0 x4 0<;>[(rcases h with h|h|h<;>linarith);linarith])]);(cases y0 x6 1<;>[linarith;(cases y0 x8 2<;>[(rcases c with c|c|c|c|c|c|c|c|c|c<;>linarith);(rcases f with f|f|f|f<;>[linarith;(cases y0 t 3<;>[(cases y0 x4 1<;>linarith);(cases y0 x3 3<;>[(cases y0 x5 1<;>linarith);(cases y0 x4 2<;>linarith)])]);linarith;linarith])])])])])]);(rcases g with g|g|g|g|g|g|g|g<;>[linarith;linarith;(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);linarith;linarith;linarith;(rcases e with e|e|e|e|e|e|e|e<;>[linarith;linarith;(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);linarith;linarith;linarith;(rcases c with c|c|c|c|c|c|c|c|c|c<;>[(cases y0 x1 1<;>linarith);(cases y0 x1 2<;>linarith);(cases y0 x4 0<;>[linarith;(cases y0 x5 0<;>[linarith;(cases y0 x6 1<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);linarith])])]);(cases y0 x4 1<;>[linarith;(cases y0 x6 2<;>linarith)]);(cases y0 x4 0<;>[linarith;(cases y0 x5 0<;>[(cases y0 x8 1<;>linarith);(cases y0 x6 1<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);linarith])])]);(cases y0 x8 2<;>[linarith;(cases y0 t 3<;>[(cases y0 ρ 0<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);linarith]);(cases y0 x4 1<;>[linarith;(cases y0 x6 2<;>linarith)])])]);(cases y0 x2 1<;>[(cases y0 x4 0<;>[linarith;(cases y0 x5 0<;>linarith)]);linarith]);(cases y0 x2 0<;>[(cases y0 x6 2<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);linarith]);linarith]);linarith;linarith]);(rcases c with c|c|c|c|c|c|c|c|c|c<;>[(cases y0 x1 1<;>linarith);(cases y0 x1 2<;>linarith);(cases y0 x3 0<;>[linarith;(cases y0 x5 0<;>[linarith;(cases y0 x6 1<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);linarith])])]);(cases y0 x6 2<;>linarith);(cases y0 x3 0<;>[linarith;(cases y0 x5 0<;>[(cases y0 x8 1<;>linarith);(cases y0 x6 1<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);linarith])])]);(cases y0 x8 2<;>[linarith;(cases y0 t 3<;>[(cases y0 ρ 0<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);linarith]);(cases y0 x6 2<;>linarith)])]);(cases y0 x2 1<;>[(cases y0 x3 0<;>[linarith;(cases y0 x5 0<;>linarith)]);linarith]);(cases y0 x2 0<;>[(cases y0 x6 2<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);linarith]);linarith]);linarith;linarith])]);(rcases e with e|e|e|e|e|e|e|e<;>[linarith;linarith;(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);linarith;linarith;linarith;(rcases c with c|c|c|c|c|c|c|c|c|c<;>[(cases y0 x1 1<;>linarith);(cases y0 x1 2<;>linarith);(cases y0 x4 0<;>[linarith;(cases y0 x5 0<;>[linarith;(cases y0 x3 1<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith)])])]);(cases y0 x3 3<;>[(cases y0 x4 1<;>[linarith;(cases y0 x5 1<;>linarith)]);(cases y0 x2 0<;>[(cases y0 x4 2<;>[(cases y0 t 4<;>linarith);linarith]);linarith])]);(cases y0 x4 0<;>[linarith;(cases y0 x5 0<;>[(cases y0 x8 1<;>linarith);(cases y0 x3 1<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith)])])]);(cases y0 x8 2<;>[linarith;(cases y0 t 3<;>[(cases y0 ρ 0<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);linarith]);(cases y0 x3 3<;>[(cases y0 x4 1<;>[linarith;(cases y0 x5 1<;>linarith)]);(cases y0 x2 0<;>[(cases y0 x4 2<;>[(cases y0 t 4<;>linarith);linarith]);linarith])])])]);(cases y0 x2 1<;>[(cases y0 x4 0<;>[linarith;(cases y0 x5 0<;>linarith)]);linarith]);(cases y0 x2 0<;>[(cases y0 x6 2<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);linarith]);linarith]);linarith;linarith]);(cases y0 t 1<;>[(cases y0 x3 (-1)<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>[linarith;(cases y0 ρ 1<;>[linarith;(rcases h with h|h|h<;>[(cases y0 x1 2<;>linarith);(cases y0 x1 3<;>[linarith;(cases y0 x3 (-4)<;>linarith)]);linarith])])]);(cases y0 x4 0<;>[linarith;(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith)])]);(cases y0 x6 1<;>[linarith;(cases y0 x8 2<;>[(rcases c with c|c|c|c|c|c|c|c|c|c<;>[linarith;(cases y0 x1 2<;>linarith);linarith;linarith;(cases y0 x8 1<;>linarith);linarith;linarith;linarith;linarith;linarith]);(cases y0 t 3<;>[(cases y0 x4 1<;>linarith);(cases y0 x3 3<;>[(cases y0 x5 1<;>linarith);(cases y0 x4 2<;>linarith)])])])])])])])]
lemma iwY{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(Ce 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))+5761439:=by
 have e:=iwO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fSJ s d b c)
 linarith only[e]
lemma iwP(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 k y ρ τ φ:ℤ)(r:dzs H a i m t x0 x1 x2 x3 x4 x5 x6 x7 k y ρ τ φ):
 0<=2533632*H+1466368*a+107903*i+22467*m-1015240*x0+3596438*k-399113*y+3678920*ρ-3999982*τ+2880727:=by
 obtain⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,oK,jW,kI,e,l,⟨f19,f19_1⟩,c,j,h,n,⟨f31,f31_1⟩,⟨f32,f32_1⟩,⟨f33,f33_1⟩,⟨f35,f35_1⟩,g,f,d,⟨y1,_⟩,_,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g3,_⟩,_,⟨g7,g7_1⟩,⟨g8,_⟩⟩:=r
 by_contra! o
 have q:0<=-2533632*H-1466368*a-107903*i-22467*m+1015240*x0-3596438*k+399113*y-3678920*ρ+3999982*τ-2880728:=Q0 o
 rcases n with n|⟨n,p⟩<;>[(rcases j with j|j|j|j<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(rcases h with h|h<;>[linarith;(cases y0 x1 2<;>[(cases y0 x4 1<;>[(cases y0 x5 0<;>[linarith;(cases y0 x6 0<;>[linarith;(cases y0 ρ 0<;>linarith)])]);linarith]);(cases y0 x6 1<;>[linarith;(cases y0 x3 2<;>[linarith;(cases y0 x4 2<;>[linarith;(cases y0 x6 2<;>[linarith;(cases y0 x3 3<;>[linarith;(cases y0 x1 5<;>[linarith;(cases y0 x4 3<;>[linarith;(cases y0 x5 7<;>[linarith;(cases y0 ρ (-5)<;>linarith)])])])])])])])])])]);linarith]);(rcases g with g|g|g|g|g|g|g|g<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases y0 ρ 0<;>linarith);linarith]);linarith;(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases y0 ρ 0<;>linarith);linarith]);linarith;(rcases c with ⟨c,b⟩|⟨c,b⟩<;>linarith);linarith;(rcases f with f|f|f|f|f|f|f|f<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases y0 ρ 0<;>linarith);linarith]);linarith;(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases y0 ρ 0<;>linarith);linarith]);linarith;(rcases c with ⟨c,b⟩|⟨c,b⟩<;>linarith);linarith;(cases y0 x1 1<;>[(cases y0 x6 0<;>[linarith;(cases y0 t 1<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases y0 ρ 0<;>linarith);(cases y0 x2 1<;>linarith)]);(cases y0 x3 0<;>[linarith;(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x2 1<;>linarith)])])])]);(rcases d with d|d|d|d|d|d|d|d|d|d<;>[(cases y0 x2 1<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>linarith);linarith]);(cases y0 x2 2<;>[linarith;(rcases e with e|e|e<;>[linarith;(cases y0 x2 3<;>linarith);linarith])]);(cases y0 x3 0<;>[linarith;(cases y0 x4 1<;>linarith)]);(cases y0 x1 3<;>[(cases y0 x4 2<;>linarith);(cases y0 x3 2<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x4 2<;>[linarith;(rcases e with e|e|e<;>[(cases y0 x2 2<;>linarith);linarith;linarith])])]);(cases y0 x5 4<;>[linarith;(cases y0 x6 2<;>[linarith;(cases y0 x1 4<;>[(cases y0 t 4<;>linarith);(cases y0 t 5<;>[(cases y0 ρ (-1)<;>linarith);(cases y0 x1 5<;>linarith)])])])])])]);(cases y0 x3 0<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x6 0<;>[linarith;(cases y0 k 1<;>linarith)])]);(cases y0 x4 1<;>linarith)]);(cases y0 x1 2<;>[linarith;(cases y0 t 3<;>[(cases y0 ρ 0<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>linarith);(cases y0 x6 0<;>[linarith;(cases y0 x2 2<;>[(cases y0 x3 1<;>[linarith;(cases y0 x5 2<;>[linarith;(cases y0 x6 1<;>[linarith;(cases y0 τ 2<;>linarith)])])]);linarith])])]);(cases y0 x1 3<;>[(cases y0 x4 2<;>linarith);(cases y0 x3 2<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x4 2<;>[linarith;(rcases e with e|e|e<;>[(cases y0 x2 2<;>linarith);linarith;linarith])])]);(cases y0 x5 4<;>[linarith;(cases y0 x6 2<;>[linarith;(cases y0 x1 4<;>[(cases y0 t 4<;>linarith);(cases y0 t 5<;>[(cases y0 ρ (-1)<;>linarith);(cases y0 x1 5<;>linarith)])])])])])])])]);(cases y0 x3 0<;>[(rcases e with e|e|e<;>linarith);(cases y0 x4 1<;>linarith)]);(cases y0 x3 2<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x1 3<;>[(cases y0 x4 2<;>linarith);(cases y0 t 4<;>[linarith;(cases y0 x5 3<;>[linarith;(cases y0 k 1<;>linarith)])])])]);(cases y0 x5 4<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>linarith);(cases y0 x6 2<;>[linarith;(cases y0 x1 4<;>[(cases y0 t 4<;>linarith);(cases y0 t 5<;>[(cases y0 ρ (-1)<;>linarith);(cases y0 x1 5<;>linarith)])])])])]);linarith;linarith])]);(cases y0 x1 1<;>[(cases y0 x5 0<;>[linarith;(cases y0 t 1<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases y0 ρ 0<;>linarith);(cases y0 x2 1<;>linarith)]);(cases y0 x3 0<;>[linarith;(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x2 1<;>linarith)])])])]);(rcases d with d|d|d|d|d|d|d|d|d|d<;>[(cases y0 x2 1<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>linarith);linarith]);(cases y0 x2 2<;>[linarith;(rcases e with e|e|e<;>[linarith;(cases y0 x2 3<;>linarith);linarith])]);(cases y0 x3 0<;>[linarith;(cases y0 x4 1<;>linarith)]);(cases y0 x1 3<;>[(cases y0 x4 2<;>linarith);(cases y0 x3 2<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x4 2<;>[linarith;(rcases e with e|e|e<;>[(cases y0 x2 2<;>linarith);linarith;linarith])])]);(cases y0 x5 4<;>[linarith;(cases y0 x1 4<;>[(cases y0 t 4<;>linarith);(cases y0 t 5<;>[(cases y0 ρ (-1)<;>linarith);(cases y0 x1 5<;>linarith)])])])])]);(cases y0 x3 0<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x5 0<;>[linarith;(cases y0 k 1<;>linarith)])]);(cases y0 x4 1<;>linarith)]);(cases y0 x1 2<;>[linarith;(cases y0 t 3<;>[(cases y0 x6 1<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x2 2<;>linarith)]);(cases y0 x2 1<;>linarith)]);(cases y0 x1 3<;>[(cases y0 x4 2<;>linarith);(cases y0 x3 2<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x4 2<;>[linarith;(rcases e with e|e|e<;>[(cases y0 x2 2<;>linarith);linarith;linarith])])]);(cases y0 x5 4<;>[linarith;(cases y0 x1 4<;>[(cases y0 t 4<;>linarith);(cases y0 t 5<;>[(cases y0 ρ (-1)<;>linarith);(cases y0 x1 5<;>linarith)])])])])])])]);(cases y0 x3 0<;>[(rcases e with e|e|e<;>linarith);(cases y0 x4 1<;>linarith)]);(cases y0 x3 2<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x1 3<;>[(cases y0 x4 2<;>linarith);(cases y0 t 4<;>[linarith;(cases y0 x5 3<;>[linarith;(cases y0 x6 2<;>linarith)])])])]);(cases y0 x5 4<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>linarith);(cases y0 x1 4<;>[(cases y0 t 4<;>linarith);(cases y0 t 5<;>[(cases y0 ρ (-1)<;>linarith);(cases y0 x1 5<;>linarith)])])])]);linarith;linarith])])]);(rcases f with f|f|f|f|f|f|f|f<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases y0 x6 0<;>[linarith;(cases y0 ρ 0<;>linarith)]);linarith]);linarith;(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases y0 ρ 0<;>linarith);linarith]);linarith;(rcases c with ⟨c,b⟩|⟨c,b⟩<;>linarith);linarith;(cases y0 x1 1<;>[(cases y0 x6 0<;>[linarith;(cases y0 t 1<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases y0 ρ 0<;>linarith);(cases y0 x2 1<;>linarith)]);(cases y0 x3 0<;>[linarith;(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x2 1<;>linarith)])])])]);(rcases d with d|d|d|d|d|d|d|d|d|d<;>[(cases y0 x2 1<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>linarith);linarith]);(cases y0 x2 2<;>[linarith;(rcases e with e|e|e<;>[linarith;(cases y0 x2 3<;>linarith);linarith])]);(cases y0 x3 0<;>[linarith;(cases y0 x4 1<;>linarith)]);(cases y0 x1 3<;>[(cases y0 x4 2<;>linarith);(cases y0 x3 2<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x4 2<;>[linarith;(rcases e with e|e|e<;>[(cases y0 x2 2<;>linarith);linarith;linarith])])]);(cases y0 x6 2<;>[linarith;(cases y0 x1 4<;>[(cases y0 t 4<;>linarith);(cases y0 t 5<;>[(cases y0 ρ (-1)<;>linarith);(cases y0 x1 5<;>linarith)])])])])]);(cases y0 x3 0<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x6 0<;>[linarith;(cases y0 k 1<;>linarith)])]);(cases y0 x4 1<;>linarith)]);(cases y0 x1 2<;>[linarith;(cases y0 t 3<;>[(cases y0 ρ 0<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>linarith);(cases y0 x5 1<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(rcases e with e|e|e<;>linarith)]);(cases y0 k 1<;>[(cases y0 x3 1<;>[linarith;(cases y0 x6 1<;>[linarith;(cases y0 τ 2<;>linarith)])]);(cases y0 τ 3<;>linarith)])])]);(cases y0 x1 3<;>[(cases y0 x4 2<;>linarith);(cases y0 x3 2<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x4 2<;>[linarith;(rcases e with e|e|e<;>[(cases y0 x2 2<;>linarith);linarith;linarith])])]);(cases y0 x6 2<;>[linarith;(cases y0 x1 4<;>[(cases y0 t 4<;>linarith);(cases y0 t 5<;>[(cases y0 ρ (-1)<;>linarith);(cases y0 x1 5<;>linarith)])])])])])])]);(cases y0 x3 0<;>[(rcases e with e|e|e<;>linarith);(cases y0 x4 1<;>linarith)]);(cases y0 x3 2<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x1 3<;>[(cases y0 x4 2<;>linarith);(cases y0 t 4<;>[linarith;(cases y0 k 1<;>linarith)])])]);(cases y0 x6 2<;>[linarith;(cases y0 x1 4<;>[(cases y0 t 4<;>linarith);(cases y0 t 5<;>[(cases y0 ρ (-1)<;>linarith);(cases y0 x1 5<;>linarith)])])])]);linarith;linarith])]);(cases y0 t 1<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases y0 ρ 0<;>linarith);(cases y0 ρ 1<;>[linarith;(rcases e with e|e|e<;>[(cases y0 x2 2<;>[(cases y0 x6 0<;>[linarith;(cases y0 x2 1<;>linarith)]);linarith]);(cases y0 x2 3<;>[linarith;(cases y0 x3 (-4)<;>[(cases y0 x6 (-2)<;>[(rcases l with l|l|l<;>linarith);linarith]);linarith])]);linarith])])]);(cases y0 x1 1<;>[(cases y0 x4 1<;>linarith);(rcases d with d|d|d|d|d|d|d|d|d|d<;>[(cases y0 x2 1<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>linarith);linarith]);(cases y0 x2 2<;>[linarith;(rcases e with e|e|e<;>[linarith;(cases y0 x2 3<;>[linarith;(cases y0 t 2<;>[(cases y0 x4 1<;>linarith);(cases y0 x1 2<;>linarith)])]);linarith])]);(cases y0 x3 0<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x4 1<;>linarith)]);(cases y0 x4 1<;>linarith)]);(cases y0 x1 3<;>[(cases y0 x4 2<;>linarith);(cases y0 x3 2<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x4 2<;>[linarith;(rcases e with e|e|e<;>[(cases y0 x2 2<;>linarith);linarith;linarith])])]);(cases y0 x1 4<;>[(cases y0 t 4<;>linarith);(cases y0 t 5<;>[(cases y0 ρ (-1)<;>linarith);(cases y0 x1 5<;>linarith)])])])]);(cases y0 x3 0<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x4 1<;>[linarith;(cases y0 k 1<;>[linarith;(cases y0 x2 2<;>linarith)])])]);(cases y0 x4 1<;>linarith)]);(cases y0 x1 2<;>[linarith;(cases y0 t 3<;>[(cases y0 ρ 0<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>linarith);(cases y0 x2 2<;>[(cases y0 x3 1<;>[linarith;(cases y0 τ 2<;>linarith)]);(rcases e with e|e|e<;>[linarith;(cases y0 x2 3<;>linarith);linarith])])]);(cases y0 x1 3<;>[(cases y0 x4 2<;>linarith);(cases y0 x3 2<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x4 2<;>[linarith;(rcases e with e|e|e<;>[(cases y0 x2 2<;>linarith);linarith;linarith])])]);(cases y0 x1 4<;>[(cases y0 t 4<;>linarith);(cases y0 t 5<;>[(cases y0 ρ (-1)<;>linarith);(cases y0 x1 5<;>linarith)])])])])])]);(rcases e with e|e|e<;>[(cases y0 x2 2<;>[(cases y0 x4 1<;>linarith);linarith]);(cases y0 x2 3<;>[linarith;(cases y0 t 2<;>[(cases y0 x4 1<;>linarith);(cases y0 x1 2<;>linarith)])]);linarith]);(cases y0 x3 2<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[linarith;(cases y0 x1 3<;>[(cases y0 x4 2<;>linarith);(cases y0 t 4<;>[linarith;(cases y0 x6 2<;>linarith)])])]);(cases y0 x1 4<;>[(cases y0 t 4<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>linarith);linarith]);(cases y0 t 5<;>[(cases y0 ρ (-1)<;>linarith);(cases y0 x1 5<;>linarith)])])]);linarith;linarith])])])])]);(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(rcases h with h|h<;>[linarith;(cases y0 x1 2<;>[(cases y0 x4 1<;>[(cases y0 x5 0<;>[linarith;(cases y0 x6 0<;>[linarith;(cases y0 ρ 0<;>linarith)])]);linarith]);(cases y0 x6 1<;>[linarith;(cases y0 x3 2<;>[linarith;(cases y0 x4 2<;>[linarith;(cases y0 x6 2<;>[linarith;(cases y0 x3 3<;>[linarith;(cases y0 x1 5<;>[linarith;(cases y0 x4 3<;>[linarith;(cases y0 x5 7<;>[linarith;(cases y0 ρ (-5)<;>linarith)])])])])])])])])])]);(rcases f with f|f|f|f|f|f|f|f<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases y0 x2 1<;>[linarith;(cases y0 x6 0<;>[linarith;(cases y0 t 1<;>[linarith;(cases y0 x1 1<;>[linarith;(rcases d with d|d|d|d|d|d|d|d|d|d<;>[linarith;linarith;(cases y0 x4 1<;>linarith);(cases y0 x1 3<;>[linarith;(cases y0 t 4<;>[(cases y0 x4 2<;>linarith);(cases y0 x1 4<;>[linarith;(cases y0 t 5<;>[(cases y0 x5 4<;>linarith);(cases y0 x1 5<;>[linarith;(cases y0 t 6<;>[(cases y0 x4 3<;>linarith);(cases y0 x1 6<;>[linarith;(cases y0 t 7<;>[linarith;(cases y0 x1 7<;>[linarith;(cases y0 t 8<;>linarith)])])])])])])])])]);(cases y0 x4 1<;>linarith);(cases y0 x1 2<;>[linarith;(cases y0 t 3<;>[(cases y0 x3 1<;>linarith);(cases y0 x1 3<;>[linarith;(cases y0 t 4<;>[(cases y0 x4 2<;>linarith);(cases y0 x1 4<;>[linarith;(cases y0 t 5<;>[(cases y0 x5 4<;>linarith);(cases y0 x1 5<;>[linarith;(cases y0 t 6<;>[(cases y0 x4 3<;>linarith);(cases y0 x1 6<;>[linarith;(cases y0 t 7<;>[linarith;(cases y0 x1 7<;>[linarith;(cases y0 t 8<;>linarith)])])])])])])])])])])]);(cases y0 x4 1<;>linarith);(cases y0 x1 4<;>[linarith;(cases y0 t 5<;>[(cases y0 x5 4<;>linarith);(cases y0 x1 5<;>[linarith;(cases y0 t 6<;>[(cases y0 x4 3<;>linarith);(cases y0 x1 6<;>[linarith;(cases y0 t 7<;>[linarith;(cases y0 x1 7<;>[linarith;(cases y0 t 8<;>linarith)])])])])])])]);linarith;linarith])])])])]);(cases y0 x2 1<;>[linarith;(rcases g with g|g|g|g|g|g|g|g<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases y0 x5 0<;>[linarith;(cases y0 t 1<;>[linarith;(cases y0 x1 1<;>[linarith;(rcases d with d|d|d|d|d|d|d|d|d|d<;>[linarith;linarith;(cases y0 x4 1<;>linarith);(cases y0 x1 3<;>[linarith;(cases y0 t 4<;>[(cases y0 x4 2<;>linarith);(cases y0 x1 4<;>[linarith;(cases y0 t 5<;>[(cases y0 x5 4<;>linarith);(cases y0 x1 5<;>[linarith;(cases y0 t 6<;>[(cases y0 x4 3<;>linarith);(cases y0 x1 6<;>[linarith;(cases y0 t 7<;>[linarith;(cases y0 x1 7<;>[linarith;(cases y0 t 8<;>linarith)])])])])])])])])]);(cases y0 x4 1<;>linarith);(cases y0 x1 2<;>[linarith;(cases y0 t 3<;>[(cases y0 x6 1<;>linarith);(cases y0 x1 3<;>[linarith;(cases y0 t 4<;>[(cases y0 x4 2<;>linarith);(cases y0 x1 4<;>[linarith;(cases y0 t 5<;>[(cases y0 x5 4<;>linarith);(cases y0 x1 5<;>[linarith;(cases y0 t 6<;>[(cases y0 x4 3<;>linarith);(cases y0 x1 6<;>[linarith;(cases y0 t 7<;>[linarith;(cases y0 x1 7<;>[linarith;(cases y0 t 8<;>linarith)])])])])])])])])])])]);(cases y0 x4 1<;>linarith);(cases y0 x6 2<;>[linarith;(cases y0 x1 4<;>[linarith;(cases y0 t 5<;>[linarith;(cases y0 x1 5<;>[linarith;(cases y0 t 6<;>[(cases y0 x4 3<;>linarith);(cases y0 x1 6<;>[linarith;(cases y0 t 7<;>[linarith;(cases y0 x1 7<;>[linarith;(cases y0 t 8<;>linarith)])])])])])])])]);linarith;linarith])])])]);(cases y0 t 1<;>[(cases y0 x3 0<;>linarith);(cases y0 x1 1<;>[linarith;(rcases d with d|d|d|d|d|d|d|d|d|d<;>[linarith;linarith;(cases y0 x4 1<;>linarith);(cases y0 x1 3<;>[linarith;(cases y0 t 4<;>[(cases y0 x4 2<;>linarith);(cases y0 x1 4<;>[linarith;(cases y0 t 5<;>[(cases y0 ρ (-1)<;>[linarith;(cases y0 x3 2<;>linarith)]);(cases y0 x1 5<;>[linarith;(cases y0 t 6<;>[(cases y0 x4 3<;>linarith);(cases y0 x1 6<;>[linarith;(cases y0 t 7<;>[linarith;(cases y0 x1 7<;>[linarith;(cases y0 t 8<;>linarith)])])])])])])])])]);(cases y0 x4 1<;>linarith);(cases y0 x1 2<;>[linarith;(cases y0 t 3<;>[(cases y0 x3 1<;>linarith);(cases y0 x1 3<;>[linarith;(cases y0 t 4<;>[(cases y0 x4 2<;>linarith);(cases y0 x1 4<;>[linarith;(cases y0 t 5<;>[(cases y0 ρ (-1)<;>[linarith;(cases y0 x3 2<;>linarith)]);(cases y0 x1 5<;>[linarith;(cases y0 t 6<;>[(cases y0 x4 3<;>linarith);(cases y0 x1 6<;>[linarith;(cases y0 t 7<;>[linarith;(cases y0 x1 7<;>[linarith;(cases y0 t 8<;>linarith)])])])])])])])])])])]);(cases y0 x4 1<;>linarith);(cases y0 x1 4<;>[linarith;(cases y0 t 5<;>[(cases y0 ρ (-1)<;>[linarith;(cases y0 x3 2<;>linarith)]);(cases y0 x1 5<;>[linarith;(cases y0 t 6<;>[(cases y0 x4 3<;>linarith);(cases y0 x1 6<;>[linarith;(cases y0 t 7<;>[linarith;(cases y0 x1 7<;>[linarith;(cases y0 t 8<;>linarith)])])])])])])]);linarith;linarith])])])])])])]);(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases y0 x5 1<;>[(cases y0 x6 0<;>[linarith;(cases y0 x1 1<;>[(cases y0 ρ 0<;>linarith);linarith])]);(cases y0 x4 1<;>[linarith;(cases y0 x3 2<;>linarith)])]);linarith])]);(rcases f with f|f|f|f|f|f|f|f<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(rcases g with g|g|g|g|g|g|g|g<;>[linarith;linarith;linarith;linarith;linarith;linarith;linarith;(cases y0 x4 1<;>linarith)])])]
lemma iwZ{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(Ce 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))+2880727:=by
 have e:=iwP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fSK s d b c)
 linarith only[e]
lemma iwQ(H a i m t x0 x1 x2 x3 x4 x5 n o y ρ τ φ:ℤ)(q:dzt H a i m t x0 x1 x2 x3 x4 x5 n o y ρ τ φ):
 0<=2533632*H+1466368*a+107903*i+22467*m-1015240*x0-728414*n+3596438*o-399113*y+3678920*ρ-3999982*τ:=by
 obtain⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,f13,_,jW,kI,c,⟨f19,f19_1⟩,d,j,g,h,f27,⟨f36,f36_1⟩,f,⟨y5,f110_1⟩,⟨y1,_⟩,y4,⟨y2,f113_1⟩,⟨_,f114_1⟩,⟨gdv,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩⟩:=q
 by_contra! l
 have p:0<=-2533632*H-1466368*a-107903*i-22467*m+1015240*x0+728414*n-3596438*o+399113*y-3678920*ρ+3999982*τ-1:=Q0 l
 rcases j with j|j|j|j<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>[(rcases g with g|g<;>[linarith;(cases y0 t 1<;>[(rcases h with ⟨h,e⟩|⟨h,e,k⟩<;>linarith);(cases y0 x1 1<;>[linarith;(cases y0 t 2<;>[(cases y0 x2 1<;>linarith);(cases y0 x1 2<;>[linarith;(cases y0 t 3<;>[(cases y0 ρ (-1)<;>linarith);(cases y0 x1 3<;>[linarith;(cases y0 t 4<;>[linarith;(cases y0 x1 4<;>[linarith;(cases y0 t 5<;>linarith)])])])])])])])])]);linarith]);(cases y0 x2 1<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);(rcases f with f|f|f|f|f|f|f|f|f|f<;>[(cases y0 x3 1<;>linarith);(cases y0 x3 2<;>[linarith;(rcases c with c|c|c<;>[linarith;(cases y0 x3 3<;>linarith);linarith])]);linarith;(cases y0 x2 2<;>[linarith;(cases y0 ρ 0<;>[linarith;(cases y0 x3 2<;>linarith)])]);(cases y0 x1 1<;>[(cases y0 ρ 1<;>[linarith;(rcases c with c|c|c<;>[(cases y0 x3 2<;>linarith);linarith;linarith])]);(cases y0 ρ 1<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);(rcases c with c|c|c<;>[(cases y0 x3 2<;>linarith);linarith;linarith])])]);(cases y0 x1 2<;>[linarith;(cases y0 x2 2<;>[linarith;(cases y0 ρ 0<;>[linarith;(cases y0 x3 2<;>linarith)])])]);(rcases c with c|c|c<;>[(cases y0 x3 2<;>[(cases y0 x4 1<;>[(cases y0 x1 1<;>linarith);(cases y0 x1 2<;>[(cases y0 τ 2<;>linarith);linarith])]);linarith]);(cases y0 x3 3<;>linarith);linarith]);linarith;linarith;linarith])]);(rcases d with ⟨d,b⟩|⟨d,b⟩<;>[(rcases g with g|g<;>[linarith;(cases y0 t 1<;>[(rcases h with ⟨h,e⟩|⟨h,e,k⟩<;>linarith);(cases y0 x1 1<;>[linarith;(cases y0 t 2<;>[(cases y0 x2 1<;>linarith);(cases y0 x1 2<;>[linarith;(cases y0 t 3<;>[(cases y0 ρ (-1)<;>linarith);(cases y0 x1 3<;>[linarith;(cases y0 t 4<;>[linarith;(cases y0 x1 4<;>[linarith;(cases y0 t 5<;>linarith)])])])])])])])])]);(cases y0 x2 1<;>[linarith;(cases y0 x3 1<;>[linarith;(cases y0 x4 1<;>[linarith;(cases y0 x1 2<;>[linarith;(cases y0 x2 2<;>[linarith;(cases y0 ρ 0<;>[(cases y0 x2 3<;>linarith);linarith])])])])])])]);(rcases d with ⟨d,b⟩|⟨d,b⟩<;>[(rcases g with g|g<;>[linarith;(cases y0 t 1<;>[(rcases h with ⟨h,e⟩|⟨h,e,k⟩<;>linarith);(cases y0 x1 1<;>[linarith;(cases y0 t 2<;>[(cases y0 x2 1<;>linarith);(cases y0 x1 2<;>linarith)])])])]);linarith])]
lemma iw0{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(Ce 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))-728414*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have e:=iwQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fSL s d b c)
 linarith only[e]
lemma iwR(H a i m t x0 x1 x2 x3 x4 x5 c y ρ τ φ:ℤ)(e:dzu H a i m t x0 x1 x2 x3 x4 x5 c y ρ τ φ):
 0<=2533632*H+1466368*a+107903*i+22467*m-1015240*x0+3596438*c-399113*y+3678920*ρ-3999982*τ-4477129:=by
 obtain⟨⟨f6,f6_1⟩,f9,f10,⟨f11,_⟩,f13,oK,jW,kI,⟨f19,f19_1⟩,⟨f22,f22_1⟩,⟨f25,f25_1⟩,⟨y2,f113_1⟩,⟨gdv,_⟩,⟨gC,gC_1⟩,⟨g1,_⟩,⟨_,g6_1⟩⟩:=e
 by_contra! b
 have d:0<=-2533632*H-1466368*a-107903*i-22467*m+1015240*x0-3596438*c+399113*y-3678920*ρ+3999982*τ+4477128:=Q0 b
 cases y0 x2 1<;>[linarith;(cases y0 x3 0<;>[(cases y0 ρ 2<;>[linarith;(cases y0 x4 1<;>linarith)]);(cases y0 τ 2<;>[(cases y0 x1 1<;>linarith);linarith])])]
lemma iw1{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(Ce 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))-4477129:=by
 have e:=iwR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fSM s d b c)
 linarith only[e]
lemma iwS(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 k y ρ τ φ:ℤ)(o:dzv H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 k y ρ τ φ):
 0<=2533632*H+1466368*a+107903*i+22467*m-1015240*x0+3596438*k-399113*y+3678920*ρ-3999982*τ:=by
 obtain⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,c,_,⟨f19,f19_1⟩,e,d,j,⟨f33,f33_1⟩,⟨f34,f34_1⟩,⟨f35,f35_1⟩,⟨f37,f37_1⟩,h,f,b,⟨y1,_⟩,⟨_,f113_1⟩,⟨_,f114_1⟩,⟨gdv,_⟩,⟨gC,_⟩,⟨g1,g1_1⟩,⟨_,g2_1⟩,_,⟨g8,g8_1⟩,⟨g9,_⟩⟩:=o
 by_contra! l
 have n:0<=-2533632*H-1466368*a-107903*i-22467*m+1015240*x0-3596438*k+399113*y-3678920*ρ+3999982*τ-1:=Q0 l
 rcases j with j|j|j<;>[(rcases h with h|h|h|h|h|h|h|h<;>[(cases y0 t 1<;>linarith);linarith;(cases y0 x6 0<;>[linarith;(rcases d with d|d|d|⟨d,g⟩<;>[(cases y0 t 1<;>linarith);(cases y0 x7 0<;>[linarith;(cases y0 x0 1<;>[(rcases e with e|e<;>[linarith;(cases y0 a 1<;>linarith)]);(cases y0 t 1<;>linarith)])]);(rcases e with e|e<;>[linarith;(cases y0 x7 0<;>[linarith;(cases y0 a 1<;>linarith)])]);linarith])]);linarith;linarith;linarith;(rcases e with e|e<;>[(cases y0 t 1<;>linarith);(rcases f with f|f|f|f|f|f|f|f<;>[(cases y0 t 1<;>linarith);linarith;(rcases d with d|d|d|⟨d,g⟩<;>[(cases y0 t 1<;>linarith);(cases y0 x6 0<;>[linarith;(cases y0 x7 0<;>[linarith;(cases y0 x0 1<;>[(cases y0 a 1<;>linarith);(cases y0 t 1<;>linarith)])])]);(cases y0 x6 0<;>[linarith;(cases y0 x7 0<;>[linarith;(cases y0 a 1<;>linarith)])]);linarith]);linarith;linarith;linarith;(cases y0 x7 0<;>[linarith;(cases y0 a 3<;>[(cases y0 x1 1<;>[(cases y0 t 1<;>[linarith;(rcases d with d|d|d|⟨d,g⟩<;>[linarith;(cases y0 x4 0<;>linarith);linarith;linarith])]);(cases y0 x4 0<;>[linarith;(cases y0 x2 1<;>linarith)])]);(cases y0 t 2<;>[linarith;(rcases b with b|b|b|b|b|b|b|b|b|b<;>[(cases y0 x1 2<;>linarith);(cases y0 x1 2<;>[linarith;(cases y0 x2 2<;>[linarith;(rcases c with c|c|c<;>linarith)])]);linarith;(cases y0 x1 3<;>[(cases y0 x5 2<;>linarith);(cases y0 t 4<;>[(cases y0 x5 2<;>linarith);(cases y0 x1 4<;>linarith)])]);(cases y0 x4 0<;>[(cases y0 k 1<;>[linarith;(cases y0 τ 3<;>linarith)]);(cases y0 x6 1<;>[linarith;(cases y0 τ 2<;>linarith)])]);(cases y0 t 3<;>[linarith;(cases y0 x1 3<;>[(cases y0 x5 2<;>linarith);(cases y0 t 4<;>[(cases y0 x5 2<;>linarith);(cases y0 x1 4<;>linarith)])])]);(rcases c with c|c|c<;>linarith);linarith;linarith;linarith])])])]);(cases y0 x6 0<;>[linarith;(cases y0 a 3<;>[(cases y0 x1 1<;>[(cases y0 t 1<;>[linarith;(rcases d with d|d|d|⟨d,g⟩<;>[linarith;(cases y0 x4 0<;>linarith);linarith;linarith])]);(cases y0 x4 0<;>[linarith;(cases y0 x2 1<;>linarith)])]);(cases y0 t 2<;>[linarith;(rcases b with b|b|b|b|b|b|b|b|b|b<;>[(cases y0 x1 2<;>linarith);(cases y0 x1 2<;>[linarith;(cases y0 x2 2<;>[linarith;(rcases c with c|c|c<;>linarith)])]);linarith;(cases y0 x1 3<;>[(cases y0 x5 2<;>linarith);(cases y0 t 4<;>[(cases y0 x5 2<;>linarith);(cases y0 x1 4<;>linarith)])]);(cases y0 x4 0<;>[(cases y0 k 1<;>[linarith;(cases y0 τ 3<;>linarith)]);(cases y0 x6 1<;>[linarith;(cases y0 x7 1<;>linarith)])]);(cases y0 t 3<;>[linarith;(cases y0 x1 3<;>[(cases y0 x5 2<;>linarith);(cases y0 t 4<;>[(cases y0 x5 2<;>linarith);(cases y0 x1 4<;>linarith)])])]);(rcases c with c|c|c<;>linarith);linarith;linarith;linarith])])])])])]);(rcases f with f|f|f|f|f|f|f|f<;>[(cases y0 t 1<;>linarith);linarith;(cases y0 x7 0<;>[linarith;(rcases d with d|d|d|⟨d,g⟩<;>[(cases y0 t 1<;>linarith);(cases y0 x0 1<;>[(rcases e with e|e<;>[linarith;(cases y0 a 1<;>linarith)]);(cases y0 t 1<;>linarith)]);(rcases e with e|e<;>[linarith;(cases y0 a 1<;>linarith)]);linarith])]);linarith;linarith;linarith;(rcases e with e|e<;>[(cases y0 t 1<;>linarith);(cases y0 x7 0<;>[linarith;(cases y0 a 3<;>[(cases y0 x1 1<;>[(cases y0 t 1<;>[linarith;(rcases d with d|d|d|⟨d,g⟩<;>[linarith;(cases y0 x4 0<;>linarith);linarith;linarith])]);(cases y0 x4 0<;>[linarith;(cases y0 x2 1<;>linarith)])]);(cases y0 t 2<;>[linarith;(rcases b with b|b|b|b|b|b|b|b|b|b<;>[(cases y0 x1 2<;>linarith);(cases y0 x1 2<;>[linarith;(cases y0 x2 2<;>[linarith;(rcases c with c|c|c<;>linarith)])]);linarith;(cases y0 x1 3<;>[(cases y0 x5 2<;>linarith);(cases y0 t 4<;>[(cases y0 x5 2<;>linarith);(cases y0 x1 4<;>linarith)])]);(cases y0 x4 0<;>[(cases y0 k 1<;>[linarith;(cases y0 τ 3<;>linarith)]);(cases y0 x7 1<;>[(cases y0 τ 2<;>linarith);linarith])]);(cases y0 t 3<;>[linarith;(cases y0 x1 3<;>[(cases y0 x5 2<;>linarith);(cases y0 t 4<;>[(cases y0 x5 2<;>linarith);(cases y0 x1 4<;>linarith)])])]);(rcases c with c|c|c<;>linarith);linarith;linarith;linarith])])])])]);(cases y0 t 1<;>[(cases y0 x3 1<;>[(cases y0 x4 (-1)<;>[(cases y0 k 1<;>[linarith;(cases y0 τ 3<;>linarith)]);(cases y0 x7 0<;>linarith)]);(cases y0 x2 3<;>[(rcases c with c|c|c<;>[(cases y0 x2 2<;>[(cases y0 x7 0<;>linarith);linarith]);linarith;linarith]);(cases y0 x7 (-2)<;>linarith)])]);(rcases e with e|e<;>[linarith;(cases y0 x1 1<;>[(rcases d with d|d|d|⟨d,g⟩<;>[linarith;(cases y0 x5 1<;>linarith);linarith;linarith]);(cases y0 t 2<;>[(cases y0 x5 1<;>linarith);(rcases b with b|b|b|b|b|b|b|b|b|b<;>[(cases y0 x1 2<;>linarith);(cases y0 x1 2<;>[(cases y0 x2 2<;>linarith);(cases y0 x2 2<;>[linarith;(rcases c with c|c|c<;>linarith)])]);linarith;(cases y0 x1 3<;>[(cases y0 x5 2<;>linarith);(cases y0 t 4<;>[(cases y0 x5 2<;>linarith);(cases y0 x1 4<;>linarith)])]);(cases y0 x4 0<;>[(cases y0 k 1<;>[linarith;(cases y0 x2 2<;>linarith)]);(cases y0 x7 1<;>linarith)]);(cases y0 t 3<;>[linarith;(cases y0 x1 3<;>[(cases y0 x5 2<;>linarith);(cases y0 t 4<;>[(cases y0 x5 2<;>linarith);(cases y0 x1 4<;>linarith)])])]);(rcases c with c|c|c<;>linarith);linarith;linarith;linarith])])])])])])]);(rcases e with e|e<;>[(cases y0 x7 1<;>[(cases y0 ρ 0<;>[linarith;(cases y0 x4 1<;>linarith)]);(cases y0 x3 0<;>[(cases y0 x4 2<;>[linarith;(cases y0 x5 2<;>[linarith;(cases y0 x7 2<;>[linarith;(cases y0 ρ (-2)<;>[(cases y0 x3 (-1)<;>[(cases y0 x1 4<;>[linarith;(cases y0 x5 3<;>linarith)]);linarith]);linarith])])])]);linarith])]);(cases y0 t 1<;>[linarith;(cases y0 x1 1<;>[linarith;(cases y0 t 2<;>[linarith;(cases y0 x1 2<;>[linarith;(cases y0 t 3<;>linarith)])])])])]);(rcases e with e|e<;>[(cases y0 x5 1<;>[linarith;(cases y0 x3 0<;>[(cases y0 x4 2<;>linarith);linarith])]);(cases y0 t 1<;>linarith)])]
lemma iw2{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:2<=j):
 0<=183946*((8*a+20*ρ-8*τ))+2533632*(H)-5200*(a)-399113*(y)-2528414*(τ)+3596438*(Ce 2 τ)+107903*(i)+22467*(m)-1015240*((a%2))+0:=by
 have e:=iwS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fSN s d b c)
 linarith only[e]
lemma iLk{j:ℕ}(d:2<=j):
 a9E ⟨183946,2533632,-5200,-399113,-2528414,3596438,0⟩ a8X 2 5 j:=by
 intro k a H ρ τ y t φ i m s c _ b
 have f:=s.kind
 interval_cases k
 ·have v:=iwY s c b d
  norm_num[a8X,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iwZ s c b d
  norm_num[a8X,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iw0 s c b d
  by_cases e:(1:ℤ)<=a<;>norm_num[a8X,tK.Qi,tK.node,KP.eval,e] at v ⊢<;>linarith only[v]
 ·have v:=iw1 s c b d
  norm_num[a8X,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iw2 s c b d
  norm_num[a8X,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
lemma iLm{W A R H a S U C B n0 n1 v c E i m:ℤ}
 (b:Pl W A R H a S U C B)(e:4*U<=W+n0+n1)
 (paid:a8X.total
  ((⟨183946,2533632,-5200,-399113,-2528414,3596438,0⟩:KP).eval
   (8*A+20*R-8*(262144+U)) H A a (262144+U) C B) n0 n1 v c E i m):
  ado a8X
   3999978 0 W n0 n1 v c E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,d⟩:=b
 unfold ado
 simp only[a8X,tK.total,KP.eval] at paid ⊢
 norm_num
 rcases d with d|d<;>linarith only[hm,hu,hy,he,hc,hn,hb,d,paid,e]
