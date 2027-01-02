import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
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
def dCU(H a i m x0 x1 b y ρ τ:ℤ):Prop:=
 ((0<=x0/\0 <=-x0+1)) /\
 ((0<=a-x0)) /\
 ((0<=a)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x1+τ /\ 0<=2*x1-τ+1)) /\
 ((0<=H+1)) /\
 ((0<=8*a+20*ρ-8*τ+12)) /\
 ((0<=b)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ /\ 0 <=-y)\/(0<=τ-1/\0<=y-1)) /\
 ((0 <= -τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16)) /\
 ((0 <= -τ+1)\/(0<=τ-3)\/(0<=b-τ)) /\
 ((0<=2*x1-b/\0 <=-2*x1+b))
lemma f0o{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(I:(1:ℤ)∣τ)
 (q:aa8 j a ρ τ y t φ)(E:True):
  dCU H a i m (a%2) (τ/2) (Ce 1 τ) y ρ τ:=by
 have ha:=s.ha
 have mn:=s.mn
 have C:=s.nn
 have G:=s.low (by decide)
 have c:=s.node (by decide)
 obtain⟨d,Bk⟩:=s.z rfl
 have D (h:0<τ):=s.uv5 (by decide) h
 norm_num[ubQ.uhx,ubQ.ufX] at D
 have r:0<=(a%2)/\0<=1-(a%2):=by omega
 have u:0<=a-(a%2):=Q0 ha
 have v:0<=a:=Q0 ha
 have w:0<=i:=Q0 C
 have e:0<=m:=Q0 mn
 have f:0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have g:0<=H+1:=Q0 G
 have k:0<=(8*a+20*ρ-8*τ)+12:=Q0 d
 have l:0<=(Ce 1 τ):=by unfold Ce BG;split_ifs<;>omega
 have n:0<=y/\0<=1-y:=by clear*-c;split_ifs at c<;>omega
 have o:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-c;split_ifs at c<;>omega
 have p:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=Q0 Bk
 have b:0<=1-τ \/ 0<=τ-3\/0<=(Ce 1 τ)-τ:=by have B:=s.ht;clear*-B;unfold Ce BG;split_ifs<;>omega
 have x:(Ce 1 τ)=2*(τ/2):=by have A:=s.ht;clear*-A;unfold Ce BG;split_ifs<;>omega
 unfold dCU
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-r;omega
 ·clear*-u;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-e;omega
 ·clear*-f;omega
 ·clear*-g;omega
 ·clear*-k;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-o;omega
 ·clear*-p;omega
 ·clear*-b;omega
 ·clear*-x;omega
def dCV(H a i m t x0 x1 x2 b y ρ τ:ℤ):Prop:=
 ((0 <=-a+x0+2*x1/\0<=a-x0-2*x1)) /\
 ((0<=x0/\0 <=-x0+1)) /\
 ((0<=a-x0)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=a)) /\
 ((0<=τ)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ+1)) /\
 ((0<=H+1)) /\
 ((0<=8*a+20*ρ-8*τ+8)) /\
 ((0<=b)) /\
 ((0<=b-τ+1)) /\
 ((0 <= -τ+1)\/(0<=τ-3)\/(0<=b-τ)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ /\ 0 <=-y)\/(0<=τ-1/\0<=y-1)) /\
 ((0 <= -τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0 <=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15)) /\
 ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+11)) /\
 ((0 <= -τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)) /\
 ((0<=8*a+20*ρ-8*τ+7)\/(0<=H-a-1/\0<=τ-1)) /\
 ((0<=8*a+20*ρ-8*τ+3)\/(0 <=-8*a-20*ρ+8*τ-5)\/(0<=τ-1)\/(0 <= -τ-1)\/(0<=a-8)\/(0 <=-a+6)\/(0<=H-5)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=2*x2-b/\0 <=-2*x2+b)) /\
 ((0<=a-2*x1/\0 <=-a+2*x1+1))
lemma f0p{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(T:(1:ℤ)∣τ)
 (C:aa8 j a ρ τ y t φ)(Q:True):
  dCV H a i m t (a%2) (a/2) (τ/2) (Ce 1 τ) y ρ τ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have P:=s.nn
 have A:=s.intt
 have R:=s.low (by decide)
 have c:=s.node (by decide)
 obtain⟨d,Bk,pos,first,tr⟩:=s.o rfl
 have B (h:0<τ):=s.uv5 (by decide) h
 norm_num[ubQ.uhx,ubQ.ufX] at B
 have D:0<=(a%2)-a+2*(a/2)/\0 <=-((a%2)-a+2*(a/2)):=by omega
 have E:0<=(a%2)/\0<=1-(a%2):=by omega
 have G:0<=a-(a%2):=Q0 ha
 have I:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 A
 have J:0<=a:=Q0 ha
 have K:0<=τ:=Q0 ht
 have L:0<=i:=Q0 P
 have e:0<=m:=Q0 mn
 have f:0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have g:0<=H+1:=Q0 R
 have k:0<=(8*a+20*ρ-8*τ)+8:=Q0 d
 have l:0<=(Ce 1 τ):=by unfold Ce BG;split_ifs<;>omega
 have n:0<=(Ce 1 τ)-τ+1:=by unfold Ce BG;split_ifs<;>omega
 have p:0<=1-τ \/ 0<=τ-3\/0<=(Ce 1 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have q:0<=y/\0<=1-y:=by clear*-c;split_ifs at c<;>omega
 have r:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-c;split_ifs at c<;>omega
 have u:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=Q0 B
 have v:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=Q0 Bk
 have w:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=Q0 Bk
 have x:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<=τ-1:=by clear*-d pos;omega
 have z:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<=τ-(1)\/0<=(-1)-τ \/ 0<=a-(8)\/0<=(6)-a\/0<=H-5:=Q0 first
 have b:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have S:=s.intt;clear*-S;omega
 have N:(Ce 1 τ)=2*(τ/2):=by have O:=s.ht;clear*-O;unfold Ce BG;split_ifs<;>omega
 have M:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 unfold dCV
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-I;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-L;omega
 ·clear*-e;omega
 ·clear*-f;omega
 ·clear*-g;omega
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
 ·clear*-b;omega
 ·clear*-N;omega
 ·clear*-M;omega
def dCW(H a i m t x0 x1 b c y ρ τ:ℤ):Prop:=
 ((0 <=-a+x0+2*x1/\0<=a-x0-2*x1)) /\
 ((0<=x0/\0 <=-x0+1)) /\
 ((0<=a-x0)) /\
 ((0<=a)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0<=H)) /\
 ((0<=8*a+20*ρ-8*τ)) /\
 ((0<=c)) /\
 ((0<=c-τ+1)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ /\ 0 <=-y)\/(0<=τ-1/\0<=y-1)) /\
 ((0 <= -τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0 <=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5)) /\
 ((0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)) /\
 ((0 <=-a/\0 <=-b)\/(0<=a-1/\0<=b-1/\0 <=-b+1)) /\
 ((0 <=-b+1)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0 <= -τ+1)\/(0<=τ-3)\/(0<=c-τ)) /\
 ((0<=a-x0-2*x1/\0 <=-a+x0+2*x1)) /\
 ((0<=a-2*x1/\0 <=-a+2*x1+1))
lemma f0q{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(N:(1:ℤ)∣τ)
 (w:aa8 j a ρ τ y t φ)(K:True):
  dCW H a i m t (a%2) (a/2) (if (1:ℤ)<=a then (1:ℤ) else 0) (Ce 1 τ) y ρ τ:=by
 have ha:=s.ha
 have mn:=s.mn
 have I:=s.nn
 have L:=s.mid (by decide)
 have f:=s.node (by decide)
 obtain⟨d,Bk,pos,mi,tr,no4⟩:=s.d rfl
 have J:=s.umi
 have x:0<=(a%2)-a+2*(a/2)/\0 <=-((a%2)-a+2*(a/2)):=by omega
 have z:0<=(a%2)/\0<=1-(a%2):=by omega
 have A:0<=a-(a%2):=Q0 ha
 have B:0<=a:=Q0 ha
 have C:0<=i:=Q0 I
 have g:0<=m:=Q0 mn
 have h:0<=H:=Q0 L
 have k:0<=(8*a+20*ρ-8*τ):=Q0 d
 have l:0<=(Ce 1 τ):=by unfold Ce BG;split_ifs<;>omega
 have n:0<=(Ce 1 τ)-τ+1:=by unfold Ce BG;split_ifs<;>omega
 have o:0<=y/\0<=1-y:=by clear*-f;split_ifs at f<;>omega
 have p:0 <= -τ /\ 0 <=-y\/0<=τ-1/\0<=y-1:=by clear*-f;split_ifs at f<;>omega
 have q:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=Q0 J
 have r:0<=(8*a+20*ρ-8*τ)-a+0\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(-4):=Q0 Bk
 have u:0 <=-a/\0 <=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have v:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have c:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have M:=s.intt;clear*-M;omega
 have e:0<=τ:=by exact s.ht
 have b:0<=1-τ \/ 0<=τ-3\/0<=(Ce 1 τ)-τ:=by have G:=s.ht;clear*-G;unfold Ce BG;split_ifs<;>omega
 have D:(a%2)=a-2*(a/2):=Q1
 have E:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 unfold dCW
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-C;omega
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
 ·clear*-c;omega
 ·clear*-e;omega
 ·clear*-b;omega
 ·clear*-D;omega
 ·clear*-E;omega
def dCX(H a i m x0 x2 b y ρ τ:ℤ):Prop:=
 ((0<=i)) /\
 ((0<=m)) /\
 ((0<=H)) /\
 ((0<=8*a+20*ρ-8*τ-16)) /\
 ((0<=b)) /\
 ((0<=b-τ+1)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0<=a-x0-2*x2/\0 <=-a+x0+2*x2)) /\
 ((0<=a-2*x2/\0 <=-a+2*x2+1))
lemma f0r{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(v:(1:ℤ)∣τ)
 (l:aa8 j a ρ τ y t φ)(r:True):
  dCX H a i m (a%2) (a/2) (Ce 1 τ) y ρ τ:=by
 have ha:=s.ha
 have mn:=s.mn
 have q:=s.nn
 have u:=s.mid (by decide)
 have k:=s.node (by decide)
 obtain⟨d,sim,tr⟩:=s.tri rfl
 have n:0<=i:=Q0 q
 have b:0<=m:=Q0 mn
 have c:0<=H:=Q0 u
 have e:0<=(8*a+20*ρ-8*τ)-16:=Q0 d
 have f:0<=(Ce 1 τ):=by unfold Ce BG;split_ifs<;>omega
 have g:0<=(Ce 1 τ)-τ+1:=by unfold Ce BG;split_ifs<;>omega
 have h:0<=y/\0<=1-y:=by clear*-k;split_ifs at k<;>omega
 have o:(a%2)=a-2*(a/2):=Q1
 have p:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 unfold dCX
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-n;omega
 ·clear*-b;omega
 ·clear*-c;omega
 ·clear*-e;omega
 ·clear*-f;omega
 ·clear*-g;omega
 ·clear*-h;omega
 ·clear*-o;omega
 ·clear*-p;omega
def dCY(H a i m t x0 x1 x2 x3 b y ρ τ:ℤ):Prop:=
 ((0 <=-a+x0+2*x1/\0<=a-x0-2*x1)) /\
 ((0<=x0/\0 <=-x0+1)) /\
 ((0<=a-x0)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=a)) /\
 ((0<=i)) /\
 ((0<=m)) /\
 ((0 <=-2*x2+τ /\ 0<=2*x2-τ+1)) /\
 ((0 <=-2*x3+ρ /\ 0<=2*x3-ρ+1)) /\
 ((0<=H)) /\
 ((0<=8*a+20*ρ-8*τ)) /\
 ((0<=b)) /\
 ((0 <= -τ+1)\/(0<=τ-3)\/(0<=b-τ)) /\
 ((0<=y/\0 <=-y+1)) /\
 ((0 <= -τ)\/(0 <=-y)) /\
 ((0<=τ-1)\/(0 <=-x0)\/(0<=8*a+20*ρ-8*τ-1)) /\
 ((0 <= -τ)\/(0<=8*a+20*ρ-8*τ-1)\/(0 <=-x0)\/(0 <= -ρ-2/\0<=3*a-8*τ)) /\
 ((0<=8*a+20*ρ-8*τ-1)\/(0<=τ-1)\/(0 <=-a)) /\
 ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0 <=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ)) /\
 ((0 <=-H-a+2*t-y/\0<=H+a-2*t+y)) /\
 ((0<=τ)) /\
 ((0<=2*x2-b/\0 <=-2*x2+b)) /\
 ((0<=a-2*x1/\0 <=-a+2*x1+1))
lemma f0s{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(Q:(1:ℤ)∣τ)
 (A:aa8 j a ρ τ y t φ)(N:True):
  dCY H a i m t (a%2) (a/2) (τ/2) (ρ/2) (Ce 1 τ) y ρ τ:=by
 have ha:=s.ha
 have mn:=s.mn
 have M:=s.nn
 have z:=s.intt
 have O:=s.mid (by decide)
 have c:=s.uuO
 obtain⟨⟨yl,yh⟩,yu,d,do0,Bk,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have B:0<=(a%2)-a+2*(a/2)/\0 <=-((a%2)-a+2*(a/2)):=by omega
 have C:0<=(a%2)/\0<=1-(a%2):=by omega
 have D:0<=a-(a%2):=Q0 ha
 have E:0<=2*t-a-H-y/\0 <=-(2*t-a-H-y):=Q0 z
 have G:0<=a:=Q0 ha
 have I:0<=i:=Q0 M
 have g:0<=m:=Q0 mn
 have h:0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have k:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have l:0<=H:=Q0 O
 have n:0<=(8*a+20*ρ-8*τ):=Q0 d
 have o:0<=(Ce 1 τ):=by unfold Ce BG;split_ifs<;>omega
 have p:0<=1-τ \/ 0<=τ-3\/0<=(Ce 1 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have q:0<=y/\0<=1-y:=by clear*-yl yh;omega
 have r:0 <= -τ \/ 0 <=-y:=Q0 yu
 have u:0<=τ-1\/0 <=-(a%2)\/0<=(8*a+20*ρ-8*τ)-1:=by have b:=s.ht;clear*-do0 b;omega
 have v:0 <= -τ \/ 0<=(8*a+20*ρ-8*τ)-1\/0 <=-(a%2)\/0 <= -ρ-2/\0<=3*a-8*τ:=by clear*-pos d;omega
 have w:0<=(8*a+20*ρ-8*τ)-1\/0<=τ-1\/0 <=-a:=by have b:=s.ht;clear*-d e0 b;omega
 have x:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=Q0 c
 have e:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have P:=s.intt;clear*-P;omega
 have f:0<=τ:=by exact s.ht
 have K:(Ce 1 τ)=2*(τ/2):=by have L:=s.ht;clear*-L;unfold Ce BG;split_ifs<;>omega
 have J:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q1
 unfold dCY
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-B;omega
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-I;omega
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
 ·clear*-e;omega
 ·clear*-f;omega
 ·clear*-K;omega
 ·clear*-J;omega
def btb:tK:=⟨11839362,2946117,393693,1157192,107903,38338,426875⟩
lemma iDU(H a i m x0 x1 d y ρ τ:ℤ)(e:dCU H a i m x0 x1 d y ρ τ):
 0<=1492240*H+2507760*a+107903*i+426875*m-1157192*x0+2486719*d-96681*y+6269400*ρ-4200001*τ+11839362:=by
 obtain⟨⟨_,f4_1⟩,_,_,f9,f10,⟨_,f11_1⟩,f13,oK,jW,⟨_,f18_1⟩,_,_,_,⟨_,gC_1⟩⟩:=e
 by_contra! b
 have c:0 <=-1492240*H-2507760*a-107903*i-426875*m+1157192*x0-2486719*d+96681*y-6269400*ρ+4200001*τ-11839363:=Q0 b
 linarith only[c,f10,f11_1,f13,oK,jW,f18_1,f4_1,f9,gC_1]
lemma iD9{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:True):
 0<=313470*((8*a+20*ρ-8*τ))+1492240*(H)-96681*(y)-1692241*(τ)+2486719*(Ce 1 τ)+107903*(i)+426875*(m)-1157192*((a%2))+11839362:=by
 have e:=iDU _ _ _ _ _ _ _ _ _ _ (f0o s d b c)
 linarith only[e]
lemma iDV(H a i m t x0 x1 x2 Q y ρ τ:ℤ)(W:dCV H a i m t x0 x1 x2 Q y ρ τ):
 0<=1492240*H+2507760*a+107903*i+426875*m-1157192*x0+2486719*Q-96681*y+6269400*ρ-4200001*τ+2946117:=by
 obtain⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨_,f11_1⟩,f13,oK,jW,kI,j,⟨Fk,f18_1⟩,f19,g,f,b,e,d,⟨_,f111_1⟩,⟨gC,gC_1⟩,⟨g2,g2_1⟩⟩:=W
 by_contra! M
 have c:0 <=-1492240*H-2507760*a-107903*i-426875*m+1157192*x0-2486719*Q+96681*y-6269400*ρ+4200001*τ-2946118:=Q0 M
 obtain e|⟨e,q⟩:=e
 ·obtain b|b|b:=b
  ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain f|f:=f
    ·linarith only[f,b]
    ·obtain R|R:=lt_or_ge ρ 0
     ·obtain N|N:=lt_or_ge a 2
      ·linarith only[e,f8,R,N]
      ·obtain S|S:=lt_or_ge x1 1
       ·linarith only[g2_1,N,S]
       ·obtain T|T:=lt_or_ge ρ (-1)
        ·obtain O|O:=lt_or_ge x1 2
         ·linarith only[e,f8,g2_1,T,O]
         ·obtain L|L:=lt_or_ge ρ (-2)
          ·obtain d|d|d|d|d|d|d:=d
           ·obtain P|P:=lt_or_ge a 8
            ·linarith only[d,f8,L,P]
            ·obtain U|U:=lt_or_ge x1 4
             ·linarith only[g2_1,P,U]
             ·obtain V|V:=lt_or_ge ρ (-3)
              ·obtain r|r:=lt_or_ge x1 5
               ·linarith only[f,f8,g2_1,r,V]
               ·linarith only[c,f10,f13,jW,f19_1,f,b,f3_1,f4_1,f9,r]
              ·linarith only[c,f10,f13,jW,f19_1,b,f3_1,f9,P,U,V]
           ·linarith only[f,d,f8,L]
           ·linarith only[b,d]
           ·linarith only[d,f8]
           ·obtain s|s:=lt_or_ge x1 4
            ·linarith only[d,g2_1,s]
            ·obtain u|u:=lt_or_ge ρ (-3)
             ·obtain v|v:=lt_or_ge x1 5
              ·linarith only[f,f8,g2_1,u,v]
              ·linarith only[c,f10,f13,jW,f19_1,f,b,f3_1,f4_1,f9,v]
             ·linarith only[c,f10,f13,jW,f19_1,b,d,f3_1,f9,s,u]
           ·linarith only[f,d,f8,L]
           ·linarith only[c,f10,jW,f19_1,f,b,d,f4_1,f9,L]
          ·obtain w|w:=lt_or_ge t 2
           ·linarith only[f13,Fk,f6,g2,w,O]
           ·linarith only[c,f10,f13,jW,f19_1,b,f3_1,f6_1,f9,w,O,L]
        ·linarith only[c,f10,f13,jW,f19_1,b,f3_1,f9,N,S,T]
     ·linarith only[c,f10,f13,jW,f19_1,b,f5,f7,f9,R]
   ·linarith only[f19,b]
  ·obtain n|n:=lt_or_ge t 1
   ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[c,f10,f13,jW,Fk,f19,b,f5,f6,f9,n]
    ·obtain x|x:=lt_or_ge ρ 1
     ·linarith only[f13,f19,f19_1,b,f6,n,x]
     ·linarith only[c,f10,f11_1,f13,f19_1,b,f5,f6,f9,gC_1,n,x]
   ·obtain k|k:=lt_or_ge x1 1
    ·linarith only[c,f10,f11_1,jW,f18_1,b,f4_1,f6_1,f9,g2_1,gC_1,n,k]
    ·obtain g|g|g|g:=g
     ·linarith only[c,f10,f13,jW,f18_1,g,b,f3_1,f4_1,f9,k]
     ·obtain z|z:=lt_or_ge ρ 0
      ·linarith only[c,f10,f11_1,jW,f18_1,g,b,f4_1,f9,gC_1,z]
      ·linarith only[c,f10,f11_1,f13,f18_1,g,b,f3_1,f9,gC_1,k,z]
     ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
      ·linarith only[c,f10,f13,jW,f19,f19_1,b,f3_1,f4_1,f9,k]
      ·linarith only[c,f10,f11_1,f13,f18_1,f19,g,f3_1,f4_1,f9,gC_1,k]
     ·linarith only[c,f10,f13,jW,f18_1,g,b,f3_1,f4_1,f9,k]
  ·obtain h|h:=lt_or_ge x0 1
   ·obtain A|A:=lt_or_ge ρ 1
    ·obtain o|o:=lt_or_ge a 1
     ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
      ·obtain B|B:=lt_or_ge t 0
       ·linarith only[f13,Fk,f6,f7,B]
       ·linarith only[c,f10,f111_1,jW,f19,f19_1,e,f9,h,o,B]
      ·linarith only[f19,e,A,o]
     ·obtain C|C:=lt_or_ge x1 1
      ·linarith only[f3,h,o,C]
      ·obtain D|D:=lt_or_ge ρ 0
       ·linarith only[c,f10,f11_1,jW,f18_1,b,e,f9,gC_1,h,D]
       ·linarith only[c,f10,f11_1,f13,f18_1,b,f3_1,f4,f9,gC_1,C,D]
    ·obtain E|E:=lt_or_ge Q 3
     ·linarith only[c,f10,f13,kI,f18_1,f7,f9,h,A,E]
     ·obtain G|G:=lt_or_ge x2 2
      ·linarith only[gC,E,G]
      ·linarith only[c,f10,f11_1,f13,f18_1,e,f9,gC_1,h,G]
   ·obtain l|l:=lt_or_ge t 1
    ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
     ·obtain I|I:=lt_or_ge ρ 0
      ·linarith only[Fk,b,f6,f8,l,I]
      ·linarith only[c,f10,f13,jW,f19,f19_1,f5,f9,h,I]
     ·linarith only[f13,f19_1,f5,f6,h,l]
    ·obtain p|p:=lt_or_ge ρ 0
     ·obtain J|J:=lt_or_ge t 3
      ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
       ·linarith only[c,f10,jW,f19,f19_1,b,e,f4_1,f6_1,f9,l]
       ·linarith only[f19,f19_1,b,f6,p,J]
      ·linarith only[c,f10,f11_1,jW,f18_1,b,e,f4_1,f6_1,f9,gC_1,J]
     ·obtain j|j|j:=j
      ·linarith only[c,f10,jW,j,f18_1,f4_1,f5,f6_1,f9,l,p]
      ·obtain K|K:=lt_or_ge ρ 1
       ·linarith only[c,f10,f11_1,j,f18_1,b,e,f4_1,f9,gC_1,K]
       ·linarith only[c,f10,f11_1,f18_1,b,e,f4_1,f6_1,f9,gC_1,l,K]
      ·linarith only[c,f10,j,f18_1,b,e,f4_1,f6_1,f9,l,p]
 ·linarith only[c,f10,f11_1,oK,f18_1,e,q,f5,f7,f9,gC_1]
lemma iEa{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:True):
 0<=313470*((8*a+20*ρ-8*τ))+1492240*(H)-96681*(y)-1692241*(τ)+2486719*(Ce 1 τ)+107903*(i)+426875*(m)-1157192*((a%2))+2946117:=by
 have e:=iDV _ _ _ _ _ _ _ _ _ _ _ _ (f0p s d b c)
 linarith only[e]
lemma iDW(H a i m t x0 x1 w x y ρ τ:ℤ)(z:dCW H a i m t x0 x1 w x y ρ τ):
 0<=1492240*H+2507760*a+107903*i+426875*m-1157192*x0-38338*w+2486719*x-96681*y+6269400*ρ-4200001*τ:=by
 obtain⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,f7,f9,f10,f13,oK,jW,kI,⟨Fk,f18_1⟩,f19,c,d,f25,f26,⟨f111,f111_1⟩,f112,_,⟨g1,_⟩,⟨_,g2_1⟩⟩:=z
 by_contra! k
 have b:0 <=-1492240*H-2507760*a-107903*i-426875*m+1157192*x0+38338*w-2486719*x+96681*y-6269400*ρ+4200001*τ-1:=Q0 k
 obtain d|d:=d
 ·obtain c|c|c|c:=c
  ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain l|l:=lt_or_ge t 1
    ·obtain⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[b,f10,f13,jW,f19_1,c,d,f25,f25_1,f5,f9]
     ·linarith only[f111,f13,Fk,f25,l]
    ·obtain n|n:=lt_or_ge x1 1
     ·linarith only[b,f10,f111_1,jW,f19_1,c,d,f26,f4_1,f9,g2_1,l,n]
     ·obtain o|o:=lt_or_ge t 2
      ·linarith only[b,f10,f111,f13,jW,Fk,c,d,f26,f9,g1,n,o]
      ·linarith only[b,f10,f111_1,f13,jW,f19_1,c,d,f26,f4_1,f9,o]
   ·linarith only[f19,c]
  ·obtain⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
   ·obtain p|p:=lt_or_ge t 1
    ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
     ·linarith only[b,f10,f13,jW,f19,f19_1,c,f25_1,f5,f7,f9]
     ·linarith only[f111,f13,f19_1,f7,p]
    ·obtain q|q:=lt_or_ge ρ 1
     ·linarith only[b,f10,oK,jW,f18_1,c,f25,f25_1,f5,f9,q]
     ·linarith only[b,f10,f111_1,kI,f18_1,c,f25,f25_1,f5,f9,p,q]
   ·obtain r|r:=lt_or_ge ρ 1
    ·linarith only[b,f10,jW,kI,f18_1,c,d,f26,f4_1,f9,r]
    ·linarith only[b,f10,f13,kI,f18_1,c,f25,f26,f4_1,f9,r]
  ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain s|s:=lt_or_ge t 1
    ·obtain⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[b,f10,f13,jW,f19,f19_1,d,f25,f25_1,f5,f9]
     ·linarith only[f111,f13,Fk,f25,s]
    ·obtain u|u:=lt_or_ge x1 1
     ·linarith only[b,f10,f111_1,f112,jW,f19_1,c,f26,f3,f4_1,f9,s,u]
     ·obtain v|v:=lt_or_ge t 2
      ·linarith only[b,f10,f111,f13,jW,Fk,f19,d,f26,f9,g1,u,v]
      ·linarith only[b,f10,f111_1,f13,jW,f19,f19_1,d,f26,f4_1,f9,v]
   ·linarith only[b,f10,f13,kI,f18_1,f19,c,f26,f4_1,f5,f9]
  ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
   ·obtain e|e:=lt_or_ge t 1
    ·obtain⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
     ·linarith only[b,f10,f13,jW,f19,f19_1,d,f25,f25_1,f5,f9]
     ·linarith only[f111,f13,Fk,f25,e]
    ·obtain f|f:=lt_or_ge x1 1
     ·linarith only[b,f10,f111_1,jW,f19,f19_1,d,f26,f3,f4_1,f9,e,f]
     ·linarith only[b,f10,f112,f13,jW,f19_1,c,f26,f3_1,f4_1,f9,f]
   ·linarith only[b,f10,f13,kI,f18_1,f19,c,f26,f4_1,f5,f9]
 ·obtain⟨f25,f25_1⟩|⟨f25,f25_1,f25_2⟩:=f25
  ·obtain g|g:=lt_or_ge t 1
   ·obtain⟨f19,f19_1⟩|⟨f19,f19_1⟩:=f19
    ·linarith only[b,f10,f13,jW,f19,f19_1,d,f25_1,f5,f7,f9]
    ·linarith only[f111,f13,f19_1,f7,g]
   ·obtain h|h:=lt_or_ge ρ 1
    ·linarith only[b,f10,oK,jW,f18_1,d,f25,f25_1,f5,f9,h]
    ·linarith only[b,f10,f111_1,kI,f18_1,d,f25,f25_1,f5,f9,g,h]
  ·obtain j|j:=lt_or_ge ρ 1
   ·linarith only[b,f10,jW,kI,f18_1,d,f25,f26,f4_1,f9,j]
   ·linarith only[b,f10,f13,kI,f18_1,d,f25,f26,f4_1,f9,j]
lemma iEb{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:True):
 0<=313470*((8*a+20*ρ-8*τ))+1492240*(H)-96681*(y)-1692241*(τ)+2486719*(Ce 1 τ)+107903*(i)+426875*(m)-1157192*((a%2))-38338*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have e:=iDW _ _ _ _ _ _ _ _ _ _ _ _ (f0q s d b c)
 linarith only[e]
lemma iDX(H a i m x0 x2 d y ρ τ:ℤ)(e:dCX H a i m x0 x2 d y ρ τ):
 0<=1492240*H+2507760*a+107903*i+426875*m-1157192*x0+2486719*d-96681*y+6269400*ρ-4200001*τ-393693:=by
 obtain⟨f9,f10,f13,oK,jW,kI,⟨_,f18_1⟩,⟨g1,_⟩,⟨_,g3_1⟩⟩:=e
 by_contra! b
 have c:0 <=-1492240*H-2507760*a-107903*i-426875*m+1157192*x0-2486719*d+96681*y-6269400*ρ+4200001*τ+393692:=Q0 b
 linarith only[c,f10,f13,oK,jW,kI,f18_1,f9,g1,g3_1]
lemma iEc{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:True):
 0<=313470*((8*a+20*ρ-8*τ))+1492240*(H)-96681*(y)-1692241*(τ)+2486719*(Ce 1 τ)+107903*(i)+426875*(m)-1157192*((a%2))-393693:=by
 have e:=iDX _ _ _ _ _ _ _ _ _ _ (f0r s d b c)
 linarith only[e]
lemma iDY(H a i m t x0 x1 x2 x3 N y ρ τ:ℤ)(O:dCY H a i m t x0 x1 x2 x3 N y ρ τ):
 0<=1492240*H+2507760*a+107903*i+426875*m-1157192*x0+2486719*N-96681*y+6269400*ρ-4200001*τ:=by
 obtain⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,h,⟨Fk,f18_1⟩,c,e,g,f,d,⟨f111,f111_1⟩,f112,⟨gC,gC_1⟩,⟨_,g2_1⟩⟩:=O
 by_contra! A
 have b:0 <=-1492240*H-2507760*a-107903*i-426875*m+1157192*x0-2486719*N+96681*y-6269400*ρ+4200001*τ-1:=Q0 A
 obtain d|d|d:=d
 ·obtain j|j:=lt_or_ge ρ 1
  ·obtain g|g|g|⟨g,E⟩:=g
   ·linarith only[b,f10,f13,jW,Fk,g,d,f5,f7,f9]
   ·obtain C|C:=lt_or_ge H 1
    ·obtain G|G:=lt_or_ge t 1
     ·linarith only[f112,f13,Fk,g,f6,j,G]
     ·obtain I|I:=lt_or_ge x1 1
      ·linarith only[b,f10,f111_1,jW,d,f4_1,f9,g2_1,j,C,G,I]
      ·linarith only[b,f10,f11_1,f13,jW,Fk,d,f3_1,f9,gC_1,j,I]
    ·obtain c|c:=c
     ·linarith only[b,f10,jW,c,g,d,f4_1,f5,f9,C]
     ·obtain D|D:=lt_or_ge a 2
      ·obtain J|J:=lt_or_ge τ 1
       ·linarith only[b,f10,jW,c,g,f5,f9,C,D,J]
       ·linarith only[g,j,D,J]
      ·obtain K|K:=lt_or_ge x1 1
       ·linarith only[g2_1,D,K]
       ·linarith only[b,f10,f11_1,jW,Fk,d,f3_1,f9,gC_1,C,D,K]
   ·obtain L|L:=lt_or_ge x1 1
    ·linarith only[b,f10,f13,oK,jW,g,f3,d,f9,j,L]
    ·linarith only[b,f10,f11_1,jW,Fk,g,d,f3_1,f9,gC_1,j,L]
   ·linarith only[b,f10,f11_1,oK,jW,Fk,g,d,f4_1,f9,gC_1]
  ·obtain h|h|h:=h
   ·linarith only[b,f10,f13,jW,h,f18_1,f5,f7,f9,j]
   ·obtain M|M:=lt_or_ge x3 1
    ·obtain l|l:=lt_or_ge t 1
     ·linarith only[f12_1,h,Fk,d,f6,l,M]
     ·linarith only[b,f10,f11_1,Fk,d,f4_1,f5,f6_1,f9,gC_1,j,l]
    ·linarith only[b,f10,f11_1,f12,f13,Fk,d,f5,f7,f9,gC_1,M]
   ·linarith only[b,f10,f13,h,Fk,d,f5,f7,f9,j]
 ·obtain e|e|e:=e
  ·linarith only[b,f10,f11_1,f13,f18_1,e,d,f4_1,f5,f9,gC_1]
  ·obtain c|c:=c
   ·obtain n|n:=lt_or_ge t 1
    ·linarith only[b,f10,f13,oK,jW,c,e,f6,f7,f9,n]
    ·obtain f|f|f:=f
     ·linarith only[b,f10,f13,jW,f18_1,c,e,f,f9]
     ·linarith only[c,f]
     ·linarith only[b,f10,oK,jW,f18_1,c,e,f,f6_1,f9,n]
   ·linarith only[b,f10,f112,f13,jW,c,e,d,f7,f9]
  ·obtain c|c:=c
   ·obtain k|k:=lt_or_ge ρ 0
    ·obtain B|B:=lt_or_ge x3 0
     ·obtain o|o:=lt_or_ge a 3
      ·linarith only[f112,e,k,o]
      ·obtain p|p:=lt_or_ge ρ (-1)
       ·obtain q|q:=lt_or_ge a 6
        ·linarith only[f112,f13,f18_1,d,p,q]
        ·obtain r|r:=lt_or_ge x1 3
         ·linarith only[g2_1,q,r]
         ·linarith only[b,f10,f112,f13,jW,f18_1,d,f3_1,f4_1,f9,r]
       ·linarith only[b,f10,f13,jW,f18_1,c,f4_1,f9,o,p]
     ·linarith only[f12,k,B]
    ·linarith only[b,f10,f13,jW,f18_1,c,e,f5,f9,k]
   ·obtain s|s:=lt_or_ge t 1
    ·linarith only[b,f10,f13,jW,Fk,e,d,f5,f6,f9,s]
    ·obtain u|u:=lt_or_ge x1 1
     ·linarith only[b,f10,f112,jW,c,f3,d,f4_1,f6_1,f9,s,u]
     ·obtain v|v:=lt_or_ge t 2
      ·linarith only[b,f10,f111,f112,f13,jW,c,d,f3_1,f9,u,v]
      ·linarith only[b,f10,f11,f13,jW,c,d,f4_1,f6_1,f9,gC,v]
 ·obtain e|e|e:=e
  ·linarith only[b,f10,f11_1,f13,f18_1,e,d,f4_1,f5,f9,gC_1]
  ·obtain c|c:=c
   ·obtain w|w:=lt_or_ge t 1
    ·linarith only[b,f10,f13,oK,jW,c,e,f6,f7,f9,w]
    ·obtain f|f|f:=f
     ·linarith only[b,f10,f13,jW,f18_1,c,e,f,f9]
     ·linarith only[c,f]
     ·linarith only[b,f10,f111_1,oK,jW,f18_1,c,e,f,f9,w]
   ·linarith only[b,f10,f112,f13,jW,c,e,d,f7,f9]
  ·obtain c|c:=c
   ·obtain x|x:=lt_or_ge ρ 0
    ·linarith only[b,f10,f112,f13,jW,f18_1,d,f4_1,f9,x]
    ·linarith only[b,f10,f13,jW,f18_1,c,e,f5,f9,x]
   ·obtain z|z:=lt_or_ge t 1
    ·linarith only[b,f10,f13,jW,Fk,e,d,f5,f6,f9,z]
    ·linarith only[b,f10,f112,f13,jW,c,d,f4_1,f6_1,f9,z]
lemma iEd{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:True):
 0<=313470*((8*a+20*ρ-8*τ))+1492240*(H)-96681*(y)-1692241*(τ)+2486719*(Ce 1 τ)+107903*(i)+426875*(m)-1157192*((a%2))+0:=by
 have e:=iDY _ _ _ _ _ _ _ _ _ _ _ _ _ (f0s s d b c)
 linarith only[e]
lemma iU3{j:ℕ}(d:True):
 a9E ⟨313470,1492240,0,-96681,-1692241,2486719,0⟩ btb 1 5 j:=by
 intro k a H ρ τ y t φ i m s c _ b
 have f:=s.kind
 interval_cases k
 ·have v:=iD9 s c b d
  norm_num[btb,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iEa s c b d
  norm_num[btb,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iEb s c b d
  by_cases e:(1:ℤ)<=a<;>norm_num[btb,tK.Qi,tK.node,KP.eval,e] at v ⊢<;>linarith only[v]
 ·have v:=iEc s c b d
  norm_num[btb,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iEd s c b d
  norm_num[btb,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
lemma iU6{W A R H a S U C B n0 n1 v c E i m:ℤ}
 (b:Pl W A R H a S U C B)(e:4*U<=W+n0+n1)
 (paid:btb.total
  ((⟨313470,1492240,0,-96681,-1692241,2486719,0⟩:KP).eval
   (8*A+20*R-8*(262144+U)) H A a (262144+U) C B) n0 n1 v c E i m):
  ado btb
   4200001 0 W n0 n1 v c E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,d⟩:=b
 unfold ado
 simp only[btb,tK.total,KP.eval] at paid ⊢
 norm_num
 rcases d with d|d<;>linarith only[hm,hu,hy,he,hc,hn,hb,d,paid,e]
def bmZ:tK:=⟨6775600,4163400,393693,0,107903,0,426875⟩
lemma iDZ(H a i m x0 x1 g y ρ τ:ℤ)(h:dCU H a i m x0 x1 g y ρ τ):
 0<=1387776*H+2612224*a+107903*i+426875*m+3265280*g-163264*y+6530560*ρ-5224448*τ+6775600:=by
 obtain⟨⟨c0_0,c0_1⟩,c1,c2,c3,c4,⟨c5_0,c5_1⟩,c6,c7,c8,⟨c9_0,c9_1⟩,d10,b,c,⟨c13_0,c13_1⟩⟩:=h
 by_contra! e
 have d:0 <=-1387776*H-2612224*a-107903*i-426875*m-3265280*g+163264*y-6530560*ρ+5224448*τ-6775601:=Q0 e
 obtain f|f:=lt_or_ge ρ (0:ℤ)
 ·obtain b|b|b:=b
  ·linarith only[d,c3,c4,c6,c7,c8,c9_1,b]
  ·linarith only[d,c13_1,c3,c4,c5_1,c6,c8,c9_1,b,f]
  ·linarith only[d,c13_1,c3,c4,c5_1,c7,c8,c9_1,b,f]
 ·obtain c|c|c:=c
  ·linarith only[d,c2,c3,c4,c6,c8,c9_1,c,f]
  ·linarith only[d,c13_1,c3,c4,c5_1,c6,c7,c9_1,c]
  ·linarith only[d,c2,c3,c4,c6,c7,c9_1,c,f]
lemma iEe{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:True):
 0<=326528*((8*a+20*ρ-8*τ))+1387776*(H)+-163264*(y)+-2612224*(τ)+3265280*(Ce 1 τ)+107903*(i)+426875*(m)-0*((a%2))+6775600:=by
 have e:=iDZ _ _ _ _ _ _ _ _ _ _ (f0o s d b c)
 linarith only[e]
lemma iD0(H a i m t x0 x1 x2 q y ρ τ:ℤ)(r:dCV H a i m t x0 x1 x2 q y ρ τ):
 0<=1387776*H+2612224*a+107903*i+426875*m+3265280*q-163264*y+6530560*ρ-5224448*τ+4163400:=by
 obtain⟨⟨c0_0,c0_1⟩,⟨c1_0,c1_1⟩,c2,⟨c3_0,c3_1⟩,c4,c5,c6,c7,⟨c8_0,c8_1⟩,c9,c10,c11,c12,d,⟨c14_0,c14_1⟩,d15,d16,d17,c,e,d20,⟨c21_0,c21_1⟩,⟨c22_0,c22_1⟩,⟨c23_0,c23_1⟩⟩:=r
 by_contra! g
 have b:0 <=-1387776*H-2612224*a-107903*i-426875*m-3265280*q+163264*y-6530560*ρ+5224448*τ-4163401:=Q0 g
 obtain⟨d15_0,d15_1⟩|⟨d15_0,d15_1⟩ := d15
 ·linarith only[b,c10,c11,c6,c7,c9,d15_0,d15_1]
 ·obtain e|⟨f,n⟩ := e
  ·obtain k|k:=lt_or_ge ρ (1:ℤ)
   ·obtain h|h:=lt_or_ge a (1:ℤ)
    ·linarith only[d15_0,e,k,h]
    ·obtain j|j:=lt_or_ge t (1:ℤ)
     ·linarith only[c3_0,c9,d15_1,h,j]
     ·obtain c|c|c:=c
      ·linarith only[d15_0,c]
      ·linarith only[b,c11,c12,c14_1,c3_1,c6,c7,c9,c,j]
      ·obtain l|l:=lt_or_ge ρ (0:ℤ)
       ·linarith only[b,c11,c12,c14_1,c6,c7,c,e,l]
       ·obtain d|d|d:=d
        ·linarith only[b,c12,c14_1,c3_1,c6,c7,d,h,j,l]
        ·linarith only[b,c12,c14_1,c6,c7,d,c,e,k]
        ·linarith only[b,c14_1,c3_1,c6,c7,d,c,h,j,l]
   ·obtain o|o:=lt_or_ge τ (4:ℤ)
    ·linarith only[b,c12,c14_1,c4,c6,c7,c9,k,o]
    ·obtain p|p:=lt_or_ge x2 (2:ℤ)
     ·linarith only[c8_1,o,p]
     ·linarith only[b,c12,c14_1,c22_1,c6,c7,c9,e,p]
  ·linarith only[b,c10,c11,c12,c14_1,c4,c6,c7,f]
lemma iEf{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:True):
 0<=326528*((8*a+20*ρ-8*τ))+1387776*(H)+-163264*(y)+-2612224*(τ)+3265280*(Ce 1 τ)+107903*(i)+426875*(m)-0*((a%2))+4163400:=by
 have e:=iD0 _ _ _ _ _ _ _ _ _ _ _ _ (f0p s d b c)
 linarith only[e]
lemma iD1(H a i m t x0 x1 r o y ρ τ:ℤ)(q:dCW H a i m t x0 x1 r o y ρ τ):
 0<=1387776*H+2612224*a+107903*i+426875*m+3265280*o-163264*y+6530560*ρ-5224448*τ:=by
 obtain⟨⟨c0_0,c0_1⟩,⟨c1_0,c1_1⟩,c2,c3,c4,c5,c6,c7,c8,c9,⟨c10_0,c10_1⟩,d11,b,d,d14,c15,⟨c16_0,c16_1⟩,c17,e,⟨c19_0,c19_1⟩,⟨c20_0,c20_1⟩⟩:=q
 by_contra! f
 have c:0 <=-1387776*H-2612224*a-107903*i-426875*m-3265280*o+163264*y-6530560*ρ+5224448*τ-1:=Q0 f
 obtain⟨d11_0,d11_1⟩|⟨d11_0,d11_1⟩ := d11
 ·linarith only[c,c4,c5,c6,c7,c8,d11_0,d11_1]
 ·obtain⟨d14_0,d14_1⟩|⟨d14_0,d14_1,d14_2⟩ := d14
  ·obtain b|b|b|b:=b
   ·linarith only[d11_0,b]
   ·obtain g|g:=lt_or_ge t (1:ℤ)
    ·linarith only[c16_0,c3,c6,d11_1,g]
    ·obtain h|h:=lt_or_ge ρ (1:ℤ)
     ·linarith only[c7,d11_0,d14_0,h]
     ·obtain e|e|e:=e
      ·linarith only[c,c10_1,c16_1,c3,c4,c5,c9,e,g,h]
      ·obtain j|j:=lt_or_ge ρ (2:ℤ)
       ·linarith only[c7,d14_0,e,j]
       ·linarith only[c,c10_1,c16_1,c3,c4,c5,c9,b,g,j]
      ·linarith only[c,c10_1,c16_1,c3,c4,c5,b,e,g,h]
   ·linarith only[c,c10_1,c3,c4,c5,c6,c8,d11_0,b]
   ·linarith only[c,c10_1,c3,c4,c5,c6,c8,d11_0,b]
  ·obtain d|d:=d
   ·obtain b|b|b|b:=b
    ·linarith only[d11_0,b]
    ·obtain k|k:=lt_or_ge x1 (1:ℤ)
     ·obtain l|l:=lt_or_ge ρ (1:ℤ)
      ·linarith only[c20_1,d11_0,d,k,l]
      ·linarith only[c,c10_1,c4,c5,c6,c9,b,d14_0,l]
     ·linarith only[c,c10_1,c20_0,c4,c5,c6,c8,c9,b,k]
    ·linarith only[c,c10_1,c4,c5,c6,c8,d11_0,b,d14_0]
    ·linarith only[c,c10_1,c4,c5,c6,c8,d11_0,b,d14_0]
   ·obtain p|p:=lt_or_ge x1 (1:ℤ)
    ·obtain n|n:=lt_or_ge ρ (1:ℤ)
     ·linarith only[c,c10_1,c4,c5,c8,c9,d,d14_0,n]
     ·linarith only[c,c10_1,c4,c5,c6,c9,d,d14_0,n]
    ·linarith only[c,c10_1,c20_0,c4,c5,c6,c8,c9,d,p]
lemma iEg{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(e:(1:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:True):
 0<=326528*((8*a+20*ρ-8*τ))+1387776*(H)+-163264*(y)+-2612224*(τ)+3265280*(Ce 1 τ)+107903*(i)+426875*(m)-0*((a%2))-0*(if 1<=a then (1:ℤ) else 0)+0:=by
 have d:=iD1 _ _ _ _ _ _ _ _ _ _ _ _ (f0q s e b c)
 split_ifs at d ⊢<;>linarith only[d]
lemma iD2(H a i m x0 x2 d y ρ τ:ℤ)(e:dCX H a i m x0 x2 d y ρ τ):
 0<=1387776*H+2612224*a+107903*i+426875*m+3265280*d-163264*y+6530560*ρ-5224448*τ-393693:=by
 obtain⟨c0,c1,c2,c3,c4,c5,⟨c6_0,c6_1⟩,⟨c7_0,c7_1⟩,⟨c8_0,c8_1⟩⟩:=e
 by_contra! b
 have c:0 <=-1387776*H-2612224*a-107903*i-426875*m-3265280*d+163264*y-6530560*ρ+5224448*τ+393692:=Q0 b
 linarith only[c,c0,c1,c2,c3,c4,c5,c6_1]
lemma iEh{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:True):
 0<=326528*((8*a+20*ρ-8*τ))+1387776*(H)+-163264*(y)+-2612224*(τ)+3265280*(Ce 1 τ)+107903*(i)+426875*(m)-0*((a%2))-393693:=by
 have e:=iD2 _ _ _ _ _ _ _ _ _ _ (f0r s d b c)
 linarith only[e]
lemma iD3(H a i m t x0 x1 x2 x3 x y ρ τ:ℤ)(A:dCY H a i m t x0 x1 x2 x3 x y ρ τ):
 0<=1387776*H+2612224*a+107903*i+426875*m+3265280*x-163264*y+6530560*ρ-5224448*τ:=by
 obtain⟨⟨c0_0,c0_1⟩,⟨c1_0,c1_1⟩,c2,⟨c3_0,c3_1⟩,c4,c5,c6,⟨c7_0,c7_1⟩,⟨c8_0,c8_1⟩,c9,c10,c11,f,⟨c13_0,c13_1⟩,b,d15,g,c,d,⟨c19_0,c19_1⟩,c20,⟨c21_0,c21_1⟩,⟨c22_0,c22_1⟩⟩:=A
 by_contra! n
 have e:0 <=-1387776*H-2612224*a-107903*i-426875*m-3265280*x+163264*y-6530560*ρ+5224448*τ-1:=Q0 n
 obtain h|h:=lt_or_ge ρ (1:ℤ)
 ·obtain b|b:=b
  ·obtain s|s:=lt_or_ge y (1:ℤ)
   ·linarith only[e,c10,c11,c5,c6,c9,b,s]
   ·obtain u|u:=lt_or_ge t (1:ℤ)
    ·linarith only[c3_0,c4,c9,s,u]
    ·obtain c|c|c:=c
     ·linarith only[e,c11,c13_1,c5,c6,c9,b,c]
     ·linarith only[b,c]
     ·linarith only[e,c10,c11,c13_1,c3_1,c5,c6,b,c,u]
  ·obtain d|d|d:=d
   ·obtain c|c|c:=c
    ·obtain p|p:=lt_or_ge a (2:ℤ)
     ·obtain q|q:=lt_or_ge a (1:ℤ)
      ·linarith only[e,c11,c5,c6,c9,b,c,h,q]
      ·obtain z|z:=lt_or_ge x1 (1:ℤ)
       ·obtain v|v:=lt_or_ge t (1:ℤ)
        ·linarith only[c13_0,c3_0,c9,q,v]
        ·obtain w|w:=lt_or_ge τ (1:ℤ)
         ·linarith only[e,c11,c3_1,c5,c6,c,d,q,v,w]
         ·linarith only[c,h,p,w]
       ·linarith only[c22_0,p,z]
     ·linarith only[e,c11,c13_0,c21_1,c5,c6,c7_1,c9,d,p]
    ·obtain o|o:=lt_or_ge x1 (1:ℤ)
     ·obtain g|g|g|⟨k,r⟩ := g
      ·linarith only[g,c]
      ·linarith only[c22_1,g,c,h,o]
      ·linarith only[c0_0,c10,g,c,h,o]
      ·linarith only[c10,c22_1,k,c,o]
     ·linarith only[e,c11,c13_0,c21_1,c22_0,c5,c6,c7_1,c9,d,o]
    ·linarith only[e,c10,c11,c13_0,c5,c6,c,d,h]
   ·linarith only[e,c10,c11,c4,c5,c6,c9,b,d]
   ·linarith only[e,c10,c11,c4,c5,c6,c9,b,d]
 ·obtain b|b:=b
  ·linarith only[e,c11,c13_1,c4,c5,c6,c9,b,h]
  ·obtain f|f|f:=f
   ·linarith only[e,c11,c4,c5,c6,c9,f,b,h]
   ·obtain j|j:=lt_or_ge x3 (1:ℤ)
    ·obtain d|d|d:=d
     ·obtain l|l:=lt_or_ge t (1:ℤ)
      ·linarith only[c13_0,c3_0,c8_1,f,d,j,l]
      ·linarith only[e,c10,c21_1,c3_1,c5,c6,c7_1,b,d,h,l]
     ·linarith only[e,c21_1,c5,c6,c7_1,c8_1,c9,f,b,d,j]
     ·linarith only[e,c11,c4,c5,c6,c9,f,b,d]
    ·linarith only[e,c10,c21_1,c4,c5,c6,c7_1,c8_0,c9,b,j]
   ·linarith only[e,c10,c4,c5,c6,c9,f,b,h]
lemma iEi{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:True):
 0<=326528*((8*a+20*ρ-8*τ))+1387776*(H)+-163264*(y)+-2612224*(τ)+3265280*(Ce 1 τ)+107903*(i)+426875*(m)-0*((a%2))+0:=by
 have e:=iD3 _ _ _ _ _ _ _ _ _ _ _ _ _ (f0s s d b c)
 linarith only[e]
lemma iU4{j:ℕ}(d:True):
 a9E ⟨326528,1387776,0,-163264,-2612224,3265280,0⟩ bmZ 1 5 j:=by
 intro k a H ρ τ y t φ i m s c _ b
 have f:=s.kind
 interval_cases k
 ·have v:=iEe s c b d
  norm_num[bmZ,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iEf s c b d
  norm_num[bmZ,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iEg s c b d
  by_cases e:(1:ℤ)<=a<;>norm_num[bmZ,tK.Qi,tK.node,KP.eval,e] at v ⊢<;>linarith only[v]
 ·have v:=iEh s c b d
  norm_num[bmZ,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iEi s c b d
  norm_num[bmZ,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
lemma iU7{W A R H a S U C B n0 n1 v c E i m:ℤ}
 (b:Pl W A R H a S U C B)(e:4*U<=W+n0+n1)
 (paid:bmZ.total
  ((⟨326528,1387776,0,-163264,-2612224,3265280,0⟩:KP).eval
   (8*A+20*R-8*(262144+U)) H A a (262144+U) C B) n0 n1 v c E i m):
  ado bmZ
   5224448 0 W n0 n1 v c E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,d⟩:=b
 unfold ado
 simp only[bmZ,tK.total,KP.eval] at paid ⊢
 norm_num
 rcases d with d|d<;>linarith only[hm,hu,hy,he,hc,hn,hb,d,paid,e]
