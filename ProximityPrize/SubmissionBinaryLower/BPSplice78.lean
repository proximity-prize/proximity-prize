import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyOther76
import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
set_option linter.all false

set_option Elab.async false

local notation:max "Q0" h:max => (by clear * - h;omega)
local notation:max "Q1" h:max g:max => (by clear * - h g;omega)
local notation:max "Q2" => (by clear * - ;omega)
local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
private lemma wa(a b:ℤ):a<b\/b<=a:=lt_or_ge a b
def exW(H a i m t x0 x1 x2 x3 b y ρ τ φ:ℤ):Prop:=
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=a))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x1+τ/\0<=2*x1-τ+1))/\
 ((0<=H+1))/\
 ((0<=8*a+20*ρ-8*τ+12))/\
 ((0<=b))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
 ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+13))/\
 ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16))/\
 ((0<=2*x1-b/\0<=-2*x1+b))
lemma iU8{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(G:(1:ℤ)∣τ)
 (q:aa8 j a ρ τ y t φ)(D:True):
  exW H a i m t (a%2) (τ/2) (ρ/2) (a/2) (Ce 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have B:=s.nn
 have E:=s.low oQ
 have b:=s.node oQ
 obtain⟨d,Bk⟩:=s.z rfl
 have C (h:0<τ):=s.uv5 oQ h
 norm_num[ubQ.uhx,ubQ.ufX] at C
 have r:0<=(a%2)/\0<=1-(a%2):=by omega
 have u:0<=a-(a%2):=Q0 ha
 have v:0<=a:=Q0 ha
 have w:0<=i:=Q0 B
 have c:0<=m:=Q0 mn
 have e:0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have f:0<=H+1:=Q0 E
 have g:0<=(8*a+20*ρ-8*τ)+12:=Q0 d
 have k:0<=(Ce 1 τ):=by unfold Ce BG;split_ifs<;>omega
 have l:0<=y/\0<=1-y:=by clear*-b;split_ifs at b<;>omega
 have n:0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-b;split_ifs at b<;>omega
 have o:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=Q0 Bk
 have p:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=Q0 Bk
 have x:(Ce 1 τ)=2*(τ/2):=by have A:=s.ht;clear*-A;unfold Ce BG;split_ifs<;>omega
 unfold exW
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-r;omega
 ·clear*-u;omega
 ·clear*-v;omega
 ·clear*-w;omega
 ·clear*-c;omega
 ·clear*-e;omega
 ·clear*-f;omega
 ·clear*-g;omega
 ·clear*-k;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-o;omega
 ·clear*-p;omega
 ·clear*-x;omega
def exX(H a i m t x0 x1 x2 b y ρ τ φ:ℤ):Prop:=
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x2+τ/\0<=2*x2-τ+1))/\
 ((0<=H+1))/\
 ((0<=8*a+20*ρ-8*τ+8))/\
 ((0<=b))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
 ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+11))/\
 ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
 ((0<=8*a+20*ρ-8*τ+7)\/(0<=H-a-1/\0<=τ-1))/\
 ((0<=2*x2-b/\0<=-2*x2+b))
lemma iU9{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(K:(1:ℤ)∣τ)
 (v:aa8 j a ρ τ y t φ)(I:True):
  exX H a i m t (a%2) (a/2) (τ/2) (Ce 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have E:=s.nn
 have u:=s.intt
 have J:=s.low oQ
 have b:=s.node oQ
 obtain⟨d,Bk,pos,first,tr⟩:=s.o rfl
 have G (h:0<τ):=s.uv5 oQ h
 norm_num[ubQ.uhx,ubQ.ufX] at G
 have w:0<=(a%2)/\0<=1-(a%2):=by omega
 have x:0<=a-(a%2):=Q0 ha
 have z:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=Q0 u
 have A:0<=a:=Q0 ha
 have B:0<=i:=Q0 E
 have c:0<=m:=Q0 mn
 have e:0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have f:0<=H+1:=Q0 J
 have g:0<=(8*a+20*ρ-8*τ)+8:=Q0 d
 have k:0<=(Ce 1 τ):=by unfold Ce BG;split_ifs<;>omega
 have l:0<=y/\0<=1-y:=by clear*-b;split_ifs at b<;>omega
 have n:0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-b;split_ifs at b<;>omega
 have p:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+11:=Q0 Bk
 have q:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=Q0 Bk
 have r:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<=τ-1:=Q1 d pos
 have C:(Ce 1 τ)=2*(τ/2):=by have D:=s.ht;clear*-D;unfold Ce BG;split_ifs<;>omega
 unfold exX
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-w;omega
 ·clear*-x;omega
 ·clear*-z;omega
 ·clear*-A;omega
 ·clear*-B;omega
 ·clear*-c;omega
 ·clear*-e;omega
 ·clear*-f;omega
 ·clear*-g;omega
 ·clear*-k;omega
 ·clear*-l;omega
 ·clear*-n;omega
 ·clear*-p;omega
 ·clear*-q;omega
 ·clear*-r;omega
 ·clear*-C;omega
def exY(H a i m t x0 x1 x2 b c y ρ τ φ:ℤ):Prop:=
 ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=a))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=H))/\
 ((0<=8*a+20*ρ-8*τ))/\
 ((0<=c))/\
 ((0<=c-τ+1))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0<=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5))/\
 ((0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ-4))/\
 ((0<=-a/\0<=-b)\/(0<=a-1/\0<=b-1/\0<=-b+1))/\
 ((0<=-b+1))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=τ))/\
 ((0<=-τ+1)\/(0<=τ-3)\/(0<=c-τ))/\
 ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
 ((0<=a-2*x1/\0<=-a+2*x1+1))
lemma iVa{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(N:(1:ℤ)∣τ)
 (w:aa8 j a ρ τ y t φ)(K:True):
  exY H a i m t (a%2) (a/2) (τ/2) (if (1:ℤ)<=a then (1:ℤ) else 0) (Ce 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have I:=s.nn
 have L:=s.mid oQ
 have f:=s.node oQ
 obtain⟨d,Bk,pos,mi,tr,no4⟩:=s.d rfl
 have J:=s.umi
 have x:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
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
 have p:0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-f;split_ifs at f<;>omega
 have q:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=Q0 J
 have r:0<=(8*a+20*ρ-8*τ)-a+0\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(-4):=Q0 Bk
 have u:0<=-a/\0<=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have v:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have c:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have M:=s.intt;clear*-M;omega
 have e:0<=τ:=by exact s.ht
 have b:0<=1-τ\/0<=τ-3\/0<=(Ce 1 τ)-τ:=by have G:=s.ht;clear*-G;unfold Ce BG;split_ifs<;>omega
 have D:(a%2)=a-2*(a/2):=Q2
 have E:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q2
 unfold exY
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
def exZ(H a i m t x0 x1 x2 b y ρ τ φ:ℤ):Prop:=
 ((0<=i))/\
 ((0<=m))/\
 ((0<=H))/\
 ((0<=8*a+20*ρ-8*τ-16))/\
 ((0<=b))/\
 ((0<=b-τ+1))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=a-1/\0<=-a+1))/\
 ((0<=a-x0-2*x2/\0<=-a+x0+2*x2))/\
 ((0<=a-2*x2/\0<=-a+2*x2+1))
lemma iVb{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(w:(1:ℤ)∣τ)
 (n:aa8 j a ρ τ y t φ)(u:True):
  exZ H a i m t (a%2) (τ/2) (a/2) (Ce 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have r:=s.nn
 have v:=s.mid oQ
 have l:=s.node oQ
 obtain⟨d,sim,tr⟩:=s.tri rfl
 have o:0<=i:=Q0 r
 have b:0<=m:=Q0 mn
 have c:0<=H:=Q0 v
 have e:0<=(8*a+20*ρ-8*τ)-16:=Q0 d
 have f:0<=(Ce 1 τ):=by unfold Ce BG;split_ifs<;>omega
 have g:0<=(Ce 1 τ)-τ+1:=by unfold Ce BG;split_ifs<;>omega
 have h:0<=y/\0<=1-y:=by clear*-l;split_ifs at l<;>omega
 have k:0<=a-1/\0<=-(a-1):=Q0 sim
 have p:(a%2)=a-2*(a/2):=Q2
 have q:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q2
 unfold exZ
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-o;omega
 ·clear*-b;omega
 ·clear*-c;omega
 ·clear*-e;omega
 ·clear*-f;omega
 ·clear*-g;omega
 ·clear*-h;omega
 ·clear*-k;omega
 ·clear*-p;omega
 ·clear*-q;omega
def bxHone4(H a i m t x0 x1 x2 x3 b y ρ τ φ:ℤ):Prop:=
 ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x2+τ/\0<=2*x2-τ+1))/\
 ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
 ((0<=H))/\
 ((0<=8*a+20*ρ-8*τ))/\
 ((0<=b))/\
 ((0<=b-τ+1))/\
 ((0<=-τ+1)\/(0<=τ-3)\/(0<=b-τ))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ)\/(0<=-y))/\
 ((0<=τ-1)\/(0<=-x0)\/(0<=8*a+20*ρ-8*τ-1))/\
 ((0<=-τ)\/(0<=8*a+20*ρ-8*τ-1)\/(0<=-x0)\/(0<=-ρ-2/\0<=3*a-8*τ))/\
 ((0<=8*a+20*ρ-8*τ-1)\/(0<=τ-1)\/(0<=-a))/\
 ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0<=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=τ))/\
 ((0<=2*x2-b/\0<=-2*x2+b))/\
 ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
 ((0<=a-2*x1/\0<=-a+2*x1+1))/\
 ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))
lemma iVc{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(T:(1:ℤ)∣τ)
 (B:aa8 j a ρ τ y t φ)(Q:True):
  bxHone4 H a i m t (a%2) (a/2) (τ/2) (ρ/2) (Ce 1 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have P:=s.nn
 have A:=s.intt
 have R:=s.mid oQ
 have c:=s.uuO
 obtain⟨⟨yl,yh⟩,yu,d,do0,Bk,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have C:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have D:0<=(a%2)/\0<=1-(a%2):=by omega
 have E:0<=a-(a%2):=Q0 ha
 have G:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=Q0 A
 have I:0<=a:=Q0 ha
 have J:0<=i:=Q0 P
 have g:0<=m:=Q0 mn
 have h:0<=(τ)-2*(τ/2)/\0<=1-(τ)+2*(τ/2):=by omega
 have k:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have l:0<=H:=Q0 R
 have n:0<=(8*a+20*ρ-8*τ):=Q0 d
 have o:0<=(Ce 1 τ):=by unfold Ce BG;split_ifs<;>omega
 have p:0<=(Ce 1 τ)-τ+1:=by unfold Ce BG;split_ifs<;>omega
 have q:0<=1-τ\/0<=τ-3\/0<=(Ce 1 τ)-τ:=by unfold Ce BG;split_ifs<;>omega
 have r:0<=y/\0<=1-y:=Q1 yl yh
 have u:0<=-τ\/0<=-y:=Q0 yu
 have v:0<=τ-1\/0<=-(a%2)\/0<=(8*a+20*ρ-8*τ)-1:=by have b:=s.ht;clear*-do0 b;omega
 have w:0<=-τ\/0<=(8*a+20*ρ-8*τ)-1\/0<=-(a%2)\/0<=-ρ-2/\0<=3*a-8*τ:=Q1 pos d
 have x:0<=(8*a+20*ρ-8*τ)-1\/0<=τ-1\/0<=-a:=by have b:=s.ht;clear*-d e0 b;omega
 have z:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=Q0 c
 have e:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have S:=s.intt;clear*-S;omega
 have f:0<=τ:=by exact s.ht
 have N:(Ce 1 τ)=2*(τ/2):=by have O:=s.ht;clear*-O;unfold Ce BG;split_ifs<;>omega
 have K:(a%2)=a-2*(a/2):=Q2
 have L:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q2
 have M:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=Q2
 unfold bxHone4
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-C;omega
 ·clear*-D;omega
 ·clear*-E;omega
 ·clear*-G;omega
 ·clear*-I;omega
 ·clear*-J;omega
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
 ·clear*-e;omega
 ·clear*-f;omega
 ·clear*-N;omega
 ·clear*-K;omega
 ·clear*-L;omega
 ·clear*-M;omega
def eA0(H a i m t x0 x1 x2 x3 x4 x5 b y ρ τ φ:ℤ):Prop:=
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<=τ))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x1+τ/\0<=2*x1-τ))/\
 ((0<=H+1))/\
 ((0<=8*a+20*ρ-8*τ+12))/\
 ((0<=b))/\
 ((0<=b-τ+2))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
 ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ+13))/\
 ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+16))/\
 ((0<=t-2*x2/\0<=-t+2*x2+1))/\
 ((0<=t-2*x2+φ))/\
 ((0<=φ+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ))/\
 ((0<=a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+16)\/(0<=-3*H+7*a+20*ρ-24*τ+13)\/(0<=5*a+20*ρ-40*τ+20))/\
 ((0<=a-x0-2*x5/\0<=-a+x0+2*x5))/\
 ((0<=a-2*x5/\0<=-a+2*x5+1))
lemma i4H{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(K:(2:ℤ)∣τ)
 (c:aa8 j a ρ τ y t φ)(e:j=1):
  eA0 H a i m t (a%2) (τ/2) (t/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have T:=s.nn
 have G:=s.intt
 have U:=s.low oQ
 have l:=s.node oQ
 obtain⟨d,Bk⟩:=s.z rfl
 have b:=c.floor.second e
 have L:0<=(a%2)/\0<=1-(a%2):=by omega
 have M:0<=a-(a%2):=Q0 ha
 have N:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=Q0 G
 have O:0<=a:=Q0 ha
 have P:0<=τ:=Q0 ht
 have Q:0<=i:=Q0 T
 have n:0<=m:=Q0 mn
 have o:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=Q0 K
 have p:0<=H+1:=Q0 U
 have q:0<=(8*a+20*ρ-8*τ)+12:=Q0 d
 have r:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have u:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have v:0<=y/\0<=1-y:=by clear*-l;split_ifs at l<;>omega
 have w:0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-l;split_ifs at l<;>omega
 have x:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+13:=Q0 Bk
 have A:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(16):=Q0 Bk
 have B:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have C:0<=φ+t-2*(t/2):=Q0 b
 have D:0<=φ+1:=Q0 b
 have E:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear*-c e ha;by_cases I:uiu a ρ τ y t
  ·have law:=(c.law I).second e
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at I
  omega
 have f:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have J:=c.floor.firstEven oT;unfold zz at J;clear*-J;omega
 have g:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+16\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+20:=by
  have k (h:0<τ):=s.uv5 oQ h
  norm_num[ubQ.uhx,ubQ.ufX] at k
  clear*-k;omega
 have R:(a%2)=a-2*(a/2):=Q2
 have S:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q2
 unfold eA0
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-L;omega
 ·clear*-M;omega
 ·clear*-N;omega
 ·clear*-O;omega
 ·clear*-P;omega
 ·clear*-Q;omega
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
 ·clear*-f;omega
 ·clear*-g;omega
 ·clear*-R;omega
 ·clear*-S;omega
def eA1(H a i m t x0 x1 x2 x3 x4 x5 x6 b y ρ τ φ:ℤ):Prop:=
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
 ((0<=H+1))/\
 ((0<=8*a+20*ρ-8*τ+8))/\
 ((0<=b))/\
 ((0<=b-τ+2))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ+12)\/(0<=-3*H+7*a+20*ρ-24*τ+11)\/(0<=5*a+20*ρ-40*τ+15))/\
 ((0<=-τ)\/(0<=7*a+20*ρ-8*τ)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
 ((0<=7*a+20*ρ-8*τ+11)\/(0<=4*H+4*a+20*ρ-8*τ+12))/\
 ((0<=8*a+20*ρ-8*τ+7)\/(0<=H-a-1/\0<=τ-1))/\
 ((0<=8*a+20*ρ-8*τ+3)\/(0<=-8*a-20*ρ+8*τ-5)\/(0<=τ-1)\/(0<=-τ-1)\/(0<=a-8)\/(0<=-a+6)\/(0<=H-5))/\
 ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
 ((0<=t-2*x5/\0<=-t+2*x5+1))/\
 ((0<=t-2*x5+φ))/\
 ((0<=φ+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=-τ+3)\/(0<=τ-5)\/(0<=b-τ))/\
 ((0<=2*x2-τ/\0<=-2*x2+τ))/\
 ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
 ((0<=a-2*x1/\0<=-a+2*x1+1))/\
 ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
 ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ+1))/\
 ((0<=t-2*x5/\0<=-t+2*x5+1))
lemma i4I{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(N:(2:ℤ)∣τ)
 (c:aa8 j a ρ τ y t φ)(e:j=1):
  eA1 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) (τ/4) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have M:=s.intt
 have mh:=s.low oQ
 have k:=s.node oQ
 obtain⟨d,Bk,pos,first,tr⟩:=s.o rfl
 have P (h:0<τ):=s.uv5 oQ h
 norm_num[ubQ.uhx,ubQ.ufX] at P
 have b:=c.floor.second e
 have Q:=c.floor.firstEven oT
 unfold zz at Q
 have R:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have S:0<=(a%2)/\0<=1-(a%2):=by omega
 have T:0<=a-(a%2):=Q0 ha
 have U:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=Q0 M
 have V:0<=a:=Q0 ha
 have W:0<=τ:=Q0 ht
 have F:0<=i:=Q0 hn
 have l:0<=m:=Q0 mn
 have n:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=Q0 N
 have p:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have q:0<=H+1:=Q0 mh
 have r:0<=(8*a+20*ρ-8*τ)+8:=Q0 d
 have u:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have v:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have w:0<=y/\0<=1-y:=by clear*-k;split_ifs at k<;>omega
 have x:0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-k;split_ifs at k<;>omega
 have z:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+12\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+15:=Q0 P
 have A:0<=-τ\/0<=(8*a+20*ρ-8*τ)-a\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=Q0 Bk
 have B:0<=(8*a+20*ρ-8*τ)-a+11\/0<=(8*a+20*ρ-8*τ)-4*a+4*H+(12):=Q0 Bk
 have C:0<=(8*a+20*ρ-8*τ)+7\/0<=H-a-1/\0<=τ-1:=Q1 d pos
 have D:0<=(8*a+20*ρ-8*τ)-(-3)\/0<=(-5)-(8*a+20*ρ-8*τ)\/0<=τ-(1)\/0<=(-1)-τ\/0<=a-(8)\/0<=(6)-a\/0<=H-5:=Q0 first
 have E:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q0 Q
 have G:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have I:0<=φ+t-2*(t/2):=Q0 b
 have J:0<=φ+1:=Q0 b
 have K:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear*-c e ha;by_cases O:uiu a ρ τ y t
  ·have law:=(c.law O).second e
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at O
  omega
 have g:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f:0<=3-τ\/0<=τ-5\/0<=(Ce 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold Ce BG;split_ifs<;>omega
 have L:τ=2*(τ/2):=Q0 N
 have g1:(a%2)=a-2*(a/2):=Q2
 have g2:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q2
 have g4:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=Q2
 have g5:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q2
 have g6:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=Q2
 unfold eA1
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-R;omega
 ·clear*-S;omega
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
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
 ·clear*-g;omega
 ·clear*-f;omega
 ·clear*-L;omega
 ·clear*-g1;omega
 ·clear*-g2;omega
 ·clear*-g4;omega
 ·clear*-g5;omega
 ·clear*-g6;omega
def eA2(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 b c y ρ τ φ:ℤ):Prop:=
 ((0<=-a+x0+2*x1/\0<=a-x0-2*x1))/\
 ((0<=x0/\0<=-x0+1))/\
 ((0<=a-x0))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a))/\
 ((0<=τ))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x2+τ/\0<=2*x2-τ))/\
 ((0<=H))/\
 ((0<=8*a+20*ρ-8*τ))/\
 ((0<=c))/\
 ((0<=c-τ+2))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
 ((0<=-τ)\/(0<=4*H+4*a+20*ρ-8*τ-4)\/(0<=-3*H+7*a+20*ρ-24*τ+3)\/(0<=5*a+20*ρ-40*τ+5))/\
 ((0<=τ-1)\/(0<=7*a+20*ρ-8*τ))/\
 ((0<=-a/\0<=-b)\/(0<=a-1/\0<=b-1/\0<=-b+1))/\
 ((0<=-b+1))/\
 ((0<=8*a+20*ρ-8*τ-1)\/(0<=-τ)\/(0<=H-a-1))/\
 ((0<=a-2*x3+y+ρ-2*τ/\0<=-a+2*x3-y-ρ+2*τ))/\
 ((0<=t-2*x4/\0<=-t+2*x4+1))/\
 ((0<=t-2*x4+φ))/\
 ((0<=φ+1))/\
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
lemma i4J{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(N:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(e:j=1):
  eA2 H a i m t (a%2) (a/2) (τ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (((a+y+ρ-2*τ+t)/2+t)/2) (τ/4) (if (1:ℤ)<=a then (1:ℤ) else 0) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have M:=s.intt
 have mh:=s.mid oQ
 have h:=s.node oQ
 obtain⟨d,Bk,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have c:=b.floor.second e
 have O:=b.floor.firstEven oT
 unfold zz at O
 have P:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have Q:0<=(a%2)/\0<=1-(a%2):=by omega
 have R:0<=a-(a%2):=Q0 ha
 have S:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=Q0 M
 have T:0<=a:=Q0 ha
 have U:0<=τ:=Q0 ht
 have V:0<=i:=Q0 hn
 have k:0<=m:=Q0 mn
 have l:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=Q0 N
 have n:0<=H:=Q0 mh
 have o:0<=(8*a+20*ρ-8*τ):=Q0 d
 have p:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have q:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have r:0<=y/\0<=1-y:=by clear*-h;split_ifs at h<;>omega
 have u:0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-h;split_ifs at h<;>omega
 have v:0<=-τ\/0<=(8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0<=(8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0<=(8*a+20*ρ-8*τ)-3*a-32*τ+5:=Q0 hp
 have w:0<=τ-1\/0<=(8*a+20*ρ-8*τ)-a+0:=Q0 Bk
 have x:0<=-a/\0<=-(if (1:ℤ)<=a then (1:ℤ) else 0)\/0<=a-1/\0<=(if (1:ℤ)<=a then (1:ℤ) else 0)-1/\0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have z:0<=1-(if (1:ℤ)<=a then (1:ℤ) else 0):=by split_ifs<;>omega
 have A:0<=(8*a+20*ρ-8*τ)-1\/0<=-τ\/0<=H-a-1:=Q1 pos d
 have B:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q0 O
 have C:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have D:0<=φ+t-2*(t/2):=Q0 c
 have E:0<=φ+1:=Q0 c
 have G:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have I:0<=(((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have J:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)+t\/0<=2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-b e ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).agX.2
   simp only[zz,XB] at law
   omega
  unfold uiu Sk at f
  omega
 have K:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases f:uiu a ρ τ y t
  ·have law:=(b.law f).second e
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at f
  omega
 have g:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have L:τ=2*(τ/2):=Q0 N
 have W:(a%2)=a-2*(a/2):=Q2
 have F:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q2
 have g5:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=Q2
 have g7:0<=((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0<=1-(((a+y+ρ-2*τ+t)/2+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)):=Q2
 unfold eA2
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-P;omega
 ·clear*-Q;omega
 ·clear*-R;omega
 ·clear*-S;omega
 ·clear*-T;omega
 ·clear*-U;omega
 ·clear*-V;omega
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
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-g;omega
 ·clear*-L;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-g5;omega
 ·clear*-g7;omega
def eA3(H a i m t x0 x1 x2 x3 x4 b y ρ τ φ:ℤ):Prop:=
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=i))/\
 ((0<=m))/\
 ((0<=-2*x1+τ/\0<=2*x1-τ))/\
 ((0<=H))/\
 ((0<=8*a+20*ρ-8*τ-16))/\
 ((0<=b))/\
 ((0<=b-τ+2))/\
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ/\0<=-y)\/(0<=τ-1/\0<=y-1))/\
 ((0<=a-1/\0<=-a+1))/\
 ((0<=φ+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=τ))/\
 ((0<=a-2*x2+y+ρ-2*τ/\0<=-a+2*x2-y-ρ+2*τ))/\
 ((0<=-τ+3)\/(0<=τ-5)\/(0<=b-τ))/\
 ((0<=4*x3-b/\0<=-4*x3+b))/\
 ((0<=a-x0-2*x4/\0<=-a+x0+2*x4))/\
 ((0<=-4*x3+τ/\0<=4*x3-τ+3))/\
 ((0<=a-2*x4/\0<=-a+2*x4+1))
lemma i4K{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(D:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(e:j=1):
  eA3 H a i m t (a%2) (τ/2) ((a+y+ρ-2*τ)/2) (τ/4) (a/2) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have mn:=s.mn
 have P:=s.nn
 have C:=s.intt
 have Q:=s.mid oQ
 have l:=s.node oQ
 obtain⟨d,sim,tr⟩:=s.tri rfl
 have c:=b.floor.second e
 have G:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=Q0 C
 have I:0<=i:=Q0 P
 have o:0<=m:=Q0 mn
 have p:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=Q0 D
 have q:0<=H:=Q0 Q
 have r:0<=(8*a+20*ρ-8*τ)-16:=Q0 d
 have u:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have v:0<=(Ce 2 τ)-τ+2:=by unfold Ce BG;split_ifs<;>omega
 have w:0<=y/\0<=1-y:=by clear*-l;split_ifs at l<;>omega
 have x:0<=-τ/\0<=-y\/0<=τ-1/\0<=y-1:=by clear*-l;split_ifs at l<;>omega
 have z:0<=a-1/\0<=-(a-1):=Q0 sim
 have A:0<=φ+1:=Q0 c
 have B:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases E:uiu a ρ τ y t
  ·have law:=(b.law E).second e
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at E
  omega
 have g:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have n:=s.intt;clear*-n;omega
 have h:0<=τ:=by exact s.ht
 have k:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have n:=b.floor.firstEven oT;unfold zz at n;clear*-n;omega
 have f:0<=3-τ\/0<=τ-5\/0<=(Ce 2 τ)-τ:=by have O:=s.ht;clear*-O;unfold Ce BG;split_ifs<;>omega
 have M:(Ce 2 τ)=4*(τ/4):=by have N:=s.ht;clear*-D N;unfold Ce BG;split_ifs<;>omega
 have J:(a%2)=a-2*(a/2):=Q2
 have K:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q2
 have L:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q2
 unfold eA3
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-G;omega
 ·clear*-I;omega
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
 ·clear*-g;omega
 ·clear*-h;omega
 ·clear*-k;omega
 ·clear*-f;omega
 ·clear*-M;omega
 ·clear*-J;omega
 ·clear*-K;omega
 ·clear*-L;omega
def eA4(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 b y ρ τ φ:ℤ):Prop:=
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
 ((0<=y/\0<=-y+1))/\
 ((0<=-τ)\/(0<=-y))/\
 ((0<=-τ)\/(0<=8*a+20*ρ-8*τ-1)\/(0<=-x0)\/(0<=-ρ-2/\0<=3*a-8*τ))/\
 ((0<=8*a+20*ρ-8*τ-1)\/(0<=τ-1)\/(0<=-a))/\
 ((0<=4*H+4*a-4*y+20*ρ-8*τ)\/(0<=-3*H+7*a+3*y+20*ρ-24*τ)\/(0<=5*a+5*y+20*ρ-40*τ))/\
 ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
 ((0<=t-2*x5/\0<=-t+2*x5+1))/\
 ((0<=t-2*x5+φ))/\
 ((0<=φ+1))/\
 ((0<=a+t-2*x6+y+ρ-2*τ/\0<=-a-t+2*x6-y-ρ+2*τ+1))/\
 ((0<=-τ)\/(0<=-t-1)\/(0<=-a-ρ-6*τ+1)\/(0<=-4*a-3*y-4*ρ-2)\/(0<=-t+y-4*τ-1)\/(0<=-a-t-ρ-2*τ-1)\/(0<=a+y+ρ-2*τ)\/(0<=-a+2*t+2*y+2*ρ-4*τ+2*φ+2)\/(0<=-2*a+2*t-y-2*ρ-4*τ+2*φ+2)\/(0<=a+2*y+ρ-6*τ+φ+1)\/(0<=y-4*τ+φ+1)\/(0<=a+y+ρ-2*τ+φ))/\
 ((0<=-H-a+2*t-y/\0<=H+a-2*t+y))/\
 ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ))/\
 ((0<=4*x7-b/\0<=-4*x7+b))/\
 ((0<=a-x0-2*x1/\0<=-a+x0+2*x1))/\
 ((0<=a-2*x1/\0<=-a+2*x1+1))/\
 ((0<=-2*x3+ρ/\0<=2*x3-ρ+1))/\
 ((0<=a-2*x4+y+ρ-2*τ/\0<=-a+2*x4-y-ρ+2*τ+1))/\
 ((0<=t-2*x5/\0<=-t+2*x5+1))/\
 ((0<=-4*x7+τ/\0<=4*x7-τ+3))
lemma i4L{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(K:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(e:j=1):
  eA4 H a i m t (a%2) (a/2) (τ/2) (ρ/2) ((a+y+ρ-2*τ)/2) (t/2) ((a+y+ρ-2*τ+t)/2) (τ/4) (Ce 2 τ) y ρ τ φ:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have J:=s.intt
 have mh:=s.mid oQ
 have f:=s.uuO
 obtain⟨⟨yl,yh⟩,yu,d,do0,Bk,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have c:=b.floor.second e
 have M:=b.floor.firstEven oT
 unfold zz at M
 have N:0<=(a%2)-a+2*(a/2)/\0<=-((a%2)-a+2*(a/2)):=by omega
 have O:0<=(a%2)/\0<=1-(a%2):=by omega
 have P:0<=a-(a%2):=Q0 ha
 have Q:0<=2*t-a-H-y/\0<=-(2*t-a-H-y):=Q0 J
 have R:0<=a:=Q0 ha
 have S:0<=τ:=Q0 ht
 have T:0<=i:=Q0 hn
 have n:0<=m:=Q0 mn
 have o:0<=τ-2*(τ/2)/\0<=-(τ-2*(τ/2)):=Q0 K
 have p:0<=(ρ)-2*(ρ/2)/\0<=1-(ρ)+2*(ρ/2):=by omega
 have q:0<=H:=Q0 mh
 have r:0<=(8*a+20*ρ-8*τ):=Q0 d
 have u:0<=(Ce 2 τ):=by unfold Ce BG;split_ifs<;>omega
 have v:0<=y/\0<=1-y:=Q1 yl yh
 have w:0<=-τ\/0<=-y:=Q0 yu
 have x:0<=-τ\/0<=(8*a+20*ρ-8*τ)-1\/0<=-(a%2)\/0<=-ρ-2/\0<=3*a-8*τ:=Q1 pos d
 have z:0<=(8*a+20*ρ-8*τ)-1\/0<=τ-1\/0<=-a:=by have k:=s.ht;clear*-d e0 k;omega
 have A:0<=(8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0<=(8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0<=(8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=Q0 f
 have B:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q0 M
 have C:0<=(t)-2*(t/2)/\0<=1-(t)+2*(t/2):=by omega
 have D:0<=φ+t-2*(t/2):=Q0 c
 have E:0<=φ+1:=Q0 c
 have G:0<=((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0<=1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have I:0<=-τ\/0<=-t-1\/0<=1-a-ρ-6*τ\/0<=-(4*a+3*y+4*ρ+1)-1\/0<=-(t+4*τ-y)-1\/0<=-(t+4*τ-y+(a+y+ρ-2*τ))-1\/0<=(a+y+ρ-2*τ)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0<=2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0<=φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0<=φ+(a+y+ρ-2*τ):=by
  clear*-b e ha;by_cases L:uiu a ρ τ y t
  ·have law:=(b.law L).second e
   simp only[zz,XB,afN,Sk] at law
   omega
  unfold uiu Sk at L
  omega
 have g:0<=2*t-a-H-y/\0<=a+H+y-2*t:=by have l:=s.intt;clear*-l;omega
 have h:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have l:=b.floor.firstEven oT;unfold zz at l;clear*-l;omega
 have gC:(Ce 2 τ)=4*(τ/4):=by have gq:=s.ht;clear*-K gq;unfold Ce BG;split_ifs<;>omega
 have U:(a%2)=a-2*(a/2):=Q2
 have V:0<=a-2*(a/2)/\0<=1-(a-2*(a/2)):=Q2
 have W:0<=ρ-2*(ρ/2)/\0<=1-(ρ-2*(ρ/2)):=Q2
 have F:0<=(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0<=1-((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=Q2
 have g6:0<=t-2*(t/2)/\0<=1-(t-2*(t/2)):=Q2
 have g8:0<=τ-4*(τ/4)/\0<=3-(τ-4*(τ/4)):=Q2
 unfold eA4
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear*-N;omega
 ·clear*-O;omega
 ·clear*-P;omega
 ·clear*-Q;omega
 ·clear*-R;omega
 ·clear*-S;omega
 ·clear*-T;omega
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
 ·clear*-g;omega
 ·clear*-h;omega
 ·clear*-gC;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-g6;omega
 ·clear*-g8;omega
def bmY:tK:=⟨11839362,5727531,393693,850122,107903,728414,426875⟩
lemma iDP(H a i m t x0 x1 x2 x3 g y ρ τ φ:ℤ)(j:exW H a i m t x0 x1 x2 x3 g y ρ τ φ):
 0<=1899995*H+2100005*a+107903*i+426875*m-850122*x0+2585784*g-121447*y+5328440*ρ-4200002*τ+11839362:=by
 obtain⟨⟨_,f4_1⟩,f5,f7,f9,f10,⟨_,f11_1⟩,f13,oK,jW,⟨_,f18_1⟩,c,e,b,⟨_,gC_1⟩⟩:=j
 by_contra! f
 have h:0<=-1899995*H-2100005*a-107903*i-426875*m+850122*x0-2585784*g+121447*y-5328440*ρ+4200002*τ-11839363:=Q0 f
 rcases b with b|b|b<;>[(rcases c with ⟨c,d⟩|⟨c,d⟩<;>[(rcases e with e|e<;>linarith);linarith]);linarith;linarith]
lemma iD4{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:True):
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-121447*(y)-2068626*(τ)+2585784*(Ce 1 τ)+107903*(i)+426875*(m)-850122*((a%2))+11839362:=by
 have e:=iDP _ _ _ _ _ _ _ _ _ _ _ _ _ _ (iU8 s d b c)
 linarith only[e]
lemma iDQ(H a i m t x0 x1 x2 j y ρ τ φ:ℤ)(l:exX H a i m t x0 x1 x2 j y ρ τ φ):
 0<=1899995*H+2100005*a+107903*i+426875*m-850122*x0+2585784*j-121447*y+5328440*ρ-4200002*τ+5727531:=by
 obtain⟨⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨_,f11_1⟩,f13,oK,jW,⟨_,f18_1⟩,c,e,d,f,⟨_,gC_1⟩⟩:=l
 by_contra! g
 have k:0<=-1899995*H-2100005*a-107903*i-426875*m+850122*x0-2585784*j+121447*y-5328440*ρ+4200002*τ-5727532:=Q0 g
 rcases f with f|⟨f,h⟩<;>[(rcases d with d|d|d<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(rcases e with e|e<;>linarith);linarith]);linarith;(cases wa x0 1<;>[(cases wa a 1<;>[(cases wa ρ 1<;>linarith);linarith]);(cases wa t 1<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>linarith);linarith])])]);linarith]
lemma iD5{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:True):
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-121447*(y)-2068626*(τ)+2585784*(Ce 1 τ)+107903*(i)+426875*(m)-850122*((a%2))+5727531:=by
 have e:=iDQ _ _ _ _ _ _ _ _ _ _ _ _ _ (iU9 s d b c)
 linarith only[e]
lemma iDR(H a i m t x0 x1 x2 l n y ρ τ φ:ℤ)(p:exY H a i m t x0 x1 x2 l n y ρ τ φ):
 0<=1899995*H+2100005*a+107903*i+426875*m-850122*x0-728414*l+2585784*n-121447*y+5328440*ρ-4200002*τ:=by
 obtain⟨⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,f7,f9,f10,f13,oK,jW,kI,⟨Fk,f18_1⟩,d,h,j,e,f26,⟨f111,f111_1⟩,f112,f,⟨g1,_⟩,⟨g2,g2_1⟩⟩:=p
 by_contra! k
 have o:0<=-1899995*H-2100005*a-107903*i-426875*m+850122*x0+728414*l-2585784*n+121447*y-5328440*ρ+4200002*τ-1:=Q0 k
 rcases j with j|j<;>[(rcases h with h|h|h|h<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>[(cases wa t 1<;>[(rcases e with ⟨e,c⟩|⟨e,c,g⟩<;>linarith);(cases wa x1 1<;>[linarith;(cases wa t 2<;>[(cases wa ρ 0<;>linarith);(cases wa x1 2<;>[linarith;(cases wa t 3<;>[linarith;(cases wa x1 3<;>linarith)])])])])]);linarith]);(rcases e with ⟨e,c⟩|⟨e,c,g⟩<;>[(cases wa t 1<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);(cases wa ρ 1<;>linarith)]);(cases wa ρ 1<;>[linarith;(rcases f with f|f|f<;>[linarith;(cases wa ρ 2<;>linarith);linarith])])]);(rcases d with ⟨d,b⟩|⟨d,b⟩<;>[(cases wa t 1<;>[(rcases e with ⟨e,c⟩|⟨e,c,g⟩<;>linarith);(cases wa x1 1<;>[linarith;(cases wa t 2<;>[(cases wa ρ 0<;>linarith);(cases wa x1 2<;>[linarith;(cases wa t 3<;>[linarith;(cases wa x1 3<;>linarith)])])])])]);(cases wa ρ 1<;>linarith)]);(rcases d with ⟨d,b⟩|⟨d,b⟩<;>[(cases wa t 1<;>[(rcases e with ⟨e,c⟩|⟨e,c,g⟩<;>linarith);(cases wa x1 1<;>[linarith;(cases wa t 2<;>[(cases wa ρ 0<;>linarith);linarith])])]);linarith])]);(rcases e with ⟨e,c⟩|⟨e,c,g⟩<;>[(cases wa t 1<;>[(rcases d with ⟨d,b⟩|⟨d,b⟩<;>linarith);(cases wa ρ 1<;>linarith)]);(cases wa ρ 1<;>[linarith;(rcases f with f|f|f<;>[linarith;(cases wa ρ 2<;>linarith);linarith])])])]
lemma iD6{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:True):
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-121447*(y)-2068626*(τ)+2585784*(Ce 1 τ)+107903*(i)+426875*(m)-850122*((a%2))-728414*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have e:=iDR _ _ _ _ _ _ _ _ _ _ _ _ _ _ (iVa s d b c)
 linarith only[e]
lemma iDS(H a i m t x0 x1 x2 c y ρ τ φ:ℤ)(e:exZ H a i m t x0 x1 x2 c y ρ τ φ):
 0<=1899995*H+2100005*a+107903*i+426875*m-850122*x0+2585784*c-121447*y+5328440*ρ-4200002*τ-393693:=by
 obtain⟨f9,f10,f13,oK,jW,kI,⟨_,f18_1⟩,⟨_,f21_1⟩,⟨g1,_⟩,⟨_,g3_1⟩⟩:=e
 by_contra! b
 have d:0<=-1899995*H-2100005*a-107903*i-426875*m+850122*x0-2585784*c+121447*y-5328440*ρ+4200002*τ+393692:=Q0 b
 linarith
lemma iD7{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:True):
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-121447*(y)-2068626*(τ)+2585784*(Ce 1 τ)+107903*(i)+426875*(m)-850122*((a%2))-393693:=by
 have e:=iDS _ _ _ _ _ _ _ _ _ _ _ _ _ (iVb s d b c)
 linarith only[e]
lemma iDT(H a i m t x0 x1 x2 x3 k y ρ τ φ:ℤ)(n:bxHone4 H a i m t x0 x1 x2 x3 k y ρ τ φ):
 0<=1899995*H+2100005*a+107903*i+426875*m-850122*x0+2585784*k-121447*y+5328440*ρ-4200002*τ:=by
 obtain⟨⟨f3,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,_,f,⟨Fk,f18_1⟩,b,c,e,d,g,⟨f111,_⟩,f112,⟨gC,gC_1⟩,⟨g1,g1_1⟩,⟨g2,g2_1⟩,_⟩:=n
 by_contra! h
 have l:0<=-1899995*H-2100005*a-107903*i-426875*m+850122*x0-2585784*k+121447*y-5328440*ρ+4200002*τ-1:=Q0 h
 rcases g with g|g|g<;>[(cases wa ρ 1<;>[(rcases e with e|e|e|⟨e,j⟩<;>[linarith;(cases wa H 1<;>[(cases wa t 1<;>[linarith;(cases wa x1 1<;>linarith)]);(rcases b with b|b<;>[linarith;(cases wa a 2<;>[(cases wa τ 1<;>linarith);(cases wa x1 1<;>linarith)])])]);(cases wa x1 1<;>linarith);linarith]);(rcases f with f|f|f<;>[linarith;(cases wa x3 1<;>[(cases wa t 1<;>linarith);linarith]);linarith])]);(rcases c with c|c|c<;>[linarith;(rcases b with b|b<;>[(rcases d with d|d|d<;>[linarith;linarith;(cases wa t 1<;>linarith)]);linarith]);(rcases b with b|b<;>[(cases wa x1 2<;>[(cases wa x3 0<;>[(cases wa ρ (-1)<;>[linarith;(cases wa a 3<;>linarith)]);linarith]);(cases wa ρ (-1)<;>[(cases wa a 6<;>[linarith;(cases wa x1 3<;>[linarith;(cases wa ρ (-2)<;>linarith)])]);linarith])]);(cases wa t 1<;>[linarith;(cases wa x1 1<;>[linarith;(cases wa t 2<;>linarith)])])])]);(rcases c with c|c|c<;>[linarith;(rcases b with b|b<;>[(rcases d with d|d|d<;>[linarith;linarith;(cases wa t 1<;>linarith)]);linarith]);(rcases b with b|b<;>[(cases wa x1 1<;>[(cases wa ρ 0<;>linarith);linarith]);(cases wa t 1<;>linarith)])])]
lemma iD8{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(d:(1:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:True):
 0<=266422*((8*a+20*ρ-8*τ))+1899995*(H)-31371*(a)-121447*(y)-2068626*(τ)+2585784*(Ce 1 τ)+107903*(i)+426875*(m)-850122*((a%2))+0:=by
 have e:=iDT _ _ _ _ _ _ _ _ _ _ _ _ _ _ (iVc s d b c)
 linarith only[e]
lemma iU2{j:ℕ}(d:True):
 a9E ⟨266422,1899995,-31371,-121447,-2068626,2585784,0⟩ bmY 1 5 j:=by
 intro k a H ρ τ y t φ i m s c _ b
 have f:=s.kind
 interval_cases k
 ·have v:=iD4 s c b d
  norm_num[bmY,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iD5 s c b d
  norm_num[bmY,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iD6 s c b d
  by_cases e:(1:ℤ)<=a<;>norm_num[bmY,tK.Qi,tK.node,KP.eval,e] at v ⊢<;>linarith only[v]
 ·have v:=iD7 s c b d
  norm_num[bmY,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iD8 s c b d
  norm_num[bmY,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
lemma iU5{W A R H a S U C B n0 n1 v c E i m:ℤ}
 (b:Pl W A R H a S U C B)(e:4*U<=W+n0+n1)
 (paid:bmY.total
  ((⟨266422,1899995,-31371,-121447,-2068626,2585784,0⟩:KP).eval
   (8*A+20*R-8*(262144+U)) H A a (262144+U) C B) n0 n1 v c E i m):
  ado bmY
   4200000 0 W n0 n1 v c E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,d⟩:=b
 unfold ado
 simp only[bmY,tK.total,KP.eval] at paid ⊢
 norm_num
 rcases d with d|d<;>linarith only[hm,hu,hy,he,hc,hn,hb,d,paid,e]
def bdQ:tK:=⟨5530656,1514610,7480163,100359,107903,38338,426875⟩
lemma iLo(H a i m t x0 x1 x2 x3 x4 x5 j y ρ τ φ:ℤ)(l:eA0 H a i m t x0 x1 x2 x3 x4 x5 j y ρ τ φ):
 0<=1139432*H+2860568*a+107903*i+426875*m-100359*x0+206743*j+331725*y+7151420*ρ-4199996*τ+1514604*φ+5530656:=by
 obtain⟨⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,oK,jW,kI,⟨f19,f19_1⟩,e,g,d,⟨_,f26_1⟩,f27,f28,b,⟨f113,f113_1⟩,c,⟨_,g1_1⟩,⟨g6,_⟩⟩:=l
 by_contra! h
 have k:0<=-1139432*H-2860568*a-107903*i-426875*m+100359*x0-206743*j-331725*y-7151420*ρ+4199996*τ-1514604*φ-5530657:=Q0 h
 rcases e with ⟨e,f⟩|⟨e,f⟩<;>[(cases wa x2 0<;>[linarith;(rcases g with g|g<;>[linarith;(cases wa x3 1<;>[linarith;(cases wa x5 2<;>[linarith;(cases wa t 2<;>[linarith;(cases wa x2 1<;>linarith)])])])])]);(rcases d with d|d|d<;>[linarith;(rcases b with b|b|b|b|b|b|b|b|b|b|b|b<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases c with c|c|c|c<;>linarith);linarith;linarith;linarith;linarith;(rcases c with c|c|c|c<;>linarith)]);(rcases b with b|b|b|b|b|b|b|b|b|b|b|b<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases wa x1 1<;>linarith);(cases wa x1 1<;>linarith);linarith;linarith;linarith;linarith])])]
lemma iLt{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:j=1):
 0<=357571*((8*a+20*ρ-8*τ))+1139432*(H)+331725*(y)-1339428*(τ)+206743*(Ce 2 τ)+1514604*(φ)+107903*(i)+426875*(m)-100359*((a%2))+5530656:=by
 have e:=iLo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (i4H s d b c)
 linarith only[e]
lemma iLp(H a i m t x0 x1 x2 x3 x4 x5 x6 l y ρ τ φ:ℤ)(p:eA1 H a i m t x0 x1 x2 x3 x4 x5 x6 l y ρ τ φ):
 0<=1139432*H+2860568*a+107903*i+426875*m-100359*x0+206743*l+331725*y+7151420*ρ-4199996*τ+1514604*φ+1514610:=by
 obtain⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,oK,jW,kI,⟨f19,f19_1⟩,f,c,g,h,j,d,⟨f31,f31_1⟩,⟨f32,f32_1⟩,f33,f34,b,⟨f111,_⟩,_,_,⟨g1,_⟩,⟨g2,g2_1⟩,⟨g4,_⟩,⟨g5,_⟩,_⟩:=p
 by_contra! k
 have o:0<=-1139432*H-2860568*a-107903*i-426875*m+100359*x0-206743*l-331725*y-7151420*ρ+4199996*τ-1514604*φ-1514611:=Q0 k
 rcases j with j|⟨j,n⟩<;>[(rcases f with ⟨f,e⟩|⟨f,e⟩<;>[(cases wa x5 0<;>[linarith;(cases wa ρ (-1)<;>[(rcases h with h|h<;>[(cases wa x1 2<;>[linarith;(cases wa t 2<;>[linarith;(cases wa x5 1<;>[linarith;(rcases d with d|d|d|d|d|d|d<;>[(cases wa x3 (-1)<;>[(cases wa a 8<;>[linarith;(cases wa x1 4<;>[linarith;(cases wa t 4<;>[linarith;(cases wa x5 2<;>[linarith;(cases wa ρ (-4)<;>[(cases wa x3 (-2)<;>[(cases wa x5 3<;>linarith);linarith]);(cases wa x1 5<;>[(cases wa x4 3<;>linarith);(cases wa t 5<;>linarith)])])])])])]);(cases wa x0 1<;>[(cases wa H 0<;>[linarith;(cases wa a 5<;>linarith)]);linarith])]);(cases wa x1 3<;>[(cases wa x4 2<;>linarith);(cases wa t 3<;>[linarith;(cases wa ρ (-2)<;>linarith)])]);linarith;linarith;(cases wa x1 4<;>[linarith;(cases wa t 4<;>[linarith;(cases wa x5 2<;>[linarith;(cases wa ρ (-4)<;>[(cases wa x3 (-2)<;>[(cases wa x5 3<;>linarith);linarith]);(cases wa x1 5<;>[(cases wa x4 3<;>linarith);(cases wa t 5<;>linarith)])])])])]);(cases wa x1 3<;>[(cases wa x4 2<;>linarith);(cases wa t 3<;>[linarith;(cases wa ρ (-2)<;>linarith)])]);linarith])])])]);linarith]);(cases wa x3 0<;>[(cases wa a 2<;>[linarith;(cases wa x1 1<;>[linarith;(cases wa x4 1<;>linarith)])]);linarith])])]);(rcases g with g|g|g<;>[linarith;(rcases b with b|b|b|b|b|b|b|b|b|b|b|b<;>[linarith;linarith;linarith;linarith;linarith;linarith;(rcases c with c|c|c|c<;>[linarith;(cases wa t 2<;>[(cases wa x1 1<;>[(cases wa t 1<;>[linarith;(cases wa x2 1<;>linarith)]);(cases wa τ 2<;>[(cases wa x2 1<;>linarith);linarith])]);(cases wa x5 1<;>[linarith;(cases wa l 1<;>[(cases wa H 1<;>[(cases wa x1 2<;>[linarith;(cases wa t 3<;>linarith)]);linarith]);(cases wa τ 3<;>[(cases wa H 1<;>[(cases wa x1 2<;>linarith);linarith]);(cases wa x2 2<;>linarith)])])])]);(cases wa x2 1<;>linarith);linarith]);(cases wa x2 1<;>[linarith;(cases wa x5 0<;>[linarith;(cases wa x3 1<;>[(cases wa ρ 1<;>linarith);linarith])])]);linarith;(rcases c with c|c|c|c<;>linarith);linarith;(rcases c with c|c|c|c<;>[linarith;(cases wa x4 1<;>[(cases wa t 2<;>[(cases wa x1 1<;>[(cases wa t 1<;>linarith);(cases wa τ 2<;>linarith)]);(cases wa x5 1<;>[linarith;(cases wa H 0<;>linarith)])]);linarith]);(cases wa x2 1<;>linarith);linarith])]);(rcases b with b|b|b|b|b|b|b|b|b|b|b|b<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases wa x2 1<;>[linarith;(cases wa t 2<;>[linarith;(cases wa x5 1<;>[linarith;(cases wa x1 2<;>[linarith;(cases wa x3 0<;>[(cases wa t 4<;>[linarith;(cases wa x5 2<;>[linarith;(cases wa ρ (-1)<;>linarith)])]);linarith])])])])]);(cases wa x2 1<;>[linarith;(cases wa x5 0<;>[linarith;(cases wa φ 2<;>[(cases wa t 1<;>[linarith;(cases wa ρ 1<;>[(cases wa t 2<;>[linarith;(cases wa x5 1<;>[linarith;(cases wa φ 1<;>[(cases wa t 3<;>linarith);(cases wa H 2<;>linarith)])])]);linarith])]);(cases wa x4 (-1)<;>[(cases wa x2 2<;>linarith);(cases wa t 1<;>[linarith;(cases wa H 0<;>[linarith;(cases wa a 2<;>[(cases wa ρ 1<;>linarith);linarith])])])])])])]);(cases wa x2 1<;>linarith);linarith;(cases wa x2 1<;>linarith);(cases wa x2 1<;>[linarith;(cases wa x5 0<;>[linarith;(cases wa φ 3<;>[(cases wa t 1<;>[linarith;(cases wa H 0<;>[(cases wa x1 1<;>[linarith;(cases wa x4 0<;>[linarith;(cases wa t 2<;>[linarith;(cases wa x1 2<;>[linarith;(cases wa x5 1<;>linarith)])])])]);(cases wa a 2<;>[(cases wa ρ 1<;>linarith);(cases wa x1 1<;>[linarith;(cases wa t 2<;>[linarith;(cases wa x5 1<;>[linarith;(cases wa ρ 0<;>[(cases wa x3 0<;>[(cases wa t 4<;>[linarith;(cases wa x5 2<;>[linarith;(cases wa x1 2<;>linarith)])]);linarith]);linarith])])])])])])]);(cases wa x4 (-1)<;>linarith)])])])])])]);(rcases f with ⟨f,e⟩|⟨f,e⟩<;>[linarith;(rcases b with b|b|b|b|b|b|b|b|b|b|b|b<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases wa x2 1<;>linarith);(cases wa x2 1<;>[linarith;(cases wa ρ 1<;>[(cases wa x5 1<;>[linarith;(cases wa φ 1<;>[(cases wa t 3<;>linarith);linarith])]);linarith])]);(cases wa x2 1<;>linarith);linarith;linarith;linarith])])]
lemma iLu{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:j=1):
 0<=357571*((8*a+20*ρ-8*τ))+1139432*(H)+331725*(y)-1339428*(τ)+206743*(Ce 2 τ)+1514604*(φ)+107903*(i)+426875*(m)-100359*((a%2))+1514610:=by
 have e:=iLp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (i4I s d b c)
 linarith only[e]
lemma iLq(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 n o y ρ τ φ:ℤ)(q:eA2 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 n o y ρ τ φ):
 0<=1139432*H+2860568*a+107903*i+426875*m-100359*x0-38338*n+206743*o+331725*y+7151420*ρ-4199996*τ+1514604*φ:=by
 obtain⟨⟨_,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,_⟩,f13,oK,jW,kI,⟨f19,f19_1⟩,c,k,h,e,f27,_,⟨f35,f35_1⟩,⟨f36,f36_1⟩,f37,f38,⟨f39,f39_1⟩,⟨f42,f42_1⟩,j,g,⟨f111,_⟩,⟨gdv,_⟩,⟨g1,_⟩,⟨g2,g2_1⟩,_,_⟩:=q
 by_contra! l
 have p:0<=-1139432*H-2860568*a-107903*i-426875*m+100359*x0+38338*n-206743*o-331725*y-7151420*ρ+4199996*τ-1514604*φ-1:=Q0 l
 rcases k with k|k|k|k<;>[(rcases h with h|h<;>[linarith;(rcases e with ⟨e,d⟩|⟨e,d,f⟩<;>[(cases wa x4 0<;>[linarith;(rcases c with ⟨c,b⟩|⟨c,b⟩<;>linarith)]);(cases wa t 1<;>[linarith;(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases wa x1 1<;>[(cases wa ρ 0<;>linarith);(cases wa x3 1<;>[linarith;(cases wa t 2<;>[linarith;(cases wa x1 2<;>[linarith;(cases wa x4 1<;>linarith)])])])]);linarith])])])]);(rcases g with g|g|g|g|g|g|g|g|g|g|g|g<;>[(rcases e with ⟨e,d⟩|⟨e,d,f⟩<;>[(cases wa t 1<;>[(cases wa x4 0<;>linarith);(rcases c with ⟨c,b⟩|⟨c,b⟩<;>linarith)]);linarith]);linarith;(rcases e with ⟨e,d⟩|⟨e,d,f⟩<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases wa t 1<;>[(cases wa x4 0<;>linarith);linarith]);linarith]);linarith]);linarith;linarith;linarith;(rcases e with ⟨e,d⟩|⟨e,d,f⟩<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases wa t 1<;>[(cases wa x4 0<;>linarith);linarith]);linarith]);(cases wa x2 1<;>linarith)]);(rcases e with ⟨e,d⟩|⟨e,d,f⟩<;>[(cases wa x3 0<;>[(rcases j with j|j|j|j|j|j|j|j<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases wa x4 1<;>linarith);(cases wa x5 0<;>[(cases wa x3 (-1)<;>linarith);(cases wa x4 1<;>linarith)])]);(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases wa t 1<;>[(cases wa x4 0<;>linarith);linarith]);linarith])]);(cases wa x4 1<;>[linarith;(cases wa x6 1<;>[linarith;(cases wa ρ 1<;>linarith)])])]);(rcases e with ⟨e,d⟩|⟨e,d,f⟩<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases wa t 1<;>linarith);linarith]);linarith]);(rcases e with ⟨e,d⟩|⟨e,d,f⟩<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases wa t 1<;>[(cases wa x4 0<;>linarith);linarith]);linarith]);linarith]);(rcases e with ⟨e,d⟩|⟨e,d,f⟩<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases wa t 1<;>[(cases wa x4 0<;>linarith);linarith]);linarith]);linarith]);(rcases c with ⟨c,b⟩|⟨c,b⟩<;>linarith)]);(rcases h with h|h<;>[linarith;(rcases e with ⟨e,d⟩|⟨e,d,f⟩<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases wa x4 0<;>linarith);linarith]);(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases wa t 1<;>[linarith;(cases wa x1 1<;>[(cases wa ρ 0<;>linarith);(cases wa x3 1<;>[linarith;(cases wa t 2<;>[linarith;(cases wa x1 2<;>[linarith;(cases wa x4 1<;>linarith)])])])])]);linarith])])]);(rcases e with ⟨e,d⟩|⟨e,d,f⟩<;>[(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases wa x4 0<;>linarith);linarith]);(rcases h with h|h<;>[linarith;(rcases c with ⟨c,b⟩|⟨c,b⟩<;>[(cases wa t 1<;>[linarith;(cases wa x1 1<;>[(cases wa ρ 0<;>linarith);(cases wa x3 1<;>[linarith;(cases wa t 2<;>linarith)])])]);linarith])])])]
lemma iLv{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:j=1):
 0<=357571*((8*a+20*ρ-8*τ))+1139432*(H)+331725*(y)-1339428*(τ)+206743*(Ce 2 τ)+1514604*(φ)+107903*(i)+426875*(m)-100359*((a%2))-38338*(if (1:ℤ)<=a then (1:ℤ) else 0)+0:=by
 have e:=iLq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (i4J s d b c)
 linarith only[e]
lemma iLr(H a i m t x0 x1 x2 x3 x4 g y ρ τ φ:ℤ)(j:eA3 H a i m t x0 x1 x2 x3 x4 g y ρ τ φ):
 0<=1139432*H+2860568*a+107903*i+426875*m-100359*x0+206743*g+331725*y+7151420*ρ-4199996*τ+1514604*φ-7480163:=by
 obtain⟨⟨f6,f6_1⟩,f9,f10,⟨f11,f11_1⟩,f13,oK,jW,kI,⟨f19,f19_1⟩,d,⟨f22,f22_1⟩,f27,b,⟨_,f111_1⟩,f112,⟨f113,f113_1⟩,c,⟨gC,_⟩,⟨g1,_⟩,⟨g4,_⟩,⟨_,g5_1⟩⟩:=j
 by_contra! f
 have h:0<=-1139432*H-2860568*a-107903*i-426875*m+100359*x0-206743*g-331725*y-7151420*ρ+4199996*τ-1514604*φ+7480162:=Q0 f
 rcases d with ⟨d,e⟩|⟨d,e⟩<;>[(cases wa t 1<;>[linarith;(cases wa ρ 1<;>linarith)]);(rcases b with b|b|b|b|b|b|b|b|b|b|b|b<;>[linarith;linarith;linarith;linarith;linarith;linarith;(cases wa τ 2<;>[(cases wa x1 1<;>linarith);linarith]);(cases wa x1 1<;>[linarith;(cases wa x2 0<;>[(cases wa ρ 2<;>[linarith;(rcases c with c|c|c<;>[(cases wa x1 2<;>linarith);linarith;(cases wa φ 4<;>[(cases wa x2 (-1)<;>[(cases wa t 2<;>linarith);linarith]);(cases wa g 5<;>linarith)])])]);linarith])]);linarith;(cases wa x1 1<;>linarith);linarith;(cases wa x1 1<;>[linarith;(cases wa x2 0<;>[(cases wa ρ 2<;>[linarith;(rcases c with c|c|c<;>linarith)]);linarith])])])]
lemma iLw{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:j=1):
 0<=357571*((8*a+20*ρ-8*τ))+1139432*(H)+331725*(y)-1339428*(τ)+206743*(Ce 2 τ)+1514604*(φ)+107903*(i)+426875*(m)-100359*((a%2))-7480163:=by
 have e:=iLr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (i4K s d b c)
 linarith only[e]
lemma iLs(H a i m t x0 x1 x2 x3 x4 x5 x6 x7 g y ρ τ φ:ℤ)(j:eA4 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 g y ρ τ φ):
 0<=1139432*H+2860568*a+107903*i+426875*m-100359*x0+206743*g+331725*y+7151420*ρ-4199996*τ+1514604*φ:=by
 obtain⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,_,⟨f12,f12_1⟩,f13,oK,jW,⟨f19,f19_1⟩,b,_,c,e,⟨f33,f33_1⟩,⟨f34,f34_1⟩,f35,f36,⟨f37,f37_1⟩,d,⟨f111,f111_1⟩,⟨_,f113_1⟩,⟨gC,_⟩,_,⟨_,g2_1⟩,⟨g4,_⟩,⟨g5,_⟩,_,⟨g8,_⟩⟩:=j
 by_contra! f
 have h:0<=-1139432*H-2860568*a-107903*i-426875*m+100359*x0-206743*g-331725*y-7151420*ρ+4199996*τ-1514604*φ-1:=Q0 f
 rcases e with e|e|e<;>[(rcases d with d|d|d|d|d|d|d|d|d|d|d|d<;>[(cases wa x5 0<;>[linarith;(rcases c with c|c|c<;>[(cases wa ρ 0<;>linarith);linarith;(cases wa x4 1<;>linarith)])]);linarith;(cases wa x5 0<;>[linarith;(rcases c with c|c|c<;>[(cases wa ρ 0<;>[linarith;(rcases b with b|b<;>[linarith;(cases wa x6 0<;>[linarith;(cases wa x0 1<;>linarith)])])]);linarith;(rcases b with b|b<;>[(cases wa x4 1<;>linarith);(cases wa τ 1<;>linarith)])])]);linarith;linarith;linarith;(cases wa x5 0<;>[linarith;(rcases c with c|c|c<;>[(rcases b with b|b<;>[(cases wa ρ 0<;>linarith);(cases wa τ 1<;>[(cases wa ρ 0<;>linarith);(cases wa x1 1<;>linarith)])]);(rcases b with b|b<;>[linarith;(cases wa x1 1<;>linarith)]);(rcases b with b|b<;>[(cases wa x4 1<;>linarith);linarith])])]);(rcases b with b|b<;>[(cases wa x5 0<;>[linarith;(rcases c with c|c|c<;>[(cases wa ρ 0<;>linarith);linarith;(cases wa x4 1<;>linarith)])]);(cases wa x5 0<;>[linarith;(cases wa x4 0<;>[(cases wa x6 (-1)<;>[linarith;(cases wa ρ 1<;>linarith)]);(rcases c with c|c|c<;>[(cases wa t 1<;>[linarith;(cases wa ρ 0<;>linarith)]);linarith;linarith])])])]);(cases wa x5 0<;>[linarith;(rcases c with c|c|c<;>[(cases wa ρ 0<;>[linarith;(cases wa x6 0<;>[linarith;(cases wa x0 1<;>[(cases wa a 1<;>[(rcases b with b|b<;>linarith);linarith]);linarith])])]);linarith;(cases wa τ 1<;>[(cases wa x4 1<;>linarith);linarith])])]);(cases wa x5 0<;>[linarith;(rcases c with c|c|c<;>[(rcases b with b|b<;>[(cases wa ρ 0<;>linarith);(cases wa ρ 0<;>[linarith;(cases wa x6 0<;>[linarith;(cases wa x0 1<;>[(cases wa a 1<;>linarith);linarith])])])]);linarith;(rcases b with b|b<;>[(cases wa x4 1<;>linarith);(cases wa τ 1<;>linarith)])])]);(cases wa x5 0<;>[linarith;(rcases c with c|c|c<;>[(rcases b with b|b<;>[(cases wa ρ 0<;>linarith);(cases wa ρ 0<;>[linarith;(cases wa x6 0<;>[linarith;(cases wa x0 1<;>[(cases wa a 1<;>linarith);linarith])])])]);linarith;(rcases b with b|b<;>[(cases wa x4 1<;>linarith);(cases wa τ 1<;>linarith)])])]);(cases wa x4 1<;>linarith)]);(cases wa x5 0<;>[linarith;(rcases c with c|c|c<;>[(rcases b with b|b<;>[(cases wa x1 1<;>[(cases wa ρ 0<;>[linarith;(cases wa x4 1<;>linarith)]);(cases wa x3 0<;>[(cases wa y 1<;>[(cases wa t 2<;>[linarith;(cases wa x1 2<;>[linarith;(cases wa x5 1<;>linarith)])]);(cases wa x5 1<;>[linarith;(cases wa x3 (-1)<;>[linarith;(cases wa x6 4<;>[(cases wa ρ (-1)<;>linarith);linarith])])])]);linarith])]);(cases wa x1 1<;>[(cases wa t 1<;>linarith);(cases wa x3 0<;>[(cases wa t 2<;>[linarith;(cases wa x1 2<;>[linarith;(cases wa x5 1<;>linarith)])]);linarith])])]);linarith;(rcases b with b|b<;>[(cases wa x4 1<;>linarith);linarith])])]);(cases wa x5 0<;>[linarith;(rcases c with c|c|c<;>[(rcases b with b|b<;>[(cases wa ρ 0<;>[linarith;(cases wa x4 1<;>linarith)]);linarith]);linarith;(rcases b with b|b<;>[(cases wa x4 1<;>linarith);linarith])])])]
lemma iLx{j:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m)(d:(2:ℤ)∣τ)
 (b:aa8 j a ρ τ y t φ)(c:j=1):
 0<=357571*((8*a+20*ρ-8*τ))+1139432*(H)+331725*(y)-1339428*(τ)+206743*(Ce 2 τ)+1514604*(φ)+107903*(i)+426875*(m)-100359*((a%2))+0:=by
 have e:=iLs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (i4L s d b c)
 linarith only[e]
lemma i4F{j:ℕ}(d:j=1):
 a9E ⟨357571,1139432,0,331725,-1339428,206743,1514604⟩ bdQ 2 5 j:=by
 intro k a H ρ τ y t φ i m s c _ b
 have f:=s.kind
 interval_cases k
 ·have v:=iLt s c b d
  norm_num[bdQ,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iLu s c b d
  norm_num[bdQ,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iLv s c b d
  by_cases e:(1:ℤ)<=a<;>norm_num[bdQ,tK.Qi,tK.node,KP.eval,e] at v ⊢<;>linarith only[v]
 ·have v:=iLw s c b d
  norm_num[bdQ,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=iLx s c b d
  norm_num[bdQ,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
lemma i4G{W A R H a S U C B n0 n1 v c E i m:ℤ}
 (b:Pl W A R H a S U C B)(e:4*U<=W+n0+n1)
 (paid:bdQ.total
  ((⟨357571,1139432,0,331725,-1339428,206743,1514604⟩:KP).eval
   (8*A+20*R-8*(262144+U)) H A a (262144+U) C B) n0 n1 v c E i m):
  ado bdQ
   4199998 0 W n0 n1 v c E i m:=by
 obtain⟨hm,hu,hy,he,hc,hn,hb,d⟩:=b
 unfold ado
 simp only[bdQ,tK.total,KP.eval] at paid ⊢
 norm_num
 rcases d with d|d<;>linarith only[hm,hu,hy,he,hc,hn,hb,d,paid,e]
