import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import Mathlib.Tactic.IntervalCases
set_option linter.all false

set_option Elab.async false

local notation:max "Q0" h:max t:max => ((by clear * - h;omega):t)
local notation:max "Q1" h:max g:max t:max => ((by clear * - h g;omega):t)
local notation:max "Q2" h:max g:max i:max u:max => (by clear * - h g i u;omega)
local notation:max "Q3" h:max => (by clear * - h;omega)
local notation:max "Q4" h:max g:max => (by clear * - h g;omega)
local notation:max "Q5" h:max g:max i:max u:max v:max w:max => (by clear * - h g i u v w;omega)
local notation:max "Q6" h:max g:max i:max => (by clear * - h g i;omega)
local notation:max "Q7" h:max g:max i:max u:max v:max => (by clear * - h g i u v;omega)
set_option Elab.async false
set_option linter.all false
section _Merged_AlphaCut683
section
section
set_option maxHeartbeats 420000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
private lemma mLe {D u:ℤ}
  (r:0<=a) (kO:a<=4*d+3*y+i) (A:0<=i/\i<=e/\e<=1)
  (J:0<=y/\y<=1) (o:0<=b/\b<=i) (lI:b=1->a=0->0< D)
  (jS:m-4*g<=a-y-i\/3*(m-4*g)<=4*d+2-2*e)
  (I:1<=m) (G:0<=g) (l:0<=zd) (v:(g-zd)%4=0) (t:0<=D)
  (z:4*d+2*y+4*g<3*m) (Y:0<=u\/2*m+i-a-1<=4*u)
  (f:(m+D-2*i+2*a)%4=0) (h:(m+2*g+2*d+y+i-a-2*u)%8=0)
  (p:i=1->y=(if 0< g then 1 else 0))
  (c:4*d+y+2*g+4*a-4*(a%2)-13*b+5*zd+12*D+8*u<8):False:=by
 have k: -i<=d:=Q2 r kO J A
 have q:a%2<=a:=Q3 r
 have E:0<=u:=by
  clear*-c Y I kO A J o t G l
  by_cases K:i=0<;>omega
 have s:(D+y+i-a)%2=0:=Q4 f h
 by_cases K:i=0
 ·have C:0<=d/\d<=1/\a<=1/\g<=1/\D=0/\u=0:=by
   clear*-K k t E G l v J r q o c
   omega
  obtain⟨N,w,M,X,rfl,rfl⟩:=C
  clear*-N w r M G X J K jS f h z A I c l v o kO
  interval_cases g<;>interval_cases a<;>by_cases yy:y=0<;>omega
 have n:i=1:=Q4 K A
 have S:e=1:=Q4 n A
 by_cases x:g=0
 ·have O:y=0:=by simpa [x] using p n
  have U:m+1<=a:=Q5 x O jS z n S
  have C:1<=d/\d<=2/\a<=5/\D<=1/\u<=2:=by
   clear*-x O U z I n o t E r kO c l
   omega
  obtain⟨N,w,M,V,Z⟩:=C
  clear*-N w r M I U t V E Z f h n x O z c o l
  interval_cases d<;>interval_cases D<;>by_cases u0:u=0<;>omega
 have H:0< g:=Q4 G x
 have P:y=1:=by simpa [H] using p n
 have j:7<=2*g+5*zd:=Q6 H l v
 have Q:D<=1:=by clear*-c j P k n q o E;omega
 have B:g=1\/g=4\/14<=2*g+5*zd:=by
  clear*-H l v
  by_cases z0:zd=0<;>by_cases z1:zd=1<;>omega
 have C:d<=1/\(a=0\/a=1\/a=2)/\(g=1\/g=4)/\u=0:=by
  clear*-c H l v j B Q t E r q o s n P lI kO k
  by_cases d0:d<0<;>by_cases D0:D=0<;>by_cases L:a=0<;>omega
 obtain⟨w,R,T,F⟩:=C
 clear*-w R T F k n P S jS z Q t f h c o kO l v lI
 rcases R with L|L|L<;>rcases T with W|W<;>omega
private lemma mLf {z t D u:ℤ}
  (o:0<=a) (e:0<=D) (q:4*ξ<=D) (l:0<=u)
  (f:0<=i/\i<=1) (j:0<=y/\y<=1) (h:0<=b/\b<=i)
  (r:b=1->a=0->0< D)
  (p:D<=16*z-6*a+4*ξ+4*u+6*i-2)
  (kO:7*i+4+4*D-3*y<=16*t+7*a)
  (s:i=1->y=0->4*z-2*a+2*i+ξ+u<=t)
  (d:16*z+2*a-4*(a%2)+8*t+2*D+12*u+2*((D+y+i+a)%2)+2*i-y-13*b<8*(ξ%2)):False:=by
 have c:16*z+2*a-4*(a%2)+8*t+2*D+12*u+2*i-y-13*b<=7:=by
  clear*-d;omega
 have m:6*a+2<=16*z+4*u+6*i:=Q4 p q
 have k:9*a+8*D+16*u<=46:=by
  have g:9*a+8*D+16*u<=6+8*(a%2)+i+5*y+26*b:=by
   clear*-c m kO
   omega
  clear*-g f j h;omega
 have n:a<=5:=Q6 k e l
 have w:0<=z:=Q7 k e o m f
 have v:z<=1:=by
  have g:32*z<=10+3*a+8*(a%2)-8*D-24*u-11*i+5*y+26*b:=by
   clear*-c kO
   omega
  clear*-g f j h n e l;omega
 interval_cases z<;>interval_cases a<;>grind (liaSteps:=900) -ring
private lemma mLg {D u t:ℤ}
  (A:0<=a) (kO:a<=4*d+3*y+i) (C:0<=i/\i<=1)
  (n:0<=y/\y<=1) (p:0<=b/\b<=i) (lI:b=1->a=0->0< D)
  (E:2<=m) (k:0<=zd) (w:(g-zd)%4=0)
  (q:0<=D) (I:0<=t) (J:0<=u)
  (B:2*d+y+2*g<2*m) (h:4*ξ=D-t)
  (c:(5*m+2*i-2*a+t+4*D-4*u)%16=0)
  (f:i=1->y=(if 0< g then 1 else 0)) (v:0<=g)
  (e:3*m-2*g-y+4*a-4*(a%2)-13*b+5*zd+t+4*D+8*u+2*((m-y+i+a)%2)<8*(ξ%2)):False:=by
 let z:=(m+D+2*i-2*a+8*a-8*i-4*ξ-4*u)/16
 let s:=(m-g+zd-2*a+2*i+D)/4
 have l:m=16*z-6*a+6*i+4*ξ+4*u-D:=by
  unfold z
  clear*-c h
  omega
 have j:m-g+zd=4*s+2*a-2*i-D:=by
  unfold s
  clear*-c h w
  omega
 have H:(m-y+i+a)%2=(D+y+i+a)%2:=Q4 c h
 rw[H] at e
 refine mLf (z:=z) (t:=s) (ξ:=ξ) (u:=u) A q (Q4 I h) J C n p lI ?_ ?_ ?_ ?_
 ·clear*-E l;omega
 ·have r:d+1<=m-g:=Q4 B n
  clear*-r j kO k;omega
 ·intro G K
  have o:=f G
  have x:g=0:=by clear*-v o K;split at o<;>omega
  clear*-j k x l;omega
 ·clear*-e l j h k;omega
private lemma mLi {x r n D u h q':ℤ}
  (t:0<=a) (k:0<=zd) (f:0<=D) (l:0<=u) (g:0<=h)
  (d:0<=i/\i<=1) (j:0<=y/\y<=1) (e:0<=b/\b<=i)
  (w:b=1->a=0->0< D)
  (p:D<=4*x+2*a-2*i)
  (B:4*x+8*a-8*i<=16*r+D+4*u)
  (kO:13*a+4*zd+4*h+y<=8*n+13*i+8*u)
  (z:b=1->a=1->x=0->0<=4*r-2*a+i+u)
  (E:D<=u\/2*(4*x+2*a-2*i-D)+4*D+i<=a+4*u+1)
  (cap:2*n-zd-(2*h+y)-3*a+4*i+2*u<=0 ∨
      2*n-(2*h+y)-5*a+5*i+3*u+4*r<=0 ∨
      (2*n+4*q'-(2*h+y)-5*a+5*i+3*u-4*x<=0 ∧
      0<=4*n+8*q'-(2*h+y)-10*a+10*i+4*u-8*x+2*D/\0<=4*q'+zd))
  (o:16*r+8*x+4*n-4*a+8*i+4*h+y-4*(a%2)-13*b+3*zd+16*u<8*(n%2)):False:=by
 have c:32*r+16*x+5*a+3*i+12*h+3*y-8*(a%2)-26*b+10*zd+24*u<=14:=by
  clear*-o kO
  omega
 have rw:6*a-6*i-4*u<=16*r:=Q4 B p
 have m:32*r-3*a+11*i+4*D+12*h+3*y-8*(a%2)-26*b+10*zd+24*u<=14:=by
  clear*-c p;omega
 have q:9*a+4*D+12*h+3*y+10*zd+16*u<=49:=by
  clear*-m rw e d;omega
 have s:a<=5:=Q5 q k f g j l
 have A:0<=r:=by
  clear*-t k f g j l d e q rw m w
  by_cases v:b=0<;>by_cases C:a=0<;>omega
 have H:r<=1:=by clear*-s k f g j l d e m;omega
 have J: -2<=x:=Q2 p s f d
 have I:x<=2:=by clear*-c A d j e k g l t;omega
 clear rw m q
 interval_cases r<;>interval_cases x <;>
  first | grind (liaSteps:=1200) -ring |
   by_cases G:i=0<;>by_cases v:b=0<;>grind (liaSteps:=1800) -ring
private lemma mLh
  (S:0<=a) (kO:a<=4*d+3*y+i) (I:0<=i/\i<=1)
  (V:0<=y/\y<=1) (G:0<=b/\b<=i)
  (lI:b=1->a=0->m+1<=k+2*i)
  (U:0<=m) (W:0<=zd) (O:0<=g) (P:(g-zd)%4=0)
  (Y:m<=k+2*i) (tp:0<=T+k+3*i)
  (sh:2*m<=2*d+y+2*g) (F:l<=2*i) (J:l%2=y)
  (M:(k+2*a)%4=0) (q:(R-T)%4=0)
  (ro:m-2*i-2*a<=4*R)
  (ye:4*ψ=2*d+y+2*g-l-2*a-4*R)
  (B:b=1->a=1->k= -2->0<=R)
  (N: -m-i<=T ∨ -2*m-a-3*i-1<=4*T)
  (c:l+2*d+y<=2*Z) (cap:0< Z->Z<=max (-(zd+R)) (-(g+T)))
  (o:10*k-3*l+6*a+2*d-4*(a%2)+36*i-13*b+5*zd+8*T+4*R<8*(ψ%2)):False:=by
 obtain⟨D,w⟩:∃D:ℤ,k=m+D-2*i:=⟨k+2*i-m,Q6 k m i⟩
 obtain⟨x,s⟩:∃x:ℤ,k=4*x+2*a-4*i:=by
  refine⟨(k-2*a+4*i)/4, ?_⟩
  clear*-M;omega
 obtain⟨u,j⟩:∃u:ℤ,T=u-4*x-2*a+i:=⟨T+4*x+2*a-i,Q2 T x a i⟩
 obtain⟨r,f⟩:∃r:ℤ,R=4*r-2*a+i+u:=by
  refine⟨(R+2*a-i-u)/4, ?_⟩
  clear*-q j;omega
 obtain⟨h,e⟩:∃h:ℤ,l=2*i-(2*h+y):=by
  refine⟨(2*i-l-y)/2, ?_⟩
  clear*-J;omega
 obtain⟨q',H⟩:∃q':ℤ,g=4*q'+zd:=by
  refine⟨(g-zd)/4, ?_⟩
  clear*-P;omega
 let n:=ψ-2*q'+4*r
 have pe:ψ%2=n%2:=by unfold n;clear*-ψ r q';omega
 have p:2*d=4*n-y-2*zd-(2*h+y)-6*a+6*i+4*u:=by
  unfold n
  clear*-ye H f e
  omega
 have A:m=4*x+2*a-2*i-D:=Q4 w s
 have K:0<=D:=Q4 Y w
 have u0:0<=u:=Q6 j s tp
 have Q:0<=h:=Q6 F J e
 refine mLi (x:=x) (r:=r) (n:=n) (q':=q') S W K u0 Q I V G ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·intro v L
  have:=lI v L
  clear*-this w;omega
 ·clear*-U A;omega
 ·clear*-A f ro;omega
 ·clear*-p kO;omega
 ·intro v E x0
  have X:k= -2:=Q5 s G I v E x0
  rw[← f];exact B v E X
 ·clear*-N w j s;omega
 ·by_cases t:0< Z
  ·rcases le_max_iff.mp (cap t) with z|C
   ·right;left
    clear*-c z e p f;omega
   ·right;right
    clear*-c C e p j H O A sh;omega
  ·left;clear*-t c e p;omega
 ·rw[pe] at o
  clear*-o s j e f p
  omega
lemma uDIX (p:Rows) (Y:0<=g) (gg:g=G) (yy:y=j)
  (V:0<=b/\b<=i) (q:e=1->y=(if 0<g then 1 else 0))
  (wc:l<=2*Z-o) (wb:l%2=y) (z0:0<=Z)
  (lI:b=1->a=0->m+1<=k+2*i)
  (wg:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (wh:H<=Ex) (site:e=1->i=0->0< a->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -π₀-1+e<=4*R)
  (wa:b=1->a=1->k= -2->0<=R)
  (s:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (x:(k+2*a)%4=0) (r:(R-T)%4=0) (F:(g-zd)%4=0)
  (xe:4*ξ=k+4*H-2*a-4*R) (ye:4*ψ=o+2*g-l-2*a-4*R)
  (lc:T-ψ%2<=v) (lv:T+ξ-ξ%2-ψ<=v):
  0<=10*k-3*l+6*a+2*d-4*(a%2)+36*i-13*b+5*zd+8*v+4*R:=by
 subst G j
 have ha:=p.leading
 have P:=p.middle
 have hf:=p.factor
 have L:=p.second_factor
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have w:=p.wronskian
 have hz:=p.denominator
 have pl:=p.polar_lower
 have hy:0<=y/\y<=1:=by have:=p.source;clear*-this;omega
 have S:0<=i/\i<=e/\e<=1:=by have:=p.site;clear*-this;omega
 have K:0<=i/\i<=1:=Q3 S
 have B:a<=4*d+3*y+i:=Q6 hf L P
 have km:m<=k+2*i:=Q3 kd
 have nd (ii:i=1):y=(if 0< g then 1 else 0):=q (Q4 ii S)
 have I:θ=2*d+y+2*g:=Q4 L w
 have ft: -m-i<=T ∨ -2*m-a-3*i-1<=4*T:=by
  have:=p.GW
  have hq:=p.quartic
  clear*-this hq hm S P
  omega
 by_contra! J
 by_cases f:2*m<=θ
 ·have sh:2*m<=2*d+y+2*g:=Q4 f I
  have U:l<=2*i:=Q4 f hl
  have wd:m-2*i-2*a<=4*R:=Q6 hm f pl
  have wf:4*ψ=2*d+y+2*g-l-2*a-4*R:=Q4 ye L
  have N:l+2*d+y<=2*Z:=Q4 wc L
  apply mLh ha B K hy V lI hm hz Y F km tp sh U wb x r wd wf wa ft N
   (fun z=> (p.second_companion z).1)
  clear*-J lc
  omega
 have U:l<=2*m-θ+2*i:=Q4 hl f
 have v0:12*k-l+6*a+2*d-4*(a%2)+36*i-13*b+5*zd+8*T+8*H-2*θ+4*R<8*(ξ%2):=by
  clear*-J lv xe ye w
  omega
 obtain⟨D,C⟩:∃D:ℤ,k=m+D-2*i:=⟨k+2*i-m,Q6 k m i⟩
 have D0:0<=D:=Q4 km C
 have bt:b=1->a=0->0< D:=by
  intro b1 a0
  have:=lI b1 a0
  clear*-this C;omega
 by_cases n:θ-m<(m+1)/2
 ·have E:=p.polar n
  have hq:=p.second_wronskian
  have W:m-4*g<=a-y-i\/3*(m-4*g)<=4*d+2-2*e:=by
   clear*-hq s E w L
   by_cases M:0<θ-(m+1)/2-a-e+i
   ·right
    have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)<=θ-(m+1)/2-a-e+i+1:=by
     clear*-M;omega
    omega
   ·left
    have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=Q3 M
    rw[c] at s
    omega
  obtain⟨u,A⟩:∃u:ℤ,T=u-m-i:=⟨T+m+i,Q6 T m i⟩
  have m1:1<=m:=Q4 n hu
  have he:4*d+2*y+4*g<3*m:=Q4 n I
  have pc:0<=u\/2*m+i-a-1<=4*u:=Q4 ft A
  have ev:(m+D-2*i+2*a)%4=0:=by rw[← C];exact x
  have X:(m+2*g+2*d+y+i-a-2*u)%8=0:=by
   clear*-r A E I;omega
  apply mLe ha B S hy V bt W m1 Y hz F D0 he pc ev X nd
  clear*-v0 U C A E I hn
  omega
 ·obtain⟨u,A⟩:∃u:ℤ,T=u-k-3*i:=⟨T+k+3*i,Q6 T k i⟩
  obtain⟨t,O⟩:∃t:ℤ,4*R=m-2*i-2*a+t:=⟨4*R-m+2*i+2*a,Q2 R m i a⟩
  have u0:0<=u:=Q4 tp A
  have t0:0<=t:=Q6 n pl O
  have m2:2<=m:=Q4 n f
  have he:2*d+y+2*g<2*m:=Q4 f I
  have we:4*(ξ-H)=D-t:=Q6 xe C O
  have X:(5*m+2*i-2*a+t+4*D-4*u)%16=0:=Q2 r O A C
  have le:2*((m-y+i+a)%2)<=2*m-θ+2*i-l:=by
   have P:(2*m-θ+2*i-l)%4=2*((m-y+i+a)%2):=by
    clear*-ye w I;omega
   clear*-P U
   omega
  have vl:ξ%2-H<=(ξ-H)%2:=by clear*-hn;by_cases h0:H=0<;>omega
  apply mLg ha B K hy V bt m2 hz F D0 t0 u0 he we X nd Y
  clear*-v0 le vl O A C I
  omega
end ProximityPrize.SubmissionBinaryLower.ubQ.O5
end
end
end _Merged_AlphaCut683
section _Merged_AlphaCut682
section
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
variable {r s D u:ℤ}
end
section
variable {r s D u:ℤ}
lemma lW6 (p:0<=a) (kO:a<=4*d+3*y+i) (m:0<=i/\i<=e/\e<=1)
  (n:0<=y/\y<=1) (q:0<=b/\b<=i) (lI:b=1->a=0->0< D)
  (jS:r<=a-y-i\/3*r<=4*d+2-2*e)
  (B:0<=s/\s<=3) (du:0<=D/\0<=u) (l:(r+D-2*i+2*a)%4=0)
  (f:(6*s+r+2*d+y+i-a-2*u)%8=0)
  (R:a+e-i< r+4*s->(a+e-i-r)%2=0)
  (t:e=1->y=0->s=0/\0< r)
  (left:4*d+y-2*r+2*a-3*(a%2)+2*i-b+3*D+5*u<3*s)
  (right:4*d+y-2*r+2*a-3*(a%2)+2*i-b+3*D+5*u<3*(4-s)):
  False:=by
 have M:(r-a+y+i)%2=0:= Q3 f
 let k:ℤ:= (a-y-i-r)/2
 have j:r=a-y-i-2*k:= by unfold k;clear*-M;omega
 have J:(d-s-u-k)%4=0:= Q4 f j
 have I:(a+y-i+2*k-D)%4=0:= Q4 l j
 have A:4*d+3*y+4*i-b-3*(a%2)+3*D+5*u+4*k<3*s:= Q4 left j
 have w:4*d+3*y+4*i-b-3*(a%2)+3*D+5*u+4*k<3*(4-s):= Q4 right j
 clear left right l f t
 by_cases g:0<=k
 ·rcases(Q0 J (s+u+k<=d\/d<=s+u+k-4)) with h|h
  ·have O:y=0/\i=0/\D=0/\k=0/\a%2=1:=by
    clear*-h A q du m n B g;omega
   clear*-O I;omega
  ·have P:d<0:=by
    by_contra! N
    have T:d=0/\y=0/\i=0/\a%2=1:=by clear*-N w h g q du m n;omega
    clear*-T p kO;omega
   have G:y=1/\i=1/\d= -1/\a=0:=Q7 P p kO m n
   have C:b=1/\D=0:=Q5 w h G g q du
   have Q:=lI C.1 G.2.2.2
   exact(ne_of_gt Q) C.2
 have c:3*r<=4*d+2-2*e:=Q6 j g jS
 have L:a%2<=a:=Q3 p
 have o:3*(a-a%2)+i-b+2*e+3*D+5*u-2*k-2<3*s ∧
   3*(a-a%2)+i-b+2*e+3*D+5*u-2*k-2<3*(4-s):=by
  clear*-j c A w;omega
 have x:1<=s/\a<=1/\D<=1/\u<=1∧-3<=k:=Q5 o L m q g du
 have S:=R (Q7 j x g n m)
 have H:e=y:=Q2 S j m n
 have K:a%2=a:=Q4 x p
 rw[K] at A w
 have E:3*a-y-3*i-6*k-2<=4*d:=Q6 j H c
 have z:0<=d:=Q7 E p g n m
 have v:d=s+u+k\/s+u+k+4<=d:=Q7 J x z B g
 clear*-v E p g n m H x B du I A w q
 by_cases W:y=0<;>by_cases V:i=0<;>by_cases U:a=0<;>omega
end
lemma hRG (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (X:0<=b/\b<=i) (n:e=1->y=(if 0<g then 1 else 0))
  (Y:l<=2*Z-o) (wh:l%2=y) (z0:0<=Z)
  (lI:b=1->a=0->m+1<=k+2*i)
  (wf:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (wg:H<=Ex) (site:e=1->i=0->0< a->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -π₀-1+e<=4*R)
  (wb:b=1->a=1->k= -2->0<=R)
  (N:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (w:(k+2*a)%4=0) (M:(R-T)%4=0) (go:(g-zd)%2=0)
  (pay:g-zd-(g-zd)%4<=v):
  0<=3*k-l-3*Z+2*a+2*d-3*(a%2)+13*i-b+6*zd+3*v:=by
 subst G j
 have O:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have K:=p.leading
 have hh:=p.middle
 have L:0<=y/\y<=1:=by have:=p.source;omega
 have E:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have I:=p.second_factor
 have hf:=p.factor
 have x:=p.wronskian
 have wa (f:θ-m<(m+1)/2):
   θ-m-i-a=2*R/\(y+m+i-a<=4*g\/m+e+(m+1)/2-2*d-1<=6*g):=by
  have wc:=p.polar f
  refine⟨wc, ?_⟩
  have hq:=p.second_wronskian
  clear*-hq N wc x I
  by_cases B:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)<=θ-(m+1)/2-a-e+i+1:=by
    clear*-B;omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=Q3 B
   rw[c] at N
   omega
 have we:a+h=4*d+3*y:=Q4 hf I
 have t:a<=4*d+3*y+i:=Q4 we hh
 have dd: -2*i<=2*d:=Q2 t K E L
 have kk:m-2*i<=k:=Q3 kd
 have pl:=p.polar_lower
 have rl: -m-2*i-2*a<=4*R:=Q6 pl hu O
 have J:0<=k+2*i-m:=Q3 kk
 have hz:=p.denominator
 have hr:0<=v+2*zd/\g-2<=v+2*zd/\g-g%4<=v+2*zd/\g+g%4-4<=v+2*zd:=by
  clear*-g0 go pay hz
  by_cases q:g%4=3<;>omega
 have U:a%2<=a:=Q3 K
 have A: -i<=o:=Q7 t L I E K
 by_contra! V
 have W:3*k-5*Z+4*d+y+2*a-3*(a%2)+12*i<0:=by
  clear*-V hr hz Y I X;omega
 have F (mm:m=0): -a-3*i-1+e<=4*R:=by
  have q:=p.quartic
  clear*-ro q mm E hh K;omega
 have P (sl:Z≤ -R) (zm:Z<=m+i\/4*Z<=2*m+a+3*i+1-y):False:=by
  have C:m<=8/\k+2*i<=10/\o<=8/\a<=18:=by
   clear*-W sl rl J O E X A K t I L U zm;omega
  clear*-C W sl zm rl kd O E X A K t I L U w wb lI F
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0 <;>
   grind (liaSteps:=2600) -ring
 have B:0< Z:=by
  by_contra! zz
  clear*-W J O E X A U zz dd lI w t L K;by_cases it:i=0<;>by_cases ao:a=0<;>omega
 have hp:=p.quartic
 have ft:=p.GW
 obtain⟨h1,h2⟩:=p.second_companion B
 have h4:4*Z<=π₀+1-y:=Q2 h2 ft hz L
 have cc:π₀<=2*m+a+3*i\/π₀=4*m+4*i-e:=Q6 hp O hh
 have S:=p.parity37
 have right:Z+g≤ -T:=by
  rcases le_max_iff.mp h1 with h|h
  ·exfalso
   apply P (Q4 h hz)
   clear*-h4 cc L E;omega
  ·clear*-h;omega
 rcases cc with aa|mm
 ·have t1: -2*m-a-3*i-1<=4*T:=Q4 aa ft
  have r1: -2*m-a-3*i-1+e<=4*R:=Q4 aa ro
  have C:g=0/\m<=7/\a<=5/\d<=1:=by
   clear*-t1 right g0 W K t L E O I kd dd J hu x
   by_cases it:i=0<;>by_cases ao:a=0<;>omega
  clear*-C t1 r1 right W K t L E O I kd J B M w rl hu x n
  obtain⟨rfl,mc,ac,dc⟩:=C
  norm_num at n
  interval_cases a<;>by_cases it:i=0<;>first | omega | (interval_cases m<;>omega)
 ·have tl: -m-i<=T:=Q6 mm ft E
  have hg:Z+g<=m+i:=Q4 right tl
  by_cases f:θ-m<(m+1)/2
  ·obtain⟨pp,wd⟩:=wa f
   have m0:0< m:=Q4 hu f
   let r:=m-4*g
   let s:=g%4
   let D:=k+2*i-m
   let u:=T+m+i
   have bt:b=1->a=0->0< D:=by
    intro h q
    have h1:=lI h q
    unfold D;clear*-h1;omega
   have cu:r<=a-y-i\/3*r<=4*d+2-2*e:=by unfold r;clear*-wd;omega
   have se:0<=s/\s<=3:=by unfold s;clear*-g;omega
   have du:0<=D/\0<=u:=by unfold D u;clear*-J tl;omega
   have ev:(r+D-2*i+2*a)%4=0:=by unfold r D;clear*-w;omega
   have fl:(6*s+r+2*d+y+i-a-2*u)%8=0:=by
    unfold s r u;clear*-pp M I x;omega
   have pm:a+e-i< r+4*s->(a+e-i-r)%2=0:=by
    have sg:4*s<=4*g:=by unfold s;clear*-g0;omega
    intro lt
    have h:=S m0 (by unfold r at lt;clear*-sg lt;omega)
    unfold r;clear*-h;omega
   have nd:e=1->y=0->s=0/\0< r:=by
    intro ee yy
    have z:g=0:=by have:=n ee;clear*-this yy g0;split at this<;>omega
    unfold r s;clear*-z m0;omega
   apply lW6 K t E L X bt cu se du ev fl pm nd
   ·unfold r s D u;clear*-V hr right pp I x hz go Y;omega
   ·unfold r s D u;clear*-V hr right pp I x hz go Y;omega
  ·have r0:(m+1)/2-i<=a+2*R:=Q4 pl f
   have C:m<=16/\k+2*i<=18/\a<=8/\g<=6:=by
    clear*-hg J O X E K L I x f r0 W g0 B
    by_cases it:i=0<;>by_cases aa:a=0<;>omega
   clear*-C hg right tl O X E K L I x f r0 W g0 B M w wb lI t kd rl
   by_cases it:i=0<;>by_cases yt:y=0<;>by_cases aa:a=0 <;>
    grind (liaSteps:=11000) -ring
end ProximityPrize.SubmissionBinaryLower.ubQ.O5
end
section
set_option maxHeartbeats 450000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
end ProximityPrize.SubmissionBinaryLower.ubQ.O5
end
end
end _Merged_AlphaCut682
section _Merged_AlphaCut684
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma iYx (p:Rows) (bs:0<=b/\b<=i)
  (P:0<=g) (gg:g=G) (yy:y=j)
  (r:e=1->y=(if 0< g then 1 else 0)/\j=(if 0< G then 1 else 0))
  (wb:l<=2*Z-o) (wa:l%2=y) (z0:0<=Z)
  (lI:b=1->a=0->m+1<=k+2*i)
  (L:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (f:(k+2*a)%4=0):
  0<=18*k-24*Z+4*a+6*d+o-a%2+57*i:=by
 subst G j
 have H:=p.plane
 have M:=p.plane_upper
 have S:=p.determinant
 have hl:=p.OU
 have x:=p.leading
 have W:=p.middle
 have B:0<=y/\y<=1:=by have:=p.source;omega
 have A:0<=i/\i<=1:=by have:=p.site;omega
 have t:=p.second_factor
 have hf:=p.factor
 have w:=p.wronskian
 have U:2*m<=2*k+4*i:=Q3 S
 have I (n:θ-m<(m+1)/2):
   θ-m-i-a=2*R/\(y+m+i-a<=4*g\/m+i+(m+1)/2-2*d-1<=6*g):=by
  have K:=p.polar n
  refine⟨K, ?_⟩
  have hq:=p.second_wronskian
  have C:=p.leading_odd
  clear*-hq C K w t
  by_cases q:0<θ-(m+1)/2-a
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a)+1)/2)<=θ-(m+1)/2-a+1:=by
    clear*-q;omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a)+1)/2=0:=Q3 q
   rw[c] at C
   omega
 have D:a+h=4*d+3*y:=Q4 hf t
 have s:a<=4*d+3*y+i:=Q4 D W
 have dd: -2*i<=2*d:=Q2 s x A B
 have E:m-2*i<=k:=Q3 S
 have pl:=p.polar_lower
 have rl: -m-2*i-2*a<=4*R:=Q6 pl M H
 have split (z:0<Z):
   4*(Z-i)<=a-i+1-y\/(Z-i<=m/\(Z ≤ -R\/Z-i<=m-g)) ∨
   4*(Z-i)<=2*m+a-h-2*i+1-y:=by
  have hp:=p.quartic
  have X:=p.denominator
  have hs:=p.site
  have ft:=p.GW
  obtain⟨u,v⟩:=p.second_companion z
  have z4:4*Z<=π₀+1-y:=by omega
  have O:π₀=a+3*i\/π₀=4*m+4*i-e\/π₀=2*m+a+2*i-h:=by omega
  rcases O with V|V|V
  ·left;omega
  ·have ht: -m-i<=T:=by omega
   right;left;omega
  ·right;right;omega
 by_cases q:0< Z
 ·rcases split q with F|⟨X,hr|Q⟩|O
  ·clear*-F H E s x B A f L D t
   grind (splits:=15) -ring
  ·clear*-X hr H E s x B A f rl M t
   grind (splits:=15) -ring
  ·by_cases n:θ-m<(m+1)/2
   ·obtain⟨Y,u|u⟩:=I n
    ·clear*-Q Y u E M w t x P A B f
     grind (splits:=15) -ring
    ·clear*-Q Y u E M w t x P A B f
     grind (splits:=15) -ring
   ·have ni:i=1->y=1->0< g:=by
     intro i1 y1
     have e1:e=1:=by have:=p.site;omega
     have J:=(r e1).1
     split at J<;>omega
    clear*-Q n E w t s x A B P f H q ni S
    grind (splits:=25) -ring
  ·clear*-O H E D W s x B A f t
   have N:2*Z<=m+2*d+y-h+i:=by omega
   have U:0<=6*k+13*i+y-a%2:=by
    by_cases h:k+2*i=0<;>omega
   omega
 ·clear*-q H E x dd A f t B;omega
set_option maxHeartbeats 3200000 in
lemma lum (p:Rows) (M:0<=g) (W:g=G) (yy:y=j)
  (c:0<=18*k-24*Z+4*a+6*d+o-a%2+57*i)
  (b:(k+2*a)%4=0) (Ex:ℤ) (U:0<=Ex)
  (site:e=1->i=0->0< a->1<=Ex):
  0<=45*k-60*Z+12*a+20*d-6*(a%2)+144*i+4*Ex:=by
 by_contra! B
 have P:=p.site
 have Y:=p.middle
 have s:=p.second_factor
 have hy:=p.source
 have N:=p.factor
 have X:=p.leading
 have h:45*k-60*Z+12*a+20*d-6*(a%2)+144*i+4*Ex ≤ -4:=by
  clear*-b B
  omega
 have q:a=1/\y=1/\i=0/\e=0/\0<=d/\12*Z=9*k+2+4*d:=by
  have r:4*a+3*i-7*(a%2)+8*Ex-5*y ≤ -8:=Q2 c h s yy
  have f:a=1/\y=1/\i=0/\Ex=0:=by
   clear*-r P hy U X
   by_cases a0:a=0<;>omega
  have S:e=0:=Q6 site P f
  clear*-h c f S s yy b N Y
  omega
 obtain⟨f,J,t,L,C,K⟩:=q
 have D:=p.plane
 have E:m<=k:=by have:=p.determinant;clear*-this t;omega
 have H:2<=k:=Q2 b E D f
 have z:0<Z:=Q6 K H C
 have I:=p.polar
 have l:=p.polar_lower
 have hu:=p.plane_upper
 have pc:=p.parity37
 have hz:=p.denominator
 have V:=p.GW
 have F:=p.quartic
 have O:=p.wronskian
 obtain⟨u,_⟩:=p.second_companion z
 have x: -m-2<=4*R:=Q7 hu l f t D
 have A: -m<=T:=by clear*-F D t L f N s yy J C V;omega
 have Q:Z+g<=m:=by clear*-u A x hz W K H E C;omega
 have w:m%2=1:=by
  have ps:0< m:=Q6 Q M z
  clear*-ps f pc t L
  by_cases v:1< m<;>omega
 have n:θ-m<(m+1)/2:=by
  clear*-O s yy J Q E K H w b f M
  omega
 clear*-n I w O s yy J t f
 omega
set_option maxHeartbeats 1300000 in
lemma l6z (p:Rows) (Y:0<=g) (L:g=G) (yy:y=j)
  (x:e=1->y=(if 0< g then 1 else 0))
  (c:0<=18*k-24*Z+4*a+6*d+o-a%2+57*i)
  (b:(k+2*a)%4=0)
  (r:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q):
  0<=45*k-60*Z+12*a+20*d-6*(a%2)+144*i:=by
 by_contra! s
 have K:e=1:=by
  by_contra w
  have N:=lum p Y L yy c b 0 le_rfl (by intro W;exact False.elim (w W))
  clear*-s N;omega
 have sy:=p.site
 have hh:=p.middle
 have v:=p.second_factor
 have hy:=p.source
 have S:=p.factor
 have ha:=p.leading
 have h:45*k-60*Z+12*a+20*d-6*(a%2)+144*i ≤ -4:=Q4 b s
 have t:4*a+3*i-7*(a%2)-5*y ≤ -8:=Q2 c h v yy
 have f:a=1/\y=1/\i=0:=by
  clear*-t sy hy ha
  by_cases aa:a=0<;>omega
 have q:0<=d/\12*Z=9*k+2+4*d:=by
  clear*-h c f v yy b S hh
  omega
 obtain⟨f,D,B⟩:=f
 obtain⟨A,E⟩:=q
 have M:=p.plane
 have C:m<=k:=by have:=p.determinant;clear*-this B;omega
 have O:2<=k:=Q2 b C M f
 have z:0<Z:=Q6 E O A
 have l:=p.polar_lower
 have hu:=p.plane_upper
 have hz:=p.denominator
 have X:=p.GW
 have hp:=p.quartic
 have U:=p.wronskian
 obtain⟨u,_⟩:=p.second_companion z
 have I: -m-2<=4*R:=Q7 hu l f B M
 have J: -m<=T:=by clear*-hp M B K f S v yy D A X;omega
 have V:Z+g<=m:=by clear*-u J I hz L E O C A;omega
 have F:0<g:=by have H:=x K;clear*-H D;split at H<;>omega
 have n:θ-m<(m+1)/2:=by
  clear*-U v yy D V C E O b f F
  omega
 have P:=p.polar n
 have hq:=p.second_wronskian
 have hg:m<=4*g\/m+(m+1)/2-2*d<=6*g:=by
  clear*-r U P hq f yy L v D B K
  by_cases wa:0<θ-(m+1)/2-a-e+i<;>omega
 clear*-hg V C E A
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.O5
end
end _Merged_AlphaCut684
section _Merged_AlphaCut681
section
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma mln (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (bs:0<=b/\b<=i) (n:e=1->y=(if 0<g then 1 else 0))
  (wc:l<=2*Z-o) (wb:l%2=y) (z0:0<=Z)
  (lI:b=1->a=0->m+1<=k+2*i)
  (O:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (W:H<=Ex) (site:e=1->i=0->0< a->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -π₀-1+e<=4*R)
  (wa:b=1->a=1->k= -2->0<=R)
  (z:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (A:(k+2*a)%4=0) (B:(R-T)%4=0) (go:(g-zd)%4=0)
  (c:(k+4*H-2*a-4*R)%8=0) (N:(o+2*g-l-2*a-4*R)%8=0)
  (r:0< Z->l=2*Z-o):
  0<=9*k-12*Z+2*a+4*d+28*i:=by
 subst G j
 have s:=p.leading
 have E:=p.middle
 have D:=p.factor
 have J:=p.second_factor
 have I:=p.plane
 have hu:=p.plane_upper
 have L:=p.determinant
 have X:=p.OU
 have w:=p.wronskian
 have F:=p.second_wronskian
 have K:=p.denominator
 have Y:=p.quartic
 have C:=p.GW
 have pl:=p.polar_lower
 have po:=p.polar
 have S:=p.leading_odd
 have M:=p.second_companion
 have pe:=p.parity37
 have t:0<=y/\y<=1:=by have:=p.source;omega
 have v:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have q:a+h=4*d+3*y:=Q4 D J
 have f:a<=4*d+3*y+i:=Q4 q E
 have U: -i<=d:=Q2 f s v t
 have kk:m-2*i<=k:=Q3 L
 have P:a%2<=a:=Q3 s
 have u:a%2<=d+y+i:=Q2 f s v t
 have rl: -m-2*i-2*a<=4*R:=Q6 pl hu I
 have V:0< Z->4*Z<=π₀+1-y:=by
  intro x
  have:=(M x).2
  clear*-this C K t;omega
 clear*-v t s E I L X K J D w F po S C M Y c r q f U kk P V
 grind (liaSteps:=48000) (splits:=65) -ring
end ProximityPrize.SubmissionBinaryLower.ubQ.O5
end
section
set_option maxHeartbeats 750000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma hRF (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (bs:0<=b/\b<=i) (c:e=1->y=(if 0<g then 1 else 0))
  (wn:l<=2*Z-o) (P:l%2=y) (z0:0<=Z)
  (lI:b=1->a=0->m+1<=k+2*i)
  (we:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (wj:H<=Ex) (site:e=1->i=0->0< a->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -π₀-1+e<=4*R)
  (wm:b=1->a=1->k= -2->0<=R)
  (v:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (s:(k+2*a)%4=0) (V:(R-T)%4=0) (go:(g-zd)%4=0)
  (n:(k+4*H-2*a-4*R)%8=0) (wd:(o+2*g-l-2*a-4*R)%8=0)
  (K:0< Z->l=2*Z-o):
  0<=9*k-12*Z+2*a+4*d+30*i-2*(a%2)+2*H:=by
 have first:=mln p g0 gg yy bs c wn P z0 lI we hn hc ex wj site tp ro wm v s V go n wd K
 by_contra! wf
 have w:a%2=1/\i=0/\H=0/\9*k-12*Z+2*a+4*d+28*i=0:=by
  have:=p.site
  clear*-first wf this hn s;omega
 obtain⟨C,i0,h0,E⟩:=w
 subst G j
 have S:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have W:=p.second_factor
 have N:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have B:=p.wronskian
 have hq:=p.second_wronskian
 have hz:=p.denominator
 have hp:=p.quartic
 have ft:=p.GW
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have I:0<=y/\y<=1:=by have:=p.source;omega
 have U:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have wi:a+h=4*d+3*y:=Q4 hf W
 have t:a<=4*d+3*y+i:=Q4 wi hh
 have dd: -i<=d:=Q2 t S U I
 have z:m-2*i<=k:=Q3 kd
 have az:a%2<=a:=Q3 S
 have wh:a%2<=d+y+i:=Q2 t S U I
 have rl: -m-2*i-2*a<=4*R:=Q6 pl hu N
 have h4:0< Z->4*Z<=π₀+1-y:=by
  intro wa
  have:=(pc wa).2
  clear*-this ft hz I;omega
 subst i H
 have x:0< Z:=Q5 E C S N z dd
 have X:k%4=2:=Q4 s C
 have J:=K x
 have p4:=h4 x
 have wc:π₀<=2*m+a\/π₀=4*m-e:=Q6 N hh hp
 obtain⟨h1,h2⟩:=pc x
 rcases wc with O|u
 ·have wb:k<=1:=by
   clear*-O t E z N C p4 I S
   omega
  clear*-wb z N X;omega
 ·have wg:2*a+4*d<=3*k:=Q5 p4 u E z U I
  have mz:Z<=m:=Q2 u p4 I U
  have q:1<=a:=Q4 C S
  have f:Z+g<=m:=by
   have Y:0< l:=by clear*-J E W mz z I q X N;omega
   clear*-Y hl B J;omega
  have nz:¬ (m=k/\a=1/\e=0):=by
   rintro⟨M,ea,ez⟩
   have ge:2<=k:=Q6 N z X
   have P:=pe (Q4 ge M) (Q2 ge M ea ez)
   clear*-P M ea ez X;omega
  have wl:2*θ<3*m:=by
   by_contra! wk
   have D:m=k/\a=1/\y=1/\g=0:=by
    clear*-wk f E z mz I q W B g0
    omega
   have eo:e=1:=Q6 D nz U
   have y0:=c eo
   clear*-D y0;omega
  have F:=po (Q3 wl)
  have A:m+y-a<=4*g\/3*m-4*d+2*e-2<=12*g:=by
   clear*-F v B W hq
   by_cases wa:0<θ-(m+1)/2-a-e<;>omega
  rcases A with r|L
  ·have eq:k=m/\4*g=m+y-a:=by
    clear*-r f z E t;omega
   clear*-eq F X B W n t E f z r
   omega
  ·clear*-L f E z q nz U
   omega
end ProximityPrize.SubmissionBinaryLower.ubQ.O5
end
end
end _Merged_AlphaCut681
section _Merged_AlphaCut680
section
section
set_option maxHeartbeats 920000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
lemma jbZ (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (E:0<=b/\b<=i) (S:e=1->y=(if 0<g then 1 else 0))
  (wi:l<=2*Z-o) (wh:l%2=y) (z0:0<=Z)
  (lI:b=1->a=0->m+1<=k+2*i)
  (F:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (wf:H<=Ex) (site:e=1->i=0->0< a->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -π₀-1+e<=4*R)
  (wg:b=1->a=1->k= -2->0<=R)
  (wd:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (U:k%2=0) (pay:R+T-(R+T)%2<=v):
  0<=9*k-4*Z+3*a+2*d-a%2+30*i-2*b+4*v:=by
 subst G j
 have L:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have ho:=p.second_factor
 have P:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have M:=p.wronskian
 have hq:=p.second_wronskian
 have hz:=p.denominator
 have hp:=p.quartic
 have ft:=p.GW
 have pl:=p.polar_lower
 have po:=p.polar
 have bo:=p.leading_odd
 have pc:=p.second_companion
 have pe:=p.parity37
 have K:0<=y/\y<=1:=by have:=p.source;omega
 have u:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have V:a+h=4*d+3*y:=Q4 hf ho
 have I:a<=4*d+3*y+i:=Q4 V hh
 have dd: -i<=d:=Q2 I L u K
 have kk:m-2*i<=k:=Q3 kd
 have O:a%2<=a:=Q3 L
 have wb:a%2<=d+y+i:=Q2 I L u K
 have Y: -m-2*i-2*a<=4*R:=Q6 pl hu P
 have h4:0< Z->4*Z<=π₀+1-y:=by
  intro r
  have:=(pc r).2
  clear*-this ft hz K;omega
 have k2:k%2=0:=Q3 U
 have bt:a=0->b<=k+2*i-m:=Q2 kk lI u E
 have s:a%2<=1:=by omega
 have sq:π₀<=2*m+a+3*i\/π₀=4*m+4*i-e:=Q6 P hh hp
 have c:4*R+4*T-4<=4*v:=Q3 pay
 have D:0<=Ex:=ex
 have z4:4*Z<=π₀+1-y:=by
  by_cases r:0< Z
  ·exact h4 r
  ·clear*-hp L u K r;omega
 by_contra! t
 rcases sq with q|x
 ·have A:k+2*i=m/\(m=0\/m=2):=by
   clear*-t kk z4 ft ro c q s O dd u K E D L k2 P
   omega
  have zr:4*Z<=2*m+a+3*i+1-y:=Q4 q z4
  have rr:4*R ≥ -(2*m+a+3*i)-1+e:=Q4 q ro
  have tr:4*T ≥ -(2*m+a+3*i)-1:=Q4 q ft
  have X:a=0->b=0:=Q6 E bt A
  clear*-t A zr rr tr Y O s X pay u K E D L I V F z0 dd
  obtain⟨we,w|w⟩:=A<;>subst m<;>rcases(Q0 u (i=0\/i=1)) with rfl|rfl<;>grind (liaSteps:=4500) -ring
 ·have tz: -m-i<=T:=Q6 x ft u
  have zz:Z<=m+i:=Q2 x z4 u K
  have B:k+2*i=m:=by
   clear*-t kk zz tz Y c O dd u E D
   omega
  have wc:m%2=0:=Q4 B k2
  have X:a=0->b=0:=Q6 E bt B
  have n:0<=2*d+(2*i-2*b):=by clear*-dd u E X I L K;omega
  have d1:a+2*d<=4:=by
   clear*-t B zz tz Y c s u E D;omega
  have wj:4*R+m+2*i+2*a<=2:=by
   clear*-t B zz tz Y c O n E u D k2;omega
  have f:Z=m+i/\T= -m-i/\(R+T)%2=1:=by
   clear*-t B zz tz Y c O n E u D k2 pay;omega
  have wa:Z=0\/Z≤ -R\/Z≤ -g-T:=by
   by_cases r:0< Z
   ·have:=(pc r).1
    clear*-this hz;omega
   ·clear*-z0 r;omega
  have gg:2*R>=2*d+2*y-2*g-2*a\/4*R>=2*y-8*g-2*a+m-2:=by
   clear*-bo hq ho M
   by_cases z:0<θ-(m+1)/2-a<;>omega
  have rr:2*R>=(m+1)/2-i-a\/2*R>=2*d+y+2*g-m-i-a:=Q6 pl M ho
  have N: -m-i<=R:=Q6 x ro u
  have W:m<=4*d+2*y+4*g:=Q6 hu M ho
  have r:0< Z:=by clear*-t B X f E n c N pay O z0 P u;omega
  have J:g=0:=Q7 wa r N g0 f
  have C:0<=d/\d<=2:=Q5 W J d1 P K L
  clear*-t B f X n pay J N C gg rr W wc u K E I L d1 P
  subst g
  obtain⟨dl,dh⟩:=C
  interval_cases d<;>grind (liaSteps:=6500) -ring
end
section
end
end ProximityPrize.SubmissionBinaryLower.ubQ.O5
end
section
set_option maxHeartbeats 1850000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
end ProximityPrize.SubmissionBinaryLower.ubQ.O5
end
end
end _Merged_AlphaCut680
section
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma mLj (p:Rows) (yy:y=j) (gg:G=g) (g0:0<=g)
  (V:l<=2*Z-o) (wa:l%2=y) (n:(k+2*a)%4=0) (tp:0<=T+k+3*i)
  (A:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (U:e=1->y=(if 0< g then 1 else 0))
  (L:(R-T)%4=0) (go:(g-zd)%4=0) (H ξ ψ:ℤ) (hn:0<=H) (hc:H+i<=1)
  (xe:4*ξ=k+4*H-2*a-4*R) (ye:4*ψ=θ-l-2*a-4*R)
  (lc:T-ψ%2<=v) (lv:T+ξ-ξ%2-ψ<=v):
  0<=17*k-6*l+4*a-4*(a%2)+58*i+4*zd+8*v+4*T:=by
 by_contra C
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have E:=p.leading
 have hh:=p.middle
 have hy:0<=y/\y<=1:=by have:=p.source;omega
 have D:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have X:o=2*d+y:=by have:=p.second_factor;omega
 have hf:=p.factor
 have w:=p.wronskian
 have N:=p.denominator
 have kk:m-2*i<=k:=Q3 kd
 have x0:2*θ-m>=0:=by omega
 have J:a%2<=a:=Q3 E
 have wd:(k+2*i)%2=0:=Q3 n
 have O:0<=k+2*i/\m<=k+2*i:=Q4 kk hm
 have F:0<2*m-θ\/k+2*i=0:=by
  clear*-hl n J hm kk lc tp C D N
  omega
 have K:a<=2*o+y+i:=Q4 hh hf
 have q:i=1->y=(if 0< g then 1 else 0):=by
  intro ii;exact U (Q4 ii D)
 have pz:0< Z->Z<=max (-(zd+R)) (-(g+T)):=by intro z;have h:=(p.second_companion z).1;rwa [gg] at h
 rcases F with t|f
 ·rw[max_eq_right t.le] at hl
  have S:7*(k+2*i-m)+4*(2*m-θ+2*i-l)+(2*θ-m)+4*(a-a%2)+4*zd+8*H+12*(T+k+3*i)<8:=
   by clear*-lv C xe ye;lia
  have u:H=0/\T= -k-3*i/\a<=1/\zd<=1:=by
   clear*-S x0 E J hl O N hn tp;omega
  have x:k+2*i=m/\l=2*m-θ+2*i:=by
   clear*-S x0 E J hl O N hn tp t kd n D wa w X;omega
  have pr:=p.polar
  have hq:=p.second_wronskian
  have wc:=p.polar_lower
  have Y:0<=2*θ-m/\2*θ-m+4*zd<8:=by
   clear*-S x x0 N u E;lia
  by_cases r:θ-m<(m+1)/2
  ·have M:=pr r
   have c:2*o-(2*θ-m)<=a-i-y\/3*(2*o-(2*θ-m))<=2*o-2*y+2-2*i:=by
    clear*-A hq gg w X M D
    by_cases wb:0<θ-(m+1)/2-a-e+i
    ·right
     have b:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)<=θ-(m+1)/2-a-e+i+1:=by
      clear*-wb;omega
     omega
    ·left
     have b:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=Q3 wb
     rw[b] at A
     omega
   have ff:(3*o+6*zd-(2*θ-m)+i-a)%8=0:=by
    clear*-L M u x w go;lia
   have ek:(2*o-(2*θ-m)-2*i+2*a)%4=0:=by
    clear*-n x w;omega
   have f4:(4*o-3*(2*θ-m))%8=4:=by
    have xi:ξ%2=1:=by clear*-lv C xe ye S x0 x N u E;lia
    clear*-xi x w xe M u;lia
   have a1:=u.2.2.1
   clear*-hy D X K E N Y c ff ek f4 a1
   generalize 2*θ-m=d0 at Y c ff ek f4
   have oo: -1<=o/\o<=6:=by clear*-Y c hy D E N K a1;lia
   obtain⟨ol,ou⟩:=oo
   rcases(Q0 D (i=0\/i=1)) with rfl|rfl <;>
    rcases(Q0 hy (y=0\/y=1)) with rfl|rfl <;>
    rcases(Q1 E a1 (a=0\/a=1)) with rfl|rfl <;>
    (interval_cases o <;> omega)
  ·have mb:m<=3:=Q6 r N Y
   have s:m=2/\θ=3/\zd=0:=by
    clear*-r mb hm n t x Y N;lia
   have B:g=0/\o=3/\y=1:=by
    clear*-s go w hy X K D E g0;lia
   have ix:i=0/\k=2/\l=1/\a=1:=by
    clear*-s B q D n x u E
    obtain⟨eq,_,_⟩:=B
    rw[eq] at q
    simp at q
    omega
   have P:=pz (Q6 ix V B)
   have pr:=p.polar_lower
   clear*-s B ix P u A gg hq X D L C xe ye lc lv pr V
   lia
 ·have m0:m=0:=Q6 kk hm f
  have W:l<=2*i/\a-a%2+zd<=2:=by
   clear*-hl m0 hu f lc tp C D N E n;omega
  have tl: -i<=T:=Q4 f tp
  have ro:=p.polar_lower
  have K:a<=2*o+y+i:=Q4 hh hf
  have q:i=1->y=(if 0< g then 1 else 0):=by
   intro ii;exact U (Q4 ii D)
  have pz:0< Z->Z<=max (-(zd+R)) (-(g+T)):=by intro z;have h:=(p.second_companion z).1;rwa [gg] at h
  clear*-V pz wa hc tl C f lc n N xe ye W w X hy m0 ro hu L go q K E D lv g0
  by_cases I:i=0<;>by_cases G0:g=0<;>grind -ring
end ProximityPrize.SubmissionBinaryLower.ubQ.O5
end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma mgB (p:Rows) (yy:y=j) (r:0<=b/\b<=i) (e:k%2=0)
  (c:0<=6*k+3*a-a%2+20*i-2*b+4*v):
  0<=6*k+4*a+2*d-4*(a%2)+22*i-2*b+4*v:=by
 have l:=p.middle
 have h:=p.factor
 have g:=p.leading
 have o:=p.source
 have m:=p.site
 have n:=p.second_factor
 have f: -i<=d:=by clear*-l h g o m n yy;omega
 by_cases q:a%2=1<;>by_cases s:i=0<;>lia
end ProximityPrize.SubmissionBinaryLower.ubQ.O5
end
section
set_option maxHeartbeats 600000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {a d b i e y r s:ℤ}
end ProximityPrize.SubmissionBinaryLower.ubQ.O5
end
section
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
private lemma lW9 {N:ℤ}
  (n:0<=i/\i<=e/\e<=1) (o:0<=y/\y<=1) (m:0<=a) (kO:a<=4*d+3*y+i)
  (p:0<=b/\b<=i) (x:a=0->b<=0)
  (H:ℤ) (r:0<=H) (D:H+i<=1)
  (G:(3*N+4*H-4*d-2*y)%8=0) (E:(N-2*i+2*a)%4=0)
  (jS:N+i+y<=a\/3*N<=4*d+2-2*e)
  (pay:5*a+10*d-4*(a%2)-8*b+y-i+2*H<7*N)
  (g:a+e-i< N->(a+e-i-N)%2=0)
  (q:i=1->y=0->(N+2*d+y+i-a)%8=0)
  (f:¬ (i=1/\N=0/\a=1/\b=1/\y=0)):False:=by
 have c: -i<=d:=Q2 m kO o n
 have A:d+1>=0:=by lia
 have h:a%2<=a:=by omega
 have k:i=0\/i=1:=by lia
 have l:y=0\/y=1:=by lia
 have s:b=0\/b=1:=by lia
 have u:H=0\/H=1:=by lia
 have t:e=0->a=1->N=2->False:=by
  intro C v I
  have:=g (by omega)
  omega
 clear g
 rcases jS with j|j
 ·have z:d<=5:=by
   clear*-j pay m kO o p n r
   by_cases k:i=0<;>by_cases l:y=0<;>lia
  have B: -1<=d:=by omega
  rcases k with rfl|rfl <;> rcases l with rfl|rfl <;> rcases s with rfl|rfl <;> rcases u with rfl|rfl <;>
   (interval_cases d <;> omega)
 ·have w:a<=4:=by
   clear*-j pay m kO o p n r c
   by_cases k:i=0<;>by_cases l:y=0<;>lia
  interval_cases a<;>rcases k with rfl|rfl<;>rcases l with rfl|rfl <;>
   first | omega | grind (liaSteps:=3000) -ring
lemma i59 (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (f:(k+2*a)%4=0) (we:e=1->y=(if 0< g then 1 else 0))
  (K:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (z:0<=b/\b<=i)
  (lI:b=1->a=0->m+1<=k+2*i)
  (wn:b=1->a=1->k= -2->0<=R) (w:(R-T)%4=0)
  (tp:0<=T+k+3*i) (ro: -π₀-1+e<=4*R)
  (H:ℤ) (A:0<=H) (V:H+i<=1) (l:(k+4*H-2*a-4*R)%8=0):
  0<=10*k-13*Z+3*a+4*d-2*(a%2)+33*i-4*b+R+H:=by
 subst G j
 have M:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have B:=p.leading
 have hh:=p.middle
 have v:0<=y/\y<=1:=by have:=p.source;omega
 have q:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have W:=p.second_factor
 have hf:=p.factor
 have C:=p.wronskian
 have wb (n:θ-m<(m+1)/2):
   θ-m-i-a=2*R/\(y+m+i-a<=4*g\/m+e+(m+1)/2-2*d-1<=6*g):=by
  have E:=p.polar n
  refine⟨E, ?_⟩
  have hq:=p.second_wronskian
  clear*-hq K E C W
  by_cases x:0<θ-(m+1)/2-a-e+i
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)<=θ-(m+1)/2-a-e+i+1:=by
    clear*-x;omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=Q3 x
   rw[c] at K
   omega
 have wl:a+h=4*d+3*y:=Q4 hf W
 have t:a<=4*d+3*y+i:=Q4 wl hh
 have dd: -2*i<=2*d:=Q2 t B q v
 have kk:m-2*i<=k:=Q3 kd
 have pl:=p.polar_lower
 have rl: -m-2*i-2*a<=4*R:=Q6 pl hu M
 have D:0<=k+2*i-m:=Q3 kk
 have hz:=p.denominator
 have wp:a%2<=a:=Q3 B
 have wt:(k+2*i)%2=0:=Q3 f
 have ws:k+2*i=m->(m+2*a-2*i)%4=0:=Q3 f
 have s (F:a=0):b<=k+2*i-m:=Q7 F lI z q D
 by_contra! u
 have x:0<Z:=by
  clear*-u D M q B v t dd f z s rl A
  by_cases F:a=0<;>lia
 have hp:=p.quartic
 have ft:=p.GW
 obtain⟨h1,h2⟩:=p.second_companion x
 have h4:4*Z<=π₀+1-y:=Q2 h2 ft hz v
 have cc:π₀=a+3*i\/π₀=4*m+4*i-e\/π₀=2*m+a+2*i-h:=Q3 hp
 have O:=p.parity37
 have r:¬ (i=1/\k= -2/\a=1/\b=1):=by
  rintro⟨iv,kv,av,bo⟩
  have rn:=wn bo av kv
  have tz:T= -1/\Z=1:=by clear*-rn h1 hz tp g0 iv kv x;omega
  have dn:0<=d:=Q2 av t v q
  clear*-iv kv av bo rn w tz dn u A
  omega
 have pe (X:a+e-i< m):(a+e-i-m)%2=0:=O (by lia) X
 have ee:e=0\/e=1:=by omega
 have wq:0<=a-a%2:=by omega
 have pz:0<=k+2*i:=by omega
 have kv:k+2*i<=m\/m+1<=k+2*i:=by omega
 have P (pp:π₀<=2*m+a+3*i):False:=by
  have bd:40*(k+2*i-m)+12*m+2*a+6*i-8*(a%2)-16*b+4*H+y+e<14:=by
   clear*-pp ro h4 u t
   omega
  have km:k+2*i=m/\m=0:=by
   clear*-bd D f M q B v z A
   by_cases it:i=0<;>by_cases ao:a%2=0<;>lia
  have za:a%2=i:=Q6 km f q
  have U: -i<=T:=Q4 tp km
  have wg:Z≤ -R\/Z<=i:=Q2 U h1 hz g0
  clear*-pp ro h4 u x q B t v z r f A V km za wg l
  by_cases it:i=0
  ·clear l;lia
  have ar:a<=17:=by clear*-pp ro h4 u km q B t v z A;lia
  have eq:k= -2/\H=0:=Q7 it q A V km
  obtain⟨wk,wj⟩:=eq
  rw[wk,wj] at l
  rcases(Q1 it q (i=1)) with rfl
  rcases(Q0 z (b=0\/b=1)) with rfl|rfl <;>
   rcases(Q0 v (y=0\/y=1)) with rfl|rfl <;>
   (have wr:0<=a/\a<=17:= ⟨B,ar⟩;interval_cases a <;> omega)
 rcases cc with F|mm|bb
 ·exact P (Q4 F M)
 ·have tl: -m-i<=T:=Q6 mm ft q
  have zm:Z<=m+i:=Q2 mm h4 q v
  rcases le_max_iff.mp h1 with left|right
  ·have J:Z≤ -R:=Q4 left hz
   have wi:10*(k+2*i-m)+2*m+2*i-2*(a%2)-4*b+H<3*y:=by
    clear*-J rl zm u t;omega
   have wc:k+2*i=m/\m<=2:=by
    clear*-wi D M q f z A v;omega
   have ac:a<=7:=by clear*-u wc q B t v z A J zm ro mm;lia
   clear*-mm J ro x zm h4 M q B v t f r z rl l V A u s pe dd wc ac
   rcases(Q1 q z ((i=0/\b=0)\/(i=1/\b=0)\/(i=1/\b=1))) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases(Q0 v (y=0\/y=1)) with rfl|rfl <;>
    rcases(Q1 A V (H=0\/H=1)) with rfl|rfl <;>
    (interval_cases a <;> omega)
  have L:Z+g<=m+i:=Q4 right tl
  have I:10*(k+2*i-m)+3*a+4*d-2*(a%2)-4*b+R+H+13*(m+i-Z-g)<3*m-13*g:=by
   clear*-u;omega
  have rt:T≤ -(Z+g):=Q3 right
  by_cases n:θ-m<(m+1)/2
  ·obtain⟨E,wf⟩:=wb n
   have wa:20*(k+2*i-m)+5*a+10*d-4*(a%2)-8*b+y-i+2*H+26*(m+i-Z-g)<7*(m-4*g):=by
    clear*-I E W C;lia
   have cd:m-4*g+i+y<=a\/3*(m-4*g)<=4*d+2-2*e:=Q3 wf
   have wh:k+2*i=m/\Z+g=m+i:=by
    clear*-wa cd M D B t v s z q dd L A
    by_cases it:i=0<;>by_cases ab:a=0<;>omega
   obtain⟨N,Y⟩:=wh
   rw[Y] at rt
   have tx:T= -m-i:=Q4 tl rt
   rw[tx] at w
   have m4:(3*(m-4*g)+4*H-4*d-2*y)%8=0:=by
    clear*-l E W C N;lia
   have m2:(m-4*g-2*i+2*a)%4=0:=Q4 N f
   have ih:i=1->y=0->g=0:=by
    intro ii yy
    have nd:=we (Q4 ii q)
    clear*-yy nd g0
    split_ifs at nd<;>omega
   apply lW9 q v B t z (fun a0=> by have q:=s a0;clear*-q N;omega) H A V m4 m2 cd
   ·clear*-wa N Y;omega
   ·intro lt
    have hh:=pe (Q4 lt g0)
    clear*-hh;omega
   ·intro ii yy
    have gg:=ih ii yy
    clear*-w E C W gg;omega
   ·rintro⟨ii,zi,F,bo,yy⟩
    have gg:=ih ii yy
    clear*-r gg zi ii F bo N;omega
  ·have lr:(m+1)/2-i<=a+2*R:=Q4 n pl
   have wd:40*(k+2*i-m)+10*a-8*(a%2)-16*b+m-2*i+4*H+52*(m+i-Z-g)+36*g<8*y:=by
    clear*-I n lr W C;omega
   have S:k+2*i=m/\Z=m+i/\g=0/\a<=3:=by
    clear*-wd q v z M D L B A g0;omega
   obtain⟨N,Y,gz,ac⟩:=S
   have tx:T= -m-i:=Q2 tl rt gz Y
   have wm:y+i<=1:=Q2 h4 mm Y q
   rw[tx] at w
   have wo:3*a-2*(a%2)-4*b+R+H<2*y:=by
    clear*-n C W gz I N Y;omega
   have bt:a=0->b<=0:=Q4 s N
   clear*-q v z M B A V wo N Y x w wm l f lr r bt ac
   rcases(Q1 q z ((i=0/\b=0)\/(i=1/\b=0)\/(i=1/\b=1))) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases(Q0 v (y=0\/y=1)) with rfl|rfl <;>
    rcases(Q1 A V (H=0\/H=1)) with rfl|rfl <;>
    (interval_cases a <;> lia)
 ·exact P (Q4 bb hh)
