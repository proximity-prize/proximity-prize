import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import Mathlib.Tactic.IntervalCases
import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
set_option Elab.async false
set_option linter.all false
section _Merged_AlphaRow682
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma fvS (p:Rows) (O:0<=b/\b<=i)
  (g0:0<=g) (gg:g=G) (yy:y=j)
  (P:e=1->y=(if 0< g then 1 else 0)/\j=(if 0< G then 1 else 0))
  (wd:l<=2*Z-o) (wc:l%2=y) (z0:0<=Z)
  (lI:b=1->a=0->m+1<=k+2*i)
  (wb:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (ke:k%2=0) (v:ℤ) (H:(R+T)%2=0) (gd:g-zd-(g-zd)%2<=v):
  0<=k-2*Z+a+2*d-a%2+6*i-2*b+4*zd+2*v:=by
 subst G j
 have F:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have D:=p.leading
 have hh:=p.middle
 have C:0<=y/\y<=1:=by have:=p.source;omega
 have x:0<=i/\i<=1:=by have:=p.site;omega
 have J:=p.second_factor
 have hf:=p.factor
 have B:=p.wronskian
 have V (n:θ-m<(m+1)/2):
   θ-m-i-a=2*R/\(y+m+i-a<=4*g\/m+i+(m+1)/2-2*d-1<=6*g):=by
  have Y:=p.polar n
  refine⟨Y, ?_⟩
  have hq:=p.second_wronskian
  have M:=p.leading_odd
  clear*-hq M Y B J
  by_cases r:0<θ-(m+1)/2-a
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a)+1)/2)<=θ-(m+1)/2-a+1:=by
    clear*-r;omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a)+1)/2=0:=by clear*-r;omega
   rw[c] at M
   omega
 have U:a+h=4*d+3*y:=by clear*-hf J;omega
 have s:a<=4*d+3*y+i:=by clear*-U hh;omega
 have Q: -2*i<=2*d:=by clear*-s D x C;omega
 have W:m-2*i<=k:=by clear*-kd;omega
 have pl:=p.polar_lower
 have rl: -m-2*i-2*a<=4*R:=by clear*-pl hu F;omega
 have ft:=p.GW
 have hp:=p.quartic
 have q:4*Z<=π₀+1-y:=by
  by_cases z:0< Z
  ·have K:=p.denominator
   obtain⟨_,ll⟩:=p.second_companion z
   clear*-ll ft K C;omega
  ·clear*-z hp D x C;omega
 have cc:π₀=a+3*i\/π₀=4*m+4*i-e\/π₀=2*m+a+2*i-h:=by clear*-hp;omega
 have t:0<=4*zd+2*v:=by
  have K:=p.denominator
  clear*-gd g0 K
  omega
 rcases cc with S|S|S
 ·rw[S] at q
  clear*-q x C D s F W O t
  omega
 ·have he:i<=e/\e<=1:=by have:=p.site;omega
  have tl: -m-i<=T:=by clear*-S he x ft;omega
  by_cases r:0< Z
  ·have K:=p.denominator
   obtain⟨u,_⟩:=p.second_companion r
   have cases:Z≤-R\/Z≤-g-T:=by clear*-K u;omega
   rcases cases with hr|hg
   ·clear*-hr F x C D s Q rl W O t
    omega
   ·have gL:2*g-2<=4*zd+2*v:=by clear*-gd K;omega
    have zy:Z<=m+i-g:=by clear*-hg tl;omega
    by_cases n:θ-m<(m+1)/2
    ·obtain⟨pp,f⟩:=V n
     by_contra wa
     have L:2*d+2*(i-b)+2*(T+m+i)+2*(zd+1-(g-zd)%2)+
       (a-a%2)+(k+2*i-m)+(4*g-m)<=0:=by
      clear*-gd hg wa ke
      omega
     have af:a%2<=a:=by clear*-D;omega
     have oi:a%2<=o+i:=by
      clear*-J s D x C
      by_cases w:a=0<;>omega
     have E:g%2=1/\m%2=0/\T=-m-i/\b=i/\k+2*i=m:=by
      have N:T+m+i=0/\zd+1-(g-zd)%2=0/\i-b=0/\k+2*i-m=0:=by
       clear*-L oi J tl O W f af Q x C K
       rcases f with f|f<;>omega
      clear*-N K ke;omega
     obtain⟨E,X,te,bi,km⟩:=E
     have r:a=0->i=0:=by clear*-bi km lI x;omega
     have A:2*d+(a-a%2)+(4*g-m)<=0:=by
      clear*-L km te bi K
      omega
     clear*-A pp f E X te r s H x C D J B oi Q af
     rcases f with f|f
     ·have I:o+i=a%2/\4*g-m=y+i-a:=by
       clear*-f A oi J;omega
      have oy:o=y:=by clear*-I J x C s r D;omega
      clear*-I oy pp B E X te H
      omega
     ·have I:4*g-m= -2*d/\a=a%2:=by
       clear*-A f Q x af X;omega
      have oy:y+i=a:=by
       clear*-I pp J B X C x r;omega
      clear*-I oy pp J B E X te H
      omega
    ·clear*-n zy gL t kd s J B g0 O D x C
     omega
  ·clear*-r F x D W O t Q
   omega
 ·rw[S] at q
  clear*-q x C D s U W ke O t
  omega
lemma itv (p:Rows) (P:0<=b/\b<=i)
  (F:0<=g) (gg:g=G) (yy:y=j)
  (B:e=1->y=(if 0< g then 1 else 0)/\j=(if 0< G then 1 else 0))
  (wd:l<=2*Z-o) (wc:l%2=y) (z0:0<=Z)
  (lI:b=1->a=0->m+1<=k+2*i)
  (Y:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (J:k%2=0) (v:ℤ) (X:(R+T)%2=0) (gd:g-zd-(g-zd)%2<=v):
  0<=8*k-12*Z+3*a+6*d+o-2*(a%2)+31*i-4*b+8*zd+4*v:=by
 have O:=fvS p P F gg yy B wd wc z0 lI Y J v X gd
 subst G j
 have N:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have E:=p.leading
 have hh:=p.middle
 have A:0<=y/\y<=1:=by have:=p.source;omega
 have w:0<=i/\i<=1:=by have:=p.site;omega
 have x:=p.second_factor
 have hf:=p.factor
 have C:=p.wronskian
 have V (q:θ-m<(m+1)/2):
   θ-m-i-a=2*R/\(y+m+i-a<=4*g\/m+i+(m+1)/2-2*d-1<=6*g):=by
  have W:=p.polar q
  refine⟨W, ?_⟩
  have hq:=p.second_wronskian
  have L:=p.leading_odd
  clear*-hq L W C x
  by_cases t:0<θ-(m+1)/2-a
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a)+1)/2)<=θ-(m+1)/2-a+1:=by
    clear*-t;omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a)+1)/2=0:=by clear*-t;omega
   rw[c] at L
   omega
 have U:a+h=4*d+3*y:=by clear*-hf x;omega
 have r:a<=4*d+3*y+i:=by clear*-U hh;omega
 have dd: -2*i<=2*d:=by clear*-r E w A;omega
 have K:m-2*i<=k:=by clear*-kd;omega
 have pl:=p.polar_lower
 have rl: -m-2*i-2*a<=4*R:=by clear*-pl hu N;omega
 have ft:=p.GW
 have hp:=p.quartic
 have n:4*Z<=π₀+1-y:=by
  by_cases z:0< Z
  ·have S:=p.denominator
   obtain⟨_,ll⟩:=p.second_companion z
   clear*-ll ft S A;omega
  ·clear*-z hp E w A;omega
 have cc:π₀=a+3*i\/π₀=4*m+4*i-e\/π₀=2*m+a+2*i-h:=by clear*-hp;omega
 have s:0<=4*zd+2*v:=by
  have S:=p.denominator
  clear*-gd F S
  omega
 rcases cc with Q|Q|Q
 ·rw[Q] at n
  clear*-n w A E r N K P s x J lI
  omega
 ·have he:i<=e/\e<=1:=by have:=p.site;omega
  have tl: -m-i<=T:=by clear*-Q he w ft;omega
  by_cases t:0< Z
  ·have S:=p.denominator
   obtain⟨u,_⟩:=p.second_companion t
   have cases:Z≤-R\/Z≤-g-T:=by clear*-S u;omega
   rcases cases with hr|hg
   ·have zm:Z<=m+i:=by clear*-n Q he w A;omega
    clear*-hr zm N w A E r dd rl K P s x J lI
    by_cases dp:0< d
    ·omega
    by_cases dn:d<0
    ·by_cases b1:b=1
     ·have a0:a=0:=by omega
      have b':=lI b1 a0
      omega
     ·omega
    by_cases y0:y=0<;>omega
   ·have gL:2*g-2<=4*zd+2*v:=by clear*-gd S;omega
    have zy:Z<=m+i-g:=by clear*-hg tl;omega
    by_cases D:k= -2
    ·have I:i=1/\m=0/\g=0/\Z=1:=by clear*-D K w N zy F t;omega
     have H:0<=d:=by clear*-I hu C x A;omega
     clear*-I H lI D s x A E P
     by_cases b1:b=1
     ·have ap:0< a:=by omega
      omega
     ·omega
    suffices M:0<=6*k-8*Z+a+4*d+y+19*i by
     linarith only[O,M,x]
    by_cases q:θ-m<(m+1)/2
    ·obtain⟨pp,f⟩:=V q
     clear*-pp f J x r C E w A K zy
     rcases f with f|f
     ·omega
     have wa: -1<=6*k-8*Z+a+4*d+y+19*i:=by
      clear*-f r E w K zy
      omega
     by_cases km:k=m-2*i
     ·have wb:(a+y+i)%2=0:=by clear*-pp km C x J;omega
      clear*-wb wa
      omega
     ·omega
    ·clear*-q zy K r x C F E w A J N t D
     by_cases i0:i=0<;>omega
  ·clear*-t N w E K P s dd x A lI J r
   omega
 ·rw[Q] at n
  clear*-n w A E r U K J P s x lI N
  omega
set_option maxHeartbeats 6500000 in
lemma luo (p:Rows) (J:0<=b/\b<=i)
  (g0:0<=g) (gg:g=G) (yy:y=j)
  (C:e=1->y=(if 0<g then 1 else 0)/\j=(if 0<G then 1 else 0))
  (w:l<=2*Z-o) (wc:l%2=y) (z0:0<=Z)
  (lI:b=1->a=0->m+1<=k+2*i)
  (O:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (L:k%2=0) (v:ℤ) (F:(R+T)%2=0) (gd:g-zd-(g-zd)%2<=v):
  0<=37*k-6*l-38*Z+7*a+14*d-a%2+124*i-4*b+4*zd+2*v:=by
 have U:=fvS p J g0 gg yy C w wc z0 lI O L v F gd
 subst G j
 have S:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.OU
 have H:=p.leading
 have hh:=p.middle
 have B:0<=y/\y<=1:=by have:=p.source;omega
 have x:0<=i/\i<=1:=by have:=p.site;omega
 have A:=p.second_factor
 have hf:=p.factor
 have D:=p.wronskian
 have X (q:θ-m<(m+1)/2):
   θ-m-i-a=2*R/\(y+m+i-a<=4*g\/m+i+(m+1)/2-2*d-1<=6*g):=by
  have Y:=p.polar q
  refine⟨Y, ?_⟩
  have hq:=p.second_wronskian
  have N:=p.leading_odd
  clear*-hq N Y D A
  by_cases t:0<θ-(m+1)/2-a
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a)+1)/2)<=θ-(m+1)/2-a+1:=by
    clear*-t;omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a)+1)/2=0:=by clear*-t;omega
   rw[c] at N
   omega
 have Q:a+h=4*d+3*y:=by clear*-hf A;omega
 have r:a<=4*d+3*y+i:=by clear*-Q hh;omega
 have dd: -2*i<=2*d:=by clear*-r H x B;omega
 have M:m-2*i<=k:=by clear*-kd;omega
 have pl:=p.polar_lower
 have rl: -m-2*i-2*a<=4*R:=by clear*-pl hu S;omega
 have ft:=p.GW
 have hp:=p.quartic
 have n:4*Z<=π₀+1-y:=by
  by_cases z:0< Z
  ·have W:=p.denominator
   obtain⟨_,ll⟩:=p.second_companion z
   clear*-ll ft W B;omega
  ·clear*-z hp H x B;omega
 have cc:π₀=a+3*i\/π₀=4*m+4*i-e\/π₀=2*m+a+2*i-h:=by clear*-hp;omega
 have s:0<=4*zd+2*v:=by
  have W:=p.denominator
  clear*-gd g0 W
  omega
 rcases cc with V|V|V
 ·rw[V] at n
  clear*-n x B H r S M J s A L lI w O Q
  by_cases ix:i=0<;>by_cases yy:y=0<;>omega
 ·have he:i<=e/\e<=1:=by have:=p.site;omega
  have tl: -m-i<=T:=by clear*-V he x ft;omega
  by_cases t:0< Z
  ·have W:=p.denominator
   obtain⟨u,_⟩:=p.second_companion t
   have cases:Z ≤ -R\/Z ≤ -g-T:=by clear*-W u;omega
   rcases cases with hr|hg
   ·have zm:Z<=m+i:=by clear*-n V he x B;omega
    clear*-hr zm S x B H r dd rl M J s A L lI w
    by_cases dp:0< d
    ·omega
    by_cases dn:d<0
    ·by_cases b1:b=1
     ·have a0:a=0:=by omega
      have b':=lI b1 a0
      omega
     ·omega
    by_cases y0:y=0<;>omega
   ·have gL:2*g-2<=4*zd+2*v:=by clear*-gd W;omega
    have zy:Z<=m+i-g:=by clear*-hg tl;omega
    by_cases E:k= -2
    ·have K:i=1/\m=0/\g=0/\Z=1:=by clear*-E M x S zy g0 t;omega
     have I:0<=d:=by clear*-K hu D A B;omega
     clear*-K I lI E s A B H J w
     by_cases b1:b=1
     ·have ap:0< a:=by omega
      omega
     ·omega
    suffices P:0<=6*k-8*Z+a+4*d+y+19*i by
     linarith only[U,P,A,w,J.1,J.2]
    by_cases q:θ-m<(m+1)/2
    ·obtain⟨pp,f⟩:=X q
     clear*-pp f L A r D H x B M zy
     rcases f with f|f
     ·omega
     have wa: -1<=6*k-8*Z+a+4*d+y+19*i:=by
      clear*-f r H x M zy
      omega
     by_cases km:k=m-2*i
     ·have wb:(a+y+i)%2=0:=by clear*-pp km D A L;omega
      clear*-wb wa
      omega
     ·omega
    ·clear*-q zy M r A D g0 H x B L S t E
     by_cases i0:i=0<;>omega
  ·clear*-t S x H M J s dd A B lI L r w
   omega
 ·rw[V] at n
  clear*-n x B H r Q M L J s A lI S w
  omega
end
end O5
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
end _Merged_AlphaRow682
section _Merged_AlphaRow681
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
section
set_option maxHeartbeats 5600000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
set_option maxHeartbeats 6500000 in
lemma lun (p:Rows) (J:0<=b/\b<=i)
  (g0:0<=g) (gg:g=G) (yy:y=j)
  (wh:e=1->y=(if 0<g then 1 else 0)/\j=(if 0<G then 1 else 0))
  (wr:l<=2*Z-o) (wq:l%2=y) (z0:0<=Z)
  (lI:b=1->a=0->m+1<=k+2*i)
  (wp:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (ke:k%2=0) (v:ℤ) (Q:R+T-(R+T)%2<=v):
  0<=234*k-260*Z+72*a+104*d-36*(a%2)+780*i-36*b+26*v:=by
 subst G j
 have V:=p.plane
 have hu:=p.plane_upper
 have Y:=p.determinant
 have hl:=p.OU
 have K:=p.leading
 have hh:=p.middle
 have A:0<=y/\y<=1:=by have:=p.source;omega
 have r:0<=i/\i<=1:=by have:=p.site;omega
 have ho:=p.second_factor
 have hf:=p.factor
 have S:=p.wronskian
 have wk (C:θ-m<(m+1)/2):
   θ-m-i-a=2*R/\(y+m+i-a<=4*g\/m+i+(m+1)/2-2*d-1<=6*g):=by
  have wo:=p.polar C
  refine⟨wo, ?_⟩
  have hq:=p.second_wronskian
  have wc:=p.leading_odd
  clear*-hq wc wo S ho
  by_cases wb:0<θ-(m+1)/2-a
  ·right
   have c:2*((max 0 (θ-(m+1)/2-a)+1)/2)<=θ-(m+1)/2-a+1:=by
    clear*-wb;omega
   omega
  ·left
   have c:(max 0 (θ-(m+1)/2-a)+1)/2=0:=by clear*-wb;omega
   rw[c] at wc
   omega
 have wj:a+h=4*d+3*y:=by clear*-hf ho;omega
 have t:a<=4*d+3*y+i:=by clear*-wj hh;omega
 have dd: -2*i<=2*d:=by clear*-t K r A;omega
 have kk:m-2*i<=k:=by clear*-Y;omega
 have pl:=p.polar_lower
 have rl: -m-2*i-2*a<=4*R:=by clear*-pl hu V;omega
 have ft:=p.GW
 have hp:=p.quartic
 have n:4*Z<=π₀+1-y:=by
  by_cases z:0< Z
  ·have hz:=p.denominator
   obtain⟨_,ll⟩:=p.second_companion z
   clear*-ll ft hz A;omega
  ·clear*-z hp K r A;omega
 have cc:π₀=a+3*i\/π₀=4*m+4*i-e\/π₀=2*m+a+2*i-h:=by clear*-hp;omega
 have he:i<=e/\e<=1:=by have:=p.site;omega
 have P:0<=117*k-130*Z+36*a+52*d-18*(a%2)+390*i-18*b+13*v:=by
  by_contra! wa
  have D:117*(k+2*i-m)+117*m-130*Z+36*a+52*d-18*(a%2)+156*i-18*b+13*R+13*T<=12:=by
   clear*-wa Q
   omega
  by_cases H:m=0
  ·have F:π₀=a+3*i:=by clear*-hp K hh H r he;omega
   rw[F] at ft n
   have M: -130*Z+36*a+52*d-18*(a%2)+138*i+13*R+13*T<=12:=by
    clear*-D kk J H
    omega
   by_cases E:Z<=i
   ·have N:105*a+208*d-72*(a%2)-33*i<=61:=by
     clear*-E H M rl ft
     omega
    have s:a<=1:=by clear*-N t r A;by_cases d0:0<=d<;>omega
    have tt: -i<=T:=by clear*-s r ft;omega
    have rr: -i<=R:=by clear*-s H r rl;omega
    have d0:d>=0:=by
     clear*-s tt rr E M H r A K t n
     by_cases ix:i=0<;>omega
    clear*-rr tt d0 E wa Q s K kk H J lI r
    by_cases u:a=0<;>by_cases ix:i=0<;>omega
   ·have s:i=0/\a=3/\y=0/\Z=1/\d=1/\h=1:=by
     have wd:3+i+y<=a:=by clear*-E n;omega
     have dx:1<=d:=by clear*-wd t A;omega
     have N: -25*a+208*d-72*(a%2)+97*i+130*y+130*(a+3*i+1-y-4*Z)+26*(2*R+a+i)<=191:=by
      clear*-ft M;omega
     have rr:0<=2*R+a+i:=by clear*-rl H;omega
     have L:4*Z=a+3*i+1-y:=by
      have I:108*d-72*(a%2)+72*i+55*y+130*(a+3*i+1-y-4*Z)<=191:=by
       clear*-N t rr;omega
      clear*-dx I n r A
      by_contra ht
      have w:i=0/\y=0/\a+3*i+1-y-4*Z=1:=by omega
      omega
     have wn:1-y<=2*R+a+i:=by clear*-L rr A;omega
     have x: -25*a+208*d-72*(a%2)+97*i+104*y<=165:=by
      clear*-L N wn;omega
     clear*-dx L x wd r A wj hh
     by_cases ix:i=0<;>by_cases yy:y=0<;>omega
    clear*-s H wp D ft rl J
    omega
  have F:π₀=4*m+4*i-e:=by
   rcases cc with F|F|F
   ·clear*-F ft n D Y V K r t dd rl A J H
    omega
   ·exact F
   ·clear*-F ft n D Y V K r t dd rl A J hh H
    by_cases dx:d= -1<;>omega
  have tl: -m-i<=T:=by clear*-F he r ft;omega
  have zl:Z<=m+i:=by clear*-F he r n A;omega
  have wb:0< Z:=by clear*-D tl V H K dd r rl J kk;omega
  have hz:=p.denominator
  obtain⟨u,_⟩:=p.second_companion wb
  have hg:Z<=m+i-g:=by
   have cases:Z ≤ -R\/Z<=m+i-g:=by clear*-tl hz u;omega
   rcases cases with hr|hg
   ·have only:m=2/\i=0/\d=0/\a=3:=by
     clear*-hr tl zl r K A rl t V H D Y J
     by_cases dx:d<=0
     ·by_cases sx:a<=1
      ·omega
      ·by_cases ax:a=3<;>by_cases it:i=0<;>omega
     ·omega
    clear*-only tl zl wa Q rl J kk
    omega
   ·exact hg
  have q:117*(k+2*i-m)-26*m+36*a+52*d-18*(a%2)+13*i-18*b+13*R+130*g<=12:=by
   clear*-D hg tl
   omega
  have B (aa:a=0):b<=k+2*i-m:=by clear*-aa J lI r kk;omega
  have wf:d>=0\/(d= -1/\i=1/\y=1/\a=0):=by clear*-r A t K;omega
  by_cases C:θ-m<(m+1)/2
  ·obtain⟨pp,f⟩:=wk C
   have r0:234*(k+2*i-m)-65*m+59*a+130*d-36*(a%2)+13*i-36*b+13*y+286*g<=24:=by
    clear*-q pp ho S
    omega
   have W:m=2/\i=0/\((a=0/\d=1/\0<=R)\/(a=3/\d=0 ∧ -2<=R)):=by
    clear*-r0 f r A K t Y kk J V H g0 wf B pp S ho
    rcases f with f|f
    ·have E:234*(k+2*i-m)-6*a+130*d-36*(a%2)+78*i-36*b+78*y+26*g<=24:=by
      clear*-f r0;omega
     rcases wf with ds|ds
     ·have I:234*(k+2*i-m)+106*d-36*(a%2)+36*i+60*y+26*g<=24:=by
       clear*-E t J;omega
      have X:g=0/\d=0/\k+2*i=m:=by
       have dc:d=0:=by clear*-I ds r A kk g0;omega
       have wi:0 ≤  -36*(a%2)+36*i+60*y:=by
        clear*-dc r A t K
        by_cases aa:a=0<;>by_cases yy:y=0<;>omega
       clear*-I dc kk g0 wi
       omega
      have O:a=3/\y=1/\i=0:=by
       clear*-E X V H f r A K t J
       by_cases yy:y=0<;>omega
      clear*-O X H V f Y pp S ho
      omega
     ·have hb:=B ds.2.2.2
      clear*-E hb Y ds g0
      omega
    ·have E:702*(k+2*i-m)+177*a+130*d-108*(a%2)+169*i-108*b+39*y+78*g<=202:=by
      clear*-f r0;omega
     have x:0<=234*(k+2*i-m)+59*a-36*(a%2)+13*i-36*b:=by
      clear*-Y K r J B
      by_cases aa:a=0<;>omega
     rcases wf with ds|ds
     ·have dx:d=1/\g=0:=by
       have wl:0<=702*(k+2*i-m)+177*a-108*(a%2)+169*i-108*b:=by
        clear*-x r;omega
       have U:130*d+78*g<=202:=by clear*-E wl A;omega
       have wm: -65*m+130*d+286*g<=24:=by clear*-r0 x A;omega
       clear*-f U wm V H ds r g0
       by_cases d0:d=0
       ·have mq:m<=4*g:=by clear*-d0 f r;omega
        omega
       ·omega
      have O:m=2/\i=0:=by clear*-dx H V f r0 x r A;omega
      have we:59*a-36*(a%2)+13*y<=24:=by clear*-r0 O dx J Y;omega
      clear*-O we K A dx pp S ho
      by_cases aa:a=0<;>omega
     ·clear*-x f r0 r A V H ds g0
      omega
   clear*-W tl zl wa Q J kk
   omega
  ·have lo:(m+1)/2-i<=a+2*R:=by clear*-C pl;omega
   have x:0<=468*(k+2*i-m)+118*a-72*(a%2)+26*i-72*b:=by
    clear*-K r J B Y
    by_cases aa:a=0<;>omega
   have we: -91*m+208*d+520*g<=48:=by clear*-x q lo;omega
   have wg:m=2/\d=1/\g=0:=by
    clear*-C we ho S V H g0 A
    omega
   clear*-wg lo q B r K J Y
   by_cases aa:a=0<;>by_cases it:i=0<;>omega
 linarith only[P]
end
end O5
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
end _Merged_AlphaRow681
section _Merged_AlphaRow683
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma jb4 (p:Rows) (E:0<=b/\b<=i)
  (g0:0<=g) (gg:g=G) (yy:y=j)
  (D:e=1->y=(if 0< g then 1 else 0)/\j=(if 0< G then 1 else 0))
  (wb:l<=2*Z-o) (wa:l%2=y) (z0:0<=Z)
  (lI:b=1->a=0->m+1<=k+2*i)
  (X:i=0->m=0->a=3->h=1->Z=1->2<=k)
  (v J W H:ℤ) (U:0<=H)
  (M:2*J=o-l+2*zd-2*a) (R:2*W=k-2*a+4*H)
  (ge:(g-zd)%2=0) (S:W-W%2-J-g+zd<=v) (L: -(J%2)<=v):
  0<=k-l+d+5*i-b+zd+v:=by
 subst G j
 have O:=p.plane
 have V:=p.plane_upper
 have Q:=p.determinant
 have hl:=p.OU
 have t:=p.leading
 have w:=p.middle
 have B:0<=y/\y<=1:=by have:=p.source;omega
 have A:0<=i/\i<=1:=by have:=p.site;omega
 have q:=p.second_factor
 have u:=p.factor
 have I:=p.wronskian
 have n:=p.denominator
 clear*-O V Q hl t w B A q u I n U M R S L E lI
 by_cases f:l<=2*i
 ·clear*-f O Q t w B A q u E lI n M L
  by_contra r
  have N: -i<=d:=by clear*-t w B A q u;omega
  have C: -2*i<=k:=by omega
  have s:l%2=y:=by clear*-M q B;omega
  by_cases P:i=0
  ·have c:l=0/\d=0/\zd=0:=by clear*-r L C f P N E n;omega
   have a0:a=0:=by clear*-P c s q u t w;omega
   omega
  ·by_cases K:d<0
   ·have c:y=1/\a=0:=by clear*-K q u B A t w;omega
    by_cases Y:b=1
    ·have T:=lI Y c.2
     omega
    ·omega
   ·have c:k= -2/\b=1/\l=2/\d=0/\zd=0:=by
     clear*-r L C f K A E n P;omega
    have a1:a=1:=by
     have T:=lI c.2.1
     clear*-c T O A s q u w t;omega
    omega
 ·have x:l<=2*m-θ+2*i:=by omega
  by_contra r
  have z:m+2*i+3*(k+2*i-m)+2*d<2*b+2:=by
   clear*-x r n U M R S q I
   omega
  have m0:0< m:=by clear*-f x V;omega
  have N:0<=d+y:=by
   have F:i<=1:=by omega
   clear*-w u q F t B
   omega
  clear*-z m0 N u q w t B Q A R E lI
  have C:m<=k+2*i:=by omega
  have eq:m=k+2*i:=by omega
  omega
end
end O5
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
end _Merged_AlphaRow683
section _Merged_AlphaRow680
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma f3j (p:Rows) (s:0<=b/\b<=i)
  (C:0<=g) (D:g=G) (yy:y=j)
  (c:e=1->y=(if 0< g then 1 else 0)/\j=(if 0< G then 1 else 0))
  (n:l<=2*Z-o) (f:l%2=y) (Q:0<=Z)
  (lI:b=1->a=0->m+1<=k+2*i)
  (r:i=0->m=0->a=3->h=1->Z=1->2<=k):
  0<=15*k-20*Z+3*a+6*d+2*o-a%2+50*i-2*b:=by
 have A:=p.site
 have J:=p.plane
 have N:=p.plane_upper
 have O:=p.determinant
 have v:=p.OU
 have E:=p.leading
 have I:=p.middle
 have w:=p.source
 have u:=p.second_source
 have K:=p.second_factor
 have H:=p.factor
 have x:=p.wronskian
 have M:=p.second_wronskian
 have t:=p.denominator
 have z:=p.polar
 have P:=p.polar_lower
 have q:=p.leading_odd
 have L:=p.quartic
 have B:=p.GW
 have R:=p.second_companion
 clear p
 subst G j
 clear u f n v
 rcases(show (i=0/\e=0/\b=0)\/(i=0/\e=1/\b=0)\/(i=1/\e=1/\b=0)\/(i=1/\e=1/\b=1) by clear*-A s;omega) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
  (rcases(show y=0\/y=1 by clear*-w;omega) with rfl|rfl <;> grind (splits:=25) -ring)
end
end O5
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
end _Merged_AlphaRow680
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.O5
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma iBj (p:Rows) (V:0<=b/\b<=i) (g0:0<=g) (G0:0<=G)
  (we:e=1->y=(if 0< g then 1 else 0)/\j=(if 0< G then 1 else 0))
  (x:l%2=j) (z0:0<=Z) (lI:b=1->a=0->m+1<=k+2*i)
  (P wp:ℤ) (L:0<=wp) (r:P=d+2*wp)
  (pay:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2<=P):
  0<=6*k-4*l-2*Z+a+11*d-4*o-a%2+28*i-6*b+3*P:=by
 have si:=p.site
 have D:=p.plane
 have hu:=p.plane_upper
 have T:=p.determinant
 have hl:=p.OU
 have O:=p.leading
 have M:=p.middle
 have F:=p.source
 have Y:=p.second_source
 have H:=p.second_factor
 have X:=p.factor
 have I:=p.wronskian
 have hq:=p.second_wronskian
 have wg:=p.denominator
 have K:=p.polar
 have pl:=p.polar_lower
 have wi:=p.leading_odd
 have hp:=p.quartic
 have ft:=p.GW
 have zz:=p.second_companion
 have wk:=p.hBu x
 by_cases n:0<=k-l+d-j+6*i-2*b+P
 ·clear*-n wk H;omega
 have S:0<=i/\i<=1:=by clear*-si;omega
 have ev:(k-l+d-j+6*i-2*b+P= -1)/\i=1/\b=1/\a=0/\j=1/\k=m-1/\m%2=0:=by
  clear*-n S D hu T hl O M F Y H X I K V x lI r L pay
  have N:d <= P:= by clear*-r L;omega
  have c:(b= 1 /\ a= 0 /\ m + 1 <= k + 2*i) \/ b= 0 \/ 1 <= a:= by
   by_cases hb:b= 1
   · by_cases wa:a= 0
     · exact Or.inl ⟨hb,wa,lI hb wa⟩
     · exact Or.inr (Or.inr (by clear*-O wa;omega))
   · exact Or.inr (Or.inl (by clear*-V S hb;omega))
  have C:0 <= d \/ (d= -1 /\ i= 1 /\ y= 1 /\ j= 1 /\ a= 0 /\ h= -1 /\ o= -1):= by
   clear*-S O M F Y H X;omega
  clear lI
  by_cases lo:2*m<=θ
  · have wl:l <= 2*i:= by clear*-hl lo;omega
    clear*-n S D O M F Y H X T N wl V x c C
    rcases C with E|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · rcases c with ⟨rfl,rfl,t⟩|rfl|s <;> omega
    · rcases c with ⟨rfl,_,t⟩|rfl|s <;> omega
  have v:l<=2*m-θ+2*i:=by clear*-hl lo;omega
  clear hl lo
  by_cases J:m<=θ
  · by_cases wb:θ= m
    · have B:m= 0 \/ θ - m - i - a= 2*R:= by
       by_cases Q:m= 0
       · exact Or.inl Q
       · exact Or.inr (K (by clear*-wb D Q;omega))
      clear*-n S D O M F Y H X T N v wb V x c C B
      rcases C with E|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · rcases c with ⟨rfl,rfl,t⟩|rfl|s <;> omega
      · rcases B with Q|B <;> rcases c with ⟨rfl,_,t⟩|rfl|s <;> omega
    · clear*-n S D O M F Y H X T N v J wb V x c C
      rcases C with E|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · rcases c with ⟨rfl,rfl,t⟩|rfl|s <;> omega
      · rcases c with ⟨rfl,_,t⟩|rfl|s <;> omega
  have eq:=K (by clear*-J D;omega)
  clear K N
  by_cases f:θ-(m+1)/2-h-i<=0
  · rw[max_eq_left f] at pay
    have wh:g - i - R <= P:= by clear*-pay;omega
    clear*-n S D hu O M F Y H X I T v V x c C eq r L wh f
    rcases C with E|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · rcases c with ⟨rfl,rfl,t⟩|rfl|s <;> omega
    · rcases c with ⟨rfl,_,t⟩|rfl|s <;> omega
  · rw[max_eq_right (by clear*-f;omega:0 <= θ - (m+1)/2 - h - i)] at pay
    obtain⟨q,A,w⟩ | ⟨q,A,w⟩ :(∃ q,m= 2*q /\ (m+1)/2= q) \/ (∃ q,m= 2*q + 1 /\ (m+1)/2= q + 1):= by
     rcases(show m%2=0 \/ m%2=1 by omega) with Q|wm
     · exact Or.inl ⟨m/2,by omega,by omega⟩
     · exact Or.inr ⟨m/2,by omega,by omega⟩
    · rw[w] at T pay f;subst A
      clear*-n S D hu O M F Y H X I T v V x c C eq r L pay f
      rcases C with E|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · rcases c with ⟨rfl,rfl,t⟩|rfl|s <;> omega
      · rcases c with ⟨rfl,_,t⟩|rfl|s <;> omega
    · rw[w] at T pay f;subst A
      clear*-n S D hu O M F Y H X I T v V x c C eq r L pay f
      rcases C with E|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · rcases c with ⟨rfl,rfl,t⟩|rfl|s <;> omega
      · rcases c with ⟨rfl,_,t⟩|rfl|s <;> omega
 obtain⟨wj,rfl,rfl,rfl,rfl,rfl,W⟩:=ev
 have hi:e=1:=by clear*-si;omega
 have wd:Z<=m+1:=by
  clear*-zz hp ft wg D M hi
  by_cases z:0<Z
  ·have u:=(zz z).2;omega
  ·omega
 have wc:l+2*Z<=3*m+3:=by
  by_cases wf:m+1<l
  ·have v:l<=2*m-θ+2/\θ<=m/\0<m:=by clear*-hl wf W D x hu;omega
   have eq:=K (by omega)
   have gt:1+m+1-2*((max 0 (θ-(m+1)/2-0)+1)/2)<=4*G:=by
    clear*-eq wi I hq H;omega
   have U:Z<= -R\/Z<=m+1-G\/Z<=0:=by
    clear*-zz hp ft wg D M hi
    by_cases z:0<Z
    ·have u:=(zz z).1;omega
    ·omega
   clear*-U eq gt v hu W;omega
  ·clear*-wf wd;omega
 clear*-wc wj H;omega
