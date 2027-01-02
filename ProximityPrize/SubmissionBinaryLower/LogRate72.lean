import ProximityPrize.SubmissionBinaryLower.TEdgePart0x70
import ProximityPrize.SubmissionBinaryLower.ContactFee72
import ProximityPrize.SubmissionBinaryLower.RatioStep70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh jZ ubQ
structure iJS (i k r e w g a u h:ℤ):Prop where
 low:-i-((-i-w)%2)<=h
 one:g=0->r=1->k=0->w=0->i=0->2<=h
 high:0<u->r+i<2*g->min (u-1-i) (min (g-(r+i)/2-1-i) (2*r-e-a))<=h
lemma l1r{i b v k r e w g a z u n D h:ℤ}
 (m:Frame 5 0 i b v k r e w g a z u n D)
 (wa:ads i v k r e w g a)
 (nd:u=0->0<n->n-n%2<=D)
 (kO:iJS i k r e w g a u h):
 0<=9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h:=by
 have ii:=m.st.ii
 have iv:=m.st.iv
 have vn:=m.st.vn
 have en:=m.st.en
 have eu:=m.st.eu
 have er:=m.st.er
 have O:=m.st.k
 have rn:=m.st.rn
 have so:4*v-3*i<=2*k-w:=by
   have p:=m.st.so
   have q:=m.st.bn
   omega
 have an:=m.an
 have lo:=m.lo
 have A:=kO.low
 have s:=wa.shift
 have P:=m.ord
 have gd:=m.gd
 have U:=m.cases
 norm_num at U P gd
 have c:-i-1<=h:=by clear*-A;omega
 rcases U with ⟨t,H,_,vr,y⟩|⟨gp,I,ve,U⟩
 ·have sp:=kO.one t
  clear*-ii vn iv en eu er rn O so an lo s A c sp t H vr y
  by_cases q:v=1
  ·obtain⟨r2,wn,ww⟩:=vr q
   by_cases T:w<0
   ·have hw:=ww T;clear*-ii vn iv en eu er rn so an lo s A t q r2 wn hw y;omega
   ·clear*-ii vn iv en eu er rn so an lo s c t q r2 wn T y;omega
  have C:v=0:=by clear*-vn iv ii q;omega
  by_cases N:r=1/\k=0/\w=0/\i=0
  ·have p:=sp N.1 N.2.1 N.2.2.1 N.2.2.2;clear*-N p C en eu lo t y;omega
  rcases(show i=0\/i=1 by clear*-ii iv vn;omega) with j|j
  ·by_cases M:k=0
   ·by_cases d:w=0
    ·have h0:0<=h:=by clear*-A j d;omega
     clear*-j M d h0 C en eu er rn lo s an t y N H;omega
    ·clear*-j M d c C en eu er rn so lo s an t y H;omega
   have kn:0<k:=by clear*-M O so C j H rn;omega
   by_cases d:w<=0
   ·clear*-j kn d A C en eu er rn so lo s an t y H;omega
   ·clear*-j kn d c C en eu er rn so lo s an t y H;omega
  by_cases M:k= -1
  ·by_cases d:w<=0
   ·clear*-j M d c C en eu er rn so lo s an t y H;omega
   ·clear*-j M d A C en eu er rn so lo s an t y H;omega
  ·clear*-j M O c C en eu er rn so lo s an t y H;omega
 have B:32<=g:=by clear*-gp gd;omega
 rcases U with ⟨gr,_,x,_,_⟩|⟨W,K,_,uz,nn,x⟩|⟨d,E,G,_⟩
 ·clear*-ii vn iv en eu so an B lo s A gr x
  omega
 ·have ge:g%2=0:=by clear*-gd;omega
  have V:=nd uz nn
  have L:0<=D:=by clear*-V nn;omega
  have dg:g-D<=r+i:=by clear*-K;omega
  have wc:w=r-k:=by clear*-W;omega
  by_cases o:r<=5
  ·by_cases v1:v=1
   ·have e1:=ve v1
    clear*-ii vn iv en eu er O so an B ge V L dg s A e1 W x wc v1 o
    rcases(show r=0\/r=1\/r=2\/r=3\/r=4\/r=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl<;>omega
   ·have v0:v=0:=by clear*-vn iv ii v1;omega
    clear*-ii vn iv en eu er O so an B ge V L dg s A W x wc v0 o
    rcases(show r=0\/r=1\/r=2\/r=3\/r=4\/r=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl<;>omega
  ·clear*-ii vn iv en eu er O so an B ge V L dg s c W x wc o;omega
 ·have F:=kO.high
  have S:g=32\/64<=g:=by clear*-gp gd;omega
  have R: -1<=D:=by clear*-lo;omega
  clear*-ii vn iv en eu so an B lo R c F P I d E G S
  by_cases Q:0<u/\r+i<2*g
  ·specialize F Q.1 Q.2
   rw[min_le_iff,min_le_iff] at F
   rcases F with f|f|f
   ·clear*-ii vn iv en eu so an B R P I d E G S f Q;omega
   ·have h2:2*g-r-3*i-2<=2*h:=by clear*-f;omega
    have J:r+7*a-4*e-i-22<=2*(9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h):=by
     clear*-ii vn iv en eu so R I d E G h2;omega
    by_cases l:0<=r+7*a-4*e-i-22
    ·clear*-J l;omega
    have az:a=0:=by clear*-an l I d E G ii vn iv en eu B;omega
    have gx:g=32:=by clear*-S l I d E G ii vn iv en eu an;omega
    have ux:42<=u->42<=D+u:=by clear*-lo;omega
    have rx:r=21\/r=22\/r=23\/r=24\/r=25\/r=26:=by clear*-l gx az I d E G ii vn iv en eu;omega
    clear*-J l az gx rx ux lo h2 P I d E G so ii vn iv en eu Q
    rcases(show i=0\/i=1 by omega) with rfl|rfl<;>rcases rx with rfl|rfl|rfl|rfl|rfl|rfl<;>omega
   ·clear*-ii vn iv en eu so an B R P I d E G S f Q;omega
  ·clear*-ii vn iv en eu so an B R c P I d E G S Q;omega
set_option maxHeartbeats 3200000 in
lemma ib7{i b v k r e w g a z u n D c fd l x h χ:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (J:ads i v k r e w g a)
 (o:-i<=c)
 (A:-i-((-i-w)%2)<=h)(K:c-(c-w)%2<=h)
 (wb:g=0->r=1->k=0->w=0->i=0->2<=h)
 (s:0<u->r+i<2*g->min (min (c+u-1) (c+g-(r+i)/2-1)) (2*r-e-a)<=h)
 (tw:(e+u)%8<=1)
 (L:u=0->0<n->0<g->n-n%2<=D/\(D+e<=0\/8∣D+2*e))
 (B:u=0->0<n->0<g->(n+e)%8<=1)
 (T:0<g->r+i<2*g->w+r<a+2*g->u=0/\0<n /\
   (a+2*g-w-r<=n\/2*g-r-i<=2*n))
 (source:g=0->e=1->i+v=0)
 (wc:g=0->(w<=0\/1<=i\/2<=a))
 (M:0<g->i<=e)
 (C:v=1->a=1/\2<=c)
 (first:0<=fd)(cn:0<=l)(cl:2*l<=r+i)
 (wf:c+a-x+4*l=2*r)(yn:0<=x)(yl:x<=1)
 (N:dt9 r e w g a z c fd l u n D h \/
    dwo r e w g a z c fd l u n D χ h):
 0<=11*k+9*r-4*e-3*w-11*g+23*i-30*v+11*D+3*h:=by
 obtain⟨st,an,zn,gd,zd,ord,lo,O⟩:=ft
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at O ord gd zd
 have Q:-1<=D:=by clear*-lo;omega
 have t:4*v-3*i<=2*k-w:=by clear*-so bn;omega
 have hl:-i-1<=h:=by clear*-A;omega
 have E:-i-1+2*v<=h:=by
  by_cases q:v=1
  ·have m:=(C q).2
   clear*-m K q ii
   omega
  clear*-q ii iv vn hl
  omega
 have re:e<=r:=by clear*-rn er en eu;omega
 have sh:=J.shift
 rcases O with ⟨R,wi,zero,U,dd⟩|⟨ge,zz,ve,O⟩
 ·have sp:=wb R
  have sm:=J.small R
  have wd:=source R
  clear*-ii vn iv en eu er re rn ki t an sh A Q R wi U dd sp sm wd E
  by_cases q:v=1
  ·obtain⟨r2,wn,ww⟩:=U q
   have h2:e=0:=by omega
   by_cases we:w<0
   ·specialize ww we;omega
   omega
  have vv:v=0:=by omega
  by_cases H:r=1/\k=0/\w=0/\i=0
  ·have p:=sp H.1 H.2.1 H.2.2.1 H.2.2.2
   omega
  rcases(show i=0\/i=1 by omega) with j|j
  ·by_cases k0:k=0
   ·by_cases V:w=0<;>omega
   have kn:0<k:=by omega
   by_cases V:w<=0
   ·omega
   have r2:2<=r:=by
    by_contra hr
    exact sm (by omega) (by omega)
   omega
  by_cases k0:k= -1
  ·by_cases V:w<=0<;>omega
  omega
 have G:g%2=0:=by clear*-ge gd;omega
 have gg:32<=g:=by clear*-gd ge;omega
 rcases O with ⟨gr,wr,y,_,_⟩|⟨kr,dg,U,uz,nn,y⟩|⟨V,w1,w2,av⟩
 ·clear*-ii vn iv en eu t ki gg Q E gr wr y er G
  by_cases h0:g=r<;>omega
 ·obtain⟨nd,P⟩:=L uz nn (by omega)
  have wa:=B uz nn (by omega)
  have dn:n<=D+1:=by clear*-nd;omega
  have W:D+e<=0\/8<=D+2*e:=by clear*-P en;omega
  have ni:=M (by omega)
  have Dg:D+e<=0\/(D+2*e)%8=0:=by clear*-P;omega
  have kp:0<=k:=by clear*-kr t ii iv vn ni er en eu rn;omega
  have ke:k=0->i=e -> -i<=h:=by clear*-A er kr;intro H S;omega
  clear*-ii vn iv en eu er re rn t gg an Q dn W wa nn ni dg hl kr U y ve ke kp Dg nd G
  have it:i=0\/i=1:=by omega
  have vt:v=0\/v=1:=by omega
  have F:e=0\/e=1:=by omega
  have kc:k=0\/0<k:=by omega
  have rt:(r-e)/2<=1\/2<=(r-e)/2:=by omega
  rcases kc with hk|hk<;>rcases y with h1|h1<;>rcases it with hi|hi<;>rcases vt with E|E<;>rcases F with S|S<;>first | omega | (rcases rt with I|I<;>by_cases wg:w<=0<;>omega)
 ·have gl:g=32\/g=64\/96<=g:=by clear*-gd ge;omega
  clear*-ii vn iv en eu t an gg gl Q er lo hl s o ord zz V w1 w2 av tw
  by_cases pp:0<u/\r+i<2*g
  ·specialize s pp.1 pp.2
   rw[min_le_iff,min_le_iff] at s
   rcases s with (f|f)|f
   ·omega
   ·have it:i=0\/i=1:=by omega
    have vt:v=0\/v=1:=by omega
    have F:e=0\/e=1:=by omega
    have P:(e+u)%8=0/\-e<=D\/(e+u)%8=1/\e-1<=D:=by clear*-tw lo en eu;omega
    have rt:(r+i)/2<=11\/(r+i)/2=12\/(r+i)/2=13\/14<=(r+i)/2:=by omega
    rcases gl with h0|h0|h0<;>rcases it with hi|hi<;>rcases vt with E|E<;>rcases F with S|S<;>rcases P with d|d<;>first | omega | (rcases rt with I|I|I|I<;>by_cases hu:(e+u)/8<=5<;>omega)
   omega
  omega
