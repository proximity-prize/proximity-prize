import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma uCa6(hm:0<=m)(f:0<=i/\i<=e/\e<=1)(j:0<=a)(n:0<=y/\y<=1)(fee:a<=4*d+3*y+i)(bs:0<=b/\b<=i)(t:0<=zd)(s:0<=H)(hc:H+i<=1)(r:(k+2*a)%4=0)(kd:2*((m+1)/2)-2*i<=k)(aa:m=0 -> -a-3*i-1+e<=4*R)(rl: -m-2*i-2*a<=4*R)(ak:b=1->a=1->k= -2->0<=R)(boost:b=1->(a=0\/0< m)->m+1<=k+2*i)(p:12*k-15*Z+5*a+3*d-2*y-2*(a%2)+39*i-12*b+zd+3*R+H<0)(ae:(k+4*H-2*a-4*R)%8=0)(ac:(o+2*g-l-2*a-4*R)%8=0)(go:(g-zd)%4=0)(ho:o=2*d+y)(eq:l=2*Z-o)(h:Z<=-(zd+R))(z:0< Z)(rate:4*Z<=2*m+a+3*i+1-y\/Z<=m+i):False:=by
 let D:=k+2*i-m;let w:=-R-Z-zd;have H0:0<=w:=by unfold w;clear*-h;omega
 have cd:0<=D:=by unfold D;clear*-kd;omega
 have hb:b=1->(a=0\/0< m)->1<=D:=by unfold D;clear*-boost;omega
 have pd: -i<=d:=by clear*-fee f n j;omega
 have ag:a%2<=a:=by clear*-j;omega
 have ai:48*(D-b)+15*m+9*i-a+12*d+7*y-15-8*(a%2)+4*zd+4*H<0 \/
   12*(D-b)+i+a+3*d-2*y-2*(a%2)+5*w+6*zd+H<0:=by
  unfold D w;clear*-rate p rl;rcases rate with x|x
  .left;omega
  .right;omega
 have no:(D-b<0/\b=1/\D=0/\i=1/\m=0/\k= -2/\H=0)\/b<=D:=by
  by_cases q:b<=D
  .exact .inr q
  .left
   have bt:b=1:=by clear*-q cd bs f;omega
   have mt:m=0:=by clear*-q cd bs f hm hb bt;omega
   unfold D at q cd ⊢;clear*-q cd bs f mt hc s;omega
 rcases no with ⟨neg,b1,d0,i1,m0,k2,h0⟩|ok
 .have cr: -a-3<=4*R:=by have v:=aa m0;clear*-v i1 f;omega
  have ah:3<=a:=by
   clear*-j i1 m0 k2 r ak b1 z t h;omega
  have af:3+a+6*d-4*y-4*(a%2)+30*w+32*zd<24:=by
   unfold w;clear*-cr p m0 k2 i1 b1 h0;omega
  have ab:a<=13/\zd=0/\R= -Z:=by
   unfold w at af H0;clear*-af ah t H0 n fee i1;omega
  obtain ⟨le,u0,r0⟩:=ab
  have ad:a=9/\Z=3:=by
   clear*-p cr k2 h0 r0 u0 b1 i1 ah le fee n z ae r;grind (liaSteps:=700) -ring
  clear*-ad eq ho ac go u0 r0 p k2 i1 b1 h0 fee n;omega
 .rcases ai with lo|lo
  .have data:D=b/\m<=1/\a<=12/\zd<=5:=by
    clear*-lo ok hm f j n fee s t;grind (liaSteps:=700) -ring
   unfold D at data
   have cases:(m=0/\i=0/\b=0/\k=0)\/(m=0/\i=1/\b=0/\k= -2) \/
     (m=1/\i=1/\b=1/\k=0):=by
    clear*-data r kd hm f bs;grind (liaSteps:=500) -ring
   clear*-cases data hm f j n fee bs s hc r kd aa rl p h z rate t eq ac go ho;rcases cases with c|c|c
   .clear*-c data f j n fee s r aa rl p h z rate t
    grind (liaSteps:=1000) -ring
   .have ad:a=1/\y=1/\Z=1/\R= -1/\zd=0:=by
     clear*-c data f j n fee s r aa rl p h z rate t;grind (liaSteps:=1000) -ring
    clear*-ad eq ac go ho;omega
   .clear*-c data f j n fee s r rl p h z rate t
    grind (liaSteps:=1000) -ring
  .have d0:b=D/\w=0/\zd=0/\a<=5:=by
    clear*-lo hm ok H0 t j fee pd f n s ag;grind (liaSteps:=500) -ring
   have ze:Z= -R/\zd=0/\k=b-2*i+m:=by
    unfold D w at d0;clear*-d0;omega
   have bound:m<=3:=by
    clear*-ze p rl h j fee n s ag f t d0;omega
   have aj:2*o+2*Z-2*a=8*((o+Z-a)/4):=by
    clear*-ze ac ho eq go;omega
   obtain ⟨_,_,_,ab⟩:=d0;clear*-bound ab ze hm f j n fee bs s hc r kd aa rl p ae ho z aj
   by_cases mm:m=0
   .by_cases it:i=0<;>grind (liaSteps:=900) -ring
   by_cases it:i=0
   .grind (liaSteps:=900) -ring
   clear*-bound ab ze hm f j n fee bs s r kd rl p z mm it;have mi:m=1:=by grind (liaSteps:=800) -ring
   have a4:a=0\/a=2\/a=4:=by clear*-ab ze mi it f bs kd r j;omega
   rcases a4 with u|u|u<;>grind (liaSteps:=800) -ring
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
variable {r s D u:ℤ}
lemma uCNc(c:0<=a)(fee:a<=4*d+3*y+i)(f:0<=i/\i<=e/\e<=1)(j:0<=y/\y<=1)(g:0<=b/\b<=i)(boost:b=1->0< D)(cut:r<=a-y-i\/3*r<=4*d+2-2*e)(k:0<=s/\s<=3)(l:0<=D/\0<=u)(w:(r+D-2*i+2*a)%4=0)(x:(6*s+r+2*d+y+i-a-2*u)%8=0)(n:a+e-i< r+4*s->(a+e-i-r)%2=0)(z:e=1->y=0->s=0/\0< r)(m:0<=H/\H+i<=1)(v:(3*r+D+4*H-4*d-2*y)%8=0)(loss:24*D-9*r+30*u+7*a+12*d-y-4*(a%2)-3*i-24*b+2*s+2*H<0) :
  False:=by
 have q:-i<=d:=by clear*-c fee j f;omega
 have ss:s=0\/s=1\/s=2\/s=3:=by clear*-k;omega
 have o:a%2<=a:=by clear*-c;omega
 have db:b<=D:=by clear*-f l g boost;omega
 rcases cut with h|h
 .have cap:d<=1/\a<=8/\u=0/\D=b/\-2<=r/\r<=8:=by
   clear*-c fee f j g l h loss q o k m db;omega
  clear*-cap h loss f j g fee c k m w x n z v ss q
  by_cases ii:i=0<;>by_cases yy:y=0 <;>
   first | grind (liaSteps:=1400) -ring | interval_cases d<;>grind (liaSteps:=1900) -ring
 .have cap:a<=1/\D=b/\u=0/\-2<=4*d-3*r/\4*d-3*r<=2:=by
   clear*-c f j g l h loss o k db m;omega
  have p:(a+e-i-r)%2=0\/r+4*s<=a+e-i:=by
   by_cases t:a+e-i< r+4*s
   .exact Or.inl (n t)
   .exact Or.inr (le_of_not_gt t)
  clear n
  by_cases ii:i=0<;>by_cases yy:y=0 <;>
   first | grind (liaSteps:=1800) -ring | rcases ss with ns|ns|ns|ns<;>grind (liaSteps:=2400) -ring
end
section
lemma row48F(p:Rows)(g0:0<=g)(gg:g=G)(yy:y=j)(q:0<=b/\b<=i)(aj:e=1->y=(if 0<g then 1 else 0))(ar:l<=2*Z-o)(aq:l%2=y)(z0:0<=Z)(boost:b=1->(a=0\/0< m)->m+1<=k+2*i)(aD:i=0->m=0->a=3->h=1->Z=1->2<=k)(hn:0<=H)(hc:H+i<=1)(ex:0<=Ex)(aE:H<=Ex)(site:e=1->i=0->0< a->1<=Ex)(tp:0<=T+k+3*i)(ro:-π₀-1+e<=4*R)(ai:b=1->a=1->k= -2->0<=R)(ao:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)(ab:(k+2*a)%4=0)(ag:(R-T)%4=0)(go:(g-zd)%4=0)(al:(k+4*H-2*a-4*R)%8=0)(ah:(o+2*g-l-2*a-4*R)%8=0)(ay:0< Z->l=2*Z-o) :
  0<=12*k-l-13*Z+5*a+7*d-3*o-2*(a%2)+39*i-12*b+zd+3*R+H:=by
 subst G j;have hm:=p.plane;have hu:=p.plane_upper;have kd:=p.determinant;have hl:=p.companion;have ha:=p.leading;have hh:=p.middle;have n:0<=y/\y<=1:=by have:=p.source;omega
 have f:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have t:=p.second_factor;have hf:=p.factor;have ac:=p.wronskian
 have av (heavy:θ-m<(m+1)/2) :
   θ-m-i-a=2*R/\(y+m+i-a<=4*g\/m+e+(m+1)/2-2*d-1<=6*g):=by
  have aG:=p.polar heavy;refine ⟨aG,?_⟩;have hq:=p.second_wronskian;clear*-hq ao aG ac t
  by_cases x:0<θ-(m+1)/2-a-e+i
  .right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)<=θ-(m+1)/2-a-e+i+1:=by
    clear*-x;omega
   omega
  .left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear*-x;omega
   rw[c] at ao;omega
 have fac:a+h=4*d+3*y:=by clear*-hf t;omega
 have fee:a<=4*d+3*y+i:=by clear*-fac hh;omega
 have dd:-2*i<=2*d:=by clear*-fee ha f n;omega
 have kk:m-2*i<=k:=by clear*-kd;omega
 have pl:=p.polar_lower;have rl:-m-2*i-2*a<=4*R:=by clear*-pl hu hm;omega
 have low:0<=k+2*i-m:=by clear*-kk;omega
 have v:=p.denominator;have aA:a%2<=a:=by clear*-ha;omega
 have aC:-i<=o:=by clear*-fee n t f ha;omega
 by_contra! bad
 have br:12*k-15*Z+5*a+3*d-2*y-2*(a%2)+39*i-12*b+zd+3*R+H<0:=by
  clear*-bad ar t;omega
 have gv:g%4<=zd:=by clear*-go v;omega
 have yi:e=1->(y=0/\g=0)\/(y=1/\0< g):=by
  intro he;have:=aj he;clear*-this g0
  split at this<;>omega
 have x:0< Z:=by
  by_contra! h
  have aw:m=0/\k=0/\i=0/\a=0/\y=1/\d=0/\R=0/\Z=0/\zd<=1:=by
   clear*-br hm kk ha dd f q aA ab boost fee n rl v hn ai kd h;grind (liaSteps:=1200) -ring
  clear*-aw ar bad t go ah q v hn;omega
 have hp:=p.quartic;have ft:=p.fourth;obtain ⟨h1,h2⟩:=p.second_companion x;have h4:4*Z<=π₀+1-y:=by clear*-h2 ft v n;omega
 have cc:π₀<=2*m+a+3*i\/π₀=4*m+4*i-e:=by clear*-hp hm hh;omega
 have am (mm:m=0):-a-3*i-1+e<=4*R:=by
  clear*-ro hp mm f hh ha;omega
 have af:=p.parity37;have eq:=ay x
 have right:Z+g<=-T:=by
  rcases le_max_iff.mp h1 with h|h
  .exfalso
   have rate:4*Z<=2*m+a+3*i+1-y\/Z<=m+i:=by clear*-cc h4 f n;omega
   exact uCa6 hm f ha n fee q v hn hc ab kd am rl ai boost br al ah go t eq h x rate
  .clear*-h;omega
 have ap:m=0 -> -i<=T->False:=by
  intro m0 tl
  have aB:i=1/\e=1/\Z=1/\g=0/\y=0/\T= -1:=by
   clear*-right m0 tl f g0 yi x;by_cases eq:i=1<;>omega
  clear*-aB br low q ha fee ai ab ag boost rl hn v m0;grind (liaSteps:=1100) -ring
 rcases cc with aa|mm
 .have c4:4*Z<=2*m+a+3*i+1-y:=by clear*-h4 aa;omega
  have au:4*m+4*i-e<=2*m+a+3*i:=by clear*-aa hp;omega
  have cap:m=0/\k= -2/\i=1:=by
   have az:48*(k+2*i-m-b)+15*m+9*i-a+12*d+7*y-15-8*(a%2)+4*zd+4*H<0:=by
    clear*-br c4 rl;omega
   have m0:m=0:=by
    by_contra mn
    have db:b<=k+2*i-m:=by clear*-boost mn hm f q low;grind -ring
    clear*-az db mn hm f q fee au kd n v hn ha;grind (liaSteps:=700) -ring
   have ax:=am m0
   have w:48*k+2*a+12*d+7*y-18+3*e+102*i-48*b-8*(a%2)<0:=by
    clear*-ax c4 br m0 v hn;omega
   have kc:k<=0:=by clear*-w f q fee n ha;omega
   have ke:k=0\/k= -2/\i=1:=by clear*-kc f ab kd m0;omega
   rcases ke with ke|ke
   .have ae:a%2=0:=by clear*-ke ab;omega
    have i0:i=0:=by clear*-ke ae w f q fee n ha;omega
    have ad:4<=a/\1<=d:=by clear*-i0 m0 ae x c4 fee n;omega
    clear*-i0 ad w ke ae f q n;omega
   .exact ⟨m0,ke⟩
  exact ap cap.1 (by clear*-tp cap;omega)
 .have aF:Z<=m+i:=by clear*-h4 mm f n;omega
  have tl:-m-i<=T:=by clear*-mm ft f;omega
  have hg:Z+g<=m+i:=by clear*-right tl;omega
  by_cases heavy:θ-m<(m+1)/2
  .obtain ⟨pp,cut⟩:=av heavy
   have m0:0< m:=by clear*-hu heavy;omega
   let r:=m-4*g;let s:=g%4;let D:=k+2*i-m;let u:=T+m+i
   have bt:b=1->0< D:=by
    intro h;have h1:=boost h (.inr m0);unfold D;clear*-h1;omega
   have cu:r<=a-y-i\/3*r<=4*d+2-2*e:=by unfold r;clear*-cut;omega
   have se:0<=s/\s<=3:=by unfold s;clear*-g;omega
   have du:0<=D/\0<=u:=by unfold D u;clear*-low tl;omega
   have ev:(r+D-2*i+2*a)%4=0:=by unfold r D;clear*-ab;omega
   have fl:(6*s+r+2*d+y+i-a-2*u)%8=0:=by
    unfold s r u;clear*-pp ag t ac;omega
   have pm:a+e-i< r+4*s->(a+e-i-r)%2=0:=by
    have sg:4*s<=4*g:=by unfold s;clear*-g0;omega
    intro lt;have h:=af m0 (by unfold r at lt;clear*-sg lt;omega)
    unfold r;clear*-h;omega
   have nd:e=1->y=0->s=0/\0< r:=by
    intro ee yy;have z:g=0:=by have:=aj ee;clear*-this yy g0;split at this<;>omega
    unfold r s;clear*-z m0;omega
   have an:(3*r+D+4*H-4*d-2*y)%8=0:=by
    unfold r D;clear*-pp al ac t;omega
   apply uCNc ha fee f n q bt cu se du ev fl pm nd ⟨hn,hc⟩ an;unfold r s D u;clear*-br gv right pp t ac;omega
  .have r0:(m+1)/2-i<=a+2*R:=by clear*-pl heavy;omega
   have m0:0< m:=by
    by_contra! z
    exact ap (by clear*-z hm;omega) (by clear*-z tl;omega)
   have np:b<=k+2*i-m:=by clear*-boost f q m0 low;by_cases bb:b=1<;>omega
   have nn:24*g+7*a-7*y-4*(a%2)-3*i-24*b+2*zd+24*(k+2*i-m)+2*H<0:=by
    clear*-hg ac t heavy r0 br;omega
   have cap:g=0/\a<=1/\k+2*i-m=b/\Z=m+i/\T= -m-i:=by
    clear*-nn hg right tl hm f ha n t ac heavy r0 br g0 x np hn v;omega
   have aq:(y+m+i-a)%2=0:=by
    clear*-cap t ag ah eq;omega
   have ak:y=1/\a=1/\e=0/\i=0/\b=0/\m%2=0:=by
    have pm:=af m0;clear*-nn cap f n ha q ab aq yi v hn m0 pm;grind (liaSteps:=700) -ring
   have contr:=af m0 (by clear*-ak m0;omega)
   clear*-ak contr;omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 600000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
private lemma low49F(fee:a<=4*d+3*y+i)(c:0<=i/\i<=e/\e<=1)(f:0<=y/\y<=1)(q:0<=m)(n:0<=H)(r:m-2*i<=k)(g:(k+2*a)%4=0)(o:4*Z<=2*m+a+3*i+1-y)(l:9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0):False:=by
 have cap:3*m+9*(k+2*i-m)<3*(a%2)+3-3*i:=by omega
 have b:m=0/\k= -2*i:=by clear*-cap r c q g;omega
 have t:(a+3*i)%2=0:=by clear*-g b;omega
 have j:4*Z<=a+3*i:=by clear*-o t b f;omega
 have h:a%2=i:=by clear*-t c;omega
 have s:(a+3*i)%4=0:=by
  clear*-l c fee f j b h n
  by_contra nx
  have:=show 4*Z+1<=a+3*i by omega
  omega
 have p:a<=4*d+i:=by clear*-fee f s;omega
 clear*-l j h p n b;omega
private lemma uCXG(n:0<=a)(fee:a<=4*d+3*y+i)(o:0<=i/\i<=e/\e<=1)(g:0<=y/\y<=1)(p:0<=m)(q:0<=H)(j:m-2*i<=k)(s:(k+2*a)%4=0)(z:Z<=m+i)(f:Z<=-R)(c:-m-2*i-2*a<=4*R)(r:(k+4*H-2*a-4*R)%8=0)(b:9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0):False:=by
 have cap:4*d-3*(a%2)+3*i+9*(k+2*i-m)+3*H<0:=by clear*-z f c b;omega
 have t:0<=d:=by
  by_contra! h
  have:a=0/\i=1:=by clear*-n fee g o h;omega
  clear*-this fee p j q g b f c;omega
 have l:d=0/\a%2=1/\i=0/\H=0/\k=m:=by clear*-cap j o q t;omega
 have v:m=2/\a=3:=by clear*-l j s b fee g p n f c;omega
 clear*-l v r b f c;omega
private lemma uD0J(r:0<=a)(fee:a<=4*d+3*y+i)(h:0<=i/\i<=e/\e<=1)(v:0<=y/\y<=1)(t:0<=m)(j:0<=H)(l:m-2*i<=k)(c:(k+2*a)%4=0)(w:0< m->a+e-i< m->(a+e-i-m)%2=0)(n:(k+4*H-2*a-4*R)%8=0)(s:Z+g<=m+i)(cut:((m-4*g<=a-y-i)/\2*R=2*d+y+2*g-m-i-a)\/3*(m-4*g)<=4*d+2-2*e)(p:9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0):False:=by
 have f:9*(k+2*i-m)-3*(m-4*g)+2*a+4*d-3*(a%2)+i+3*H<0:=by clear*-p s;omega
 rcases cut with ⟨le,eq⟩|le
 .have b:i=0/\a%2=1/\H=0/\k=m/\m-4*g=a-y :=
   by clear*-le f l h fee j;omega
  have o:y=1/\a=4*d+3:=by clear*-le f b c fee v;omega
  clear*-n b o eq;omega
 .have b:i=0/\H=0/\k=m/\a=1/\e=0/\3*(m-4*g)=4*d+2:=by
   clear*-le f l h r j c;have x:k=m-2*i/\H=0/\a<=1:=by omega
   by_cases z:a=0<;>by_cases q:i=0<;>omega
  have mm:2<=m:=by clear*-t b c;omega
  have:=w (by omega) (by omega)
  clear*-this b c;omega
lemma row49F(p:Rows)(g0:0<=g)(gg:g=G)(yy:y=j)(bs:0<=b/\b<=i)(ad:e=1->y=(if 0<g then 1 else 0))(ag:l<=2*Z-o)(ao:l%2=y)(z0:0<=Z)(boost:b=1->a=0->m+1<=k+2*i)(al:i=0->m=0->a=3->h=1->Z=1->2<=k)(v:0<=H)(hc:H+i<=1)(ex:0<=Ex)(am:H<=Ex)(site:e=1->i=0->0< a->1<=Ex)(tp:0<=T+k+3*i)(ro:-π₀-1+e<=4*R)(an:b=1->a=1->k= -2->0<=R)(ae:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)(t:(k+2*a)%4=0)(ai:(R-T)%4=0)(go:(g-zd)%4=0)(z:(k+4*H-2*a-4*R)%8=0)(ak:(o+2*g-l-2*a-4*R)%8=0)(aj:0< Z->l=2*Z-o) :
  0<=9*k-l-10*Z+2*a+4*d-o-3*(a%2)+31*i+3*H:=by
 subst G j;have ha:=p.leading;have hh:=p.middle;have hf:=p.factor;have x:=p.second_factor;have n:=p.plane;have hu:=p.plane_upper;have kd:=p.determinant;have hl:=p.companion;have ac:=p.wronskian;have hq:=p.second_wronskian;have s:=p.denominator;have hp:=p.quartic;have ft:=p.fourth;have pl:=p.polar_lower;have po:=p.polar;have bo:=p.leading_odd;have pc:=p.second_companion;have pe:=p.parity37;have f:0<=y/\y<=1:=by have:=p.source;clear*-this;omega
 have hi:0<=i/\i<=e/\e<=1:=by have:=p.site;clear*-this;omega
 have fac:a+h=4*d+3*y:=by clear*-hf x;omega
 have fee:a<=4*d+3*y+i:=by clear*-fac hh;omega
 have dd:-i<=d:=by clear*-fee ha hi f;omega
 have w:m-2*i<=k:=by clear*-kd;omega
 have az:a%2<=a:=by clear*-ha;omega
 have ah:a%2<=d+y+i:=by clear*-fee ha hi f;omega
 have rl:-m-2*i-2*a<=4*R:=by clear*-pl hu n;omega
 have h4:0< Z->4*Z<=π₀+1-y:=by
  intro r;have:=(pc r).2;clear*-this ft s f;omega
 have ab:4*Z<=π₀+1-y:=by
  by_cases s:0< Z
  .exact h4 s
  .clear*-s hp f ha hi;omega
 by_contra! bad
 have ba:9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0:=by
  clear*-bad ag;omega
 have sq:π₀<=2*m+a+3*i\/π₀=4*m+4*i-e:=by clear*-n hh hp;omega
 rcases sq with light|heavy
 .exact low49F fee hi f n v w t (by clear*-ab light;omega) ba
 have tt:-m-i<=T:=by clear*-ft heavy hi;omega
 have af:Z<=m+i:=by clear*-ab heavy hi f;omega
 have r:0< Z:=by
  clear*-ba w ha n hi v fee f dd t
  by_cases ii:i=0<;>by_cases aa:a=1<;>omega
 have hg:Z+g<=m+i:=by
  rcases le_max_iff.mp (pc r).1 with h|h
  .exact (uCXG ha fee hi f n v w t af (by clear*-h s;omega) rl z ba).elim
  .clear*-h tt;omega
 apply uD0J ha fee hi f n v w t pe z hg _ ba
 by_cases q:θ-m<(m+1)/2
 .have eq:=po q
  clear*-ae hq ac x eq
  by_cases r:0<θ-(m+1)/2-a-e+i
  .right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)<=θ-(m+1)/2-a-e+i+1:=by
    clear*-r;omega
   omega
  .left;omega
 .right
  have eg:e=1->y=1->0< g:=by
   intro ee yy;have:=ad ee;clear*-this yy;split at this<;>omega
  clear*-eg hi f x ac g0 q
  by_cases ee:e=1<;>by_cases yy:y=1<;>omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma row50F(p:Rows)(g0:0<=g)(gg:g=G)(yy:y=j)(t:0<=b/\b<=i)(al:e=1->y=(if 0<g then 1 else 0))(aj:l<=2*Z-o)(aE:l%2=y)(z0:0<=Z)(boost:b=1->(a=0\/0< m)->m+1<=k+2*i)(ag:i=0->m=0->a=3->h=1->Z=1->2<=k)(hn:0<=H)(hc:H+i<=1)(ex:0<=Ex)(aB:H<=Ex)(site:e=1->i=0->0< a->1<=Ex)(tp:0<=T+k+3*i)(ro:-π₀-1+e<=4*R)(aD:b=1->a=1->k= -2->0<=R)(ap:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)(ac:(k+2*a)%4=0)(ar:(R-T)%4=0)(go:(g-zd)%4=0)(ai:(k+4*H-2*a-4*R)%8=0)(af:(o+2*g-l-2*a-4*R)%8=0)(au:0< Z->l=2*Z-o) :
  0<=17*k-l-20*Z+5*a+10*d-3*o-3*(a%2)+56*i-8*b+zd+2*R+4*H:=by
 have aC:=row48F p g0 gg yy t al aj aE z0 boost ag hn hc ex aB site tp ro aD ap ac ar go ai af au;have aw:=row49F p g0 gg yy t al aj aE z0 (fun u v=>boost u (.inl v)) ag hn hc ex aB site tp ro aD ap ac ar go ai af au
 subst G j;have ha:=p.leading;have hh:=p.middle;have hf:=p.factor;have ho:=p.second_factor;have hm:=p.plane;have hu:=p.plane_upper;have kd:=p.determinant;have hl:=p.companion;have av:=p.wronskian;have hq:=p.second_wronskian;have s:=p.denominator;have hp:=p.quartic;have ft:=p.fourth;have pl:=p.polar_lower;have po:=p.polar;have bo:=p.leading_odd;have pc:=p.second_companion;have pe:=p.parity37;have f:0<=y/\y<=1:=by have:=p.source;clear*-this;omega
 have hi:0<=i/\i<=e/\e<=1:=by have:=p.site;clear*-this;omega
 have fac:a+h=4*d+3*y:=by clear*-hf ho;omega
 have fee:a<=4*d+3*y+i:=by clear*-fac hh;omega
 have dd:-i<=d:=by clear*-fee ha hi f;omega
 have kk:m-2*i<=k:=by clear*-kd;omega
 have az:a%2<=a:=by clear*-ha;omega
 have rl:-m-2*i-2*a<=4*R:=by clear*-pl hu hm;omega
 have h4:0< Z->4*Z<=π₀+1-y:=by
  intro z;have:=(pc z).2;clear*-this ft s f;omega
 have aq:4*Z<=π₀+1-y:=by
  by_cases s:0< Z
  .exact h4 s
  .clear*-s hp f ha hi;omega
 by_contra! neg
 have ab:17*k-22*Z+5*a+6*d-2*y-3*(a%2)+56*i-8*b+zd+2*R+4*H<0:=by
  clear*-neg aj ho;omega
 have z:0< Z:=by
  by_contra! z1
  have low:k=m/\m=0/\i=0/\d=0/\a=0/\R=0/\zd<=1/\y=1:=by
   clear*-z1 z0 ab rl kk t f hi s hn ha az fee hm ac;omega
  clear*-z1 z0 low go af ho neg aj t s hn;omega
 have lz:=au z
 have owe:8*k-10*Z+3*a+2*d-2*y+25*i-8*b+zd+2*R+H<0:=by
  clear*-neg aw ho;omega
 have od:a%2<=1:=by omega
 have ax:m+b<=k+2*i\/m=0:=by clear*-hm hi t boost kk;omega
 have sq:π₀<=2*m+a+3*i\/π₀=4*m+4*i-e:=by clear*-hm hh hp;omega
 by_cases ae:π₀<=2*m+a+3*i
 .have mz:m=0/\k= -2*i:=by
   have cap:34*(k-m+2*i)+10*m+4*d+6*i-16*b+y+e<18:=by
    clear*-ab ro aq ae fee s hn od;omega
   clear*-cap kk ax hm t hi f dd ac;omega
  have ev:a%2=i/\(a+3*i)%2=0:=by clear*-ac mz hi;omega
  have ad:4*Z=a+3*i:=by
   have ce:4*Z<=a+3*i:=by clear*-ae aq mz f ev;omega
   by_contra ne
   have ag:4*Z+2<=a+3*i:=by clear*-ne ce ev;omega
   have dn:d>=0:=by clear*-z ag fee hi f;omega
   clear*-ag dn ab ro ae mz ev s hn t hi f fee;omega
  have ak:-Z<=R/\-Z<=T:=by clear*-ad ae mz ro ft hi;omega
  have ah:Z<=d+i:=by clear*-ad fee f;omega
  have il:i=1/\H=0:=by
   clear*-ad z ah mz ev ak ab s hn hi t f hc;omega
  have cp:g%4=0/\(R+Z)%4=0:=by
   have:=(pc z).1;clear*-this ar go ak g0 s;omega
  have an:Z%2=1/\y=0/\(2*d+Z+3)%4=0:=by
   clear*-ad il mz cp af ai f ho lz;omega
  have b1:b=1:=by clear*-an ab il mz ev ad ah ak cp s z t;omega
  have rr:R= -Z/\d<=3:=by
   clear*-an ab il mz ev ad ah ak cp s z b1;omega
  have dn:0<=d:=by clear*-ah il z;omega
  clear*-rr an il mz ev ad ah z ab s aC ho lz b1 dn;have du:=rr.2
  interval_cases d<;>omega
 have ao:=sq.resolve_left ae;have tt:-m-i<=T:=by clear*-ao ft hi;omega
 have zz:Z<=m+i:=by clear*-ao aq hi f;omega
 have pm:0< m:=by clear*-ae ao hm hi ha;omega
 have sk:=ax.resolve_right (ne_of_gt pm)
 have hg:Z+g<=m+i:=by
  rcases le_max_iff.mp (pc z).1 with r|r
  .have br:m+28*(m+i-Z)+6*i+18*b+34*(k-m+2*i-b)+5*(4*R+m+2*i+2*a)+
      12*d+18*zd+8*H<10:=by
    clear*-ab r od f;omega
   have n:0<=d:=by
    by_contra! h
    have a0:a=0:=by clear*-fee ha h hi f;omega
    clear*-a0 br zz sk dd s hn rl hi t pm r z h;omega
   have ay:d=0/\Z=m+i/\H=0/\k=m-2*i/\zd=0/\4*R+m+2*i+2*a<=1/\a<=3+i:=by
    clear*-br zz sk s hn rl hi t pm n fee f ac;omega
   have eq:m=2/\R= -m-i/\a=3+i:=by
    clear*-ay r pm rl ac hi;omega
   clear*-eq ay ai;omega
  .clear*-r tt;omega
 let w:=4*R+m+2*i+2*a;have wn:0<=w:=by unfold w;clear*-rl;omega
 have pr:(2*m<=w/\3*m<=4*d+2*y+4*g)\/4*d+2*y+4*g=m+w:=by
  unfold w
  by_cases q:θ-m<(m+1)/2
  .have eq:=po q
   right;clear*-eq av ho;omega
  .left;clear*-q pl ho av;omega
 have sx:4*d+4*y-4*g-2*a-w+m+2*i<=0\/2*y-8*g-w+2*m+2*e-2<=0:=by
  unfold w;clear*-ap hq av ho
  by_cases z:0<θ-(m+1)/2-a-e+i
  .right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)<=θ-(m+1)/2-a-e+i+1:=by
    clear*-z;omega
   omega
  .left;omega
 have aH:0<=12*k-15*Z+5*a+3*d-2*y-2*(a%2)+39*i-12*b+zd+3*R+H:=by
  clear*-lz aC ho;omega
 have aF:0<=9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H:=by
  clear*-lz aw;omega
 have aA:4+4*d+4*g+2*(a%2)<=m+2*a+w:=by
  unfold w;clear*-aF aH ab hg sk hn t;omega
 have cap:34*(k-m+2*i-b)+44*(m+i-g-Z)+18*b+44*g+8*a+12*d+w <
    11*m+2*i+4*y+6*(a%2):=by
  unfold w;clear*-ab s hn;omega
 rcases pr with small|eqm
 .have eq:k=m-2*i/\g=0/\Z=m+i/\a<=1:=by
   clear*-cap small sk hg ha az t hi f g0
   by_cases aa:2<=a<;>omega
  have y1:y=1:=by
   clear*-eq cap aA small sk hi f ha t;omega
  have e0:e=0/\i=0:=by
   by_contra x
   have:=al (by clear*-x hi;omega)
   clear*-this y1 eq;split at this<;>omega
  have am:a=1/\m>=2/\m%2=0:=by
   clear*-eq e0 af ac ho lz y1 pm ha;omega
  have:=pe pm (by clear*-e0 am;omega)
  clear*-this am e0;omega
 rcases sx with small|large
 .have mg:m-4*g<=a-y-i:=by clear*-small eqm;omega
  have lo:y=1/\a=4*d+3+i/\k=m-2*i+b/\Z=m+i-g/\m-4*g=a-y-i/\H=0:=by
   unfold w at eqm;clear*-owe eqm mg sk hg fee s hn f;omega
  have aG:0<=3*i+9*b-3*(a%2)/\3*i+9*b-3*(a%2)<1:=by
   unfold w at eqm;clear*-lo eqm aF ab s;omega
  clear*-lo aG t hi;omega
 .have ea:a<=1:=by
   clear*-cap eqm large hg sk ha g0 t hi f od;omega
  clear*-ea aA eqm f ha;omega
