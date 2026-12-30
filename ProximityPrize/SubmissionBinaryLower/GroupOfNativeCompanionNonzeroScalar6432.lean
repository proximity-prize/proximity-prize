import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import Mathlib.Tactic.IntervalCases
import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
set_option Elab.async false
set_option linter.all false
section _Merged_AlphaRow682
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma uAly (p:Rows)(bs:0<= b/\b<= i)(g0:0<= g)(gg:g=G)(yy:y=j)(aj:e=1 -> y=(if 0< g then 1 else 0)/\j=(if 0< G then 1 else 0))(am:l<=2*Z-o)(al:l%2=y)(z0:0<= Z)(boost:b=1 -> a=0 -> m+1<= k+2*i)(ak:i=0 -> m=0 -> a=3 -> h=1 -> Z=1 -> 2<= k)(ke:k%2=0)(v:ℤ)(ad:(R+T)%2=0)(gd:g-zd-(g-zd)%2<=v) :
  0<=k-2*Z+a+2*d-a%2+6*i-2*b+4*zd+2*v:=by
 subst G j;have hm:=p.plane;have hu:=p.plane_upper;have kd:=p.determinant;have hl:=p.companion;have ha:=p.leading;have hh:=p.middle;have q:0<= y/\y<=1:=by have:=p.source;omega
 have n:0<= i/\i<=1:=by have:=p.site;omega
 have r:=p.second_factor;have hf:=p.factor;have x:=p.wronskian
 have ai (heavy:θ-m<(m+1)/2) :
   θ-m-i-a=2*R/\(y+m+i-a<=4*g\/m+i+(m+1)/2-2*d-1<=6*g):=by
  have ag:=p.polar heavy;refine ⟨ag,?_⟩;have hq:=p.second_wronskian;have lead:=p.leading_odd;clear*-hq lead ag x r
  by_cases s:0<θ-(m+1)/2-a
  .right
   have c:2*((max 0 (θ-(m+1)/2-a)+1)/2)<=θ-(m+1)/2-a+1:=by
    clear*-s;omega
   omega
  .left
   have c:(max 0 (θ-(m+1)/2-a)+1)/2=0:=by clear*-s;omega
   rw[c] at lead;omega
 have fac:a+h=4*d+3*y:=by clear*-hf r;omega
 have fee:a<=4*d+3*y+i:=by clear*-fac hh;omega
 have dd : -2*i<=2*d:=by clear*-fee ha n q;omega
 have kk:m-2*i<=k:=by clear*-kd;omega
 have pl:=p.polar_lower;have rl : -m-2*i-2*a<=4*R:=by clear*-pl hu hm;omega
 have ft:=p.fourth;have hp:=p.quartic
 have lower:4*Z<=π₀+1-y:=by
  by_cases z:0< Z
  .have t:=p.denominator
   obtain ⟨_,ll⟩:=p.second_companion z;clear*-ll ft t q;omega
  .clear*-z hp ha n q;omega
 have cc:π₀=a+3*i\/π₀=4*m+4*i-e\/π₀=2*m+a+2*i-h:=by clear*-hp;omega
 have aa:0<=4*zd+2*v:=by
  have t:=p.denominator;clear*-gd g0 t;omega
 rcases cc with eq|eq|eq
 .rw[eq] at lower
  clear*-lower n q ha fee hm kk bs aa;omega
 .have he:i<= e/\e<=1:=by have:=p.site;omega
  have tl : -m-i<=T:=by clear*-eq he n ft;omega
  by_cases s:0< Z
  .have t:=p.denominator
   obtain ⟨u,_⟩:=p.second_companion s;have cases:Z<=-R\/Z<=-g-T:=by clear*-t u;omega
   rcases cases with hr|hg
   .clear*-hr hm n q ha fee dd rl kk bs aa
    omega
   .have gL:2*g-2<=4*zd+2*v:=by clear*-gd t;omega
    have zy:Z <= m+i-g:=by clear*-hg tl;omega
    by_cases heavy:θ-m<(m+1)/2
    .obtain ⟨pp,f⟩:=ai heavy
     by_contra bad
     have ae:2*d+2*(i-b)+2*(T+m+i)+2*(zd+1-(g-zd)%2)+
       (a-a%2)+(k+2*i-m)+(4*g-m)<=0:=by
      clear*-gd hg bad ke;omega
     have af:a%2<=a:=by clear*-ha;omega
     have oi:a%2<=o+i:=by
      clear*-r fee ha n q
      by_cases w:a=0<;>omega
     have odd:g%2=1/\m%2=0/\T=-m-i/\b=i/\k+2*i=m:=by
      have ah:T+m+i=0/\zd+1-(g-zd)%2=0/\i-b=0/\k+2*i-m=0:=by
       clear*-ae oi r tl bs kk f af dd n q t;rcases f with f|f<;>omega
      clear*-ah t ke;omega
     obtain ⟨odd,mm,te,bi,km⟩:=odd;have s:a=0 -> i=0:=by clear*-bi km boost n;omega
     have ac:2*d+(a-a%2)+(4*g-m)<=0:=by
      clear*-ae km te bi t;omega
     clear*-ac pp f odd mm te s fee ad n q ha r x oi dd af;rcases f with f|f
     .have ab:o+i=a%2/\4*g-m=y+i-a:=by
       clear*-f ac oi r;omega
      have oy:o=y:=by clear*-ab r n q fee s ha;omega
      clear*-ab oy pp x odd mm te ad;omega
     .have ab:4*g-m = -2*d/\a=a%2:=by
       clear*-ac f dd n af mm;omega
      have oy:y+i=a:=by
       clear*-ab pp r x mm q n s;omega
      clear*-ab oy pp r x odd mm te ad;omega
    .clear*-heavy zy gL aa kd fee r x g0 bs ha n q
     omega
  .clear*-s hm n ha kk bs aa dd
   omega
 .rw[eq] at lower
  clear*-lower n q ha fee fac kk ke bs aa;omega
lemma rowQuotient (p:Rows)(bs:0<= b/\b<= i)(g0:0<= g)(gg:g=G)(yy:y=j)(af:e=1 -> y=(if 0< g then 1 else 0)/\j=(if 0< G then 1 else 0))(am:l<=2*Z-o)(al:l%2=y)(z0:0<= Z)(boost:b=1 -> a=0 -> m+1<= k+2*i)(ak:i=0 -> m=0 -> a=3 -> h=1 -> Z=1 -> 2<= k)(s:k%2=0)(v:ℤ)(aj:(R+T)%2=0)(gd:g-zd-(g-zd)%2<=v) :
  0<=8*k-12*Z+3*a+6*d+o-2*(a%2)+31*i-4*b+8*zd+4*v:=by
 have ah:=uAly p bs g0 gg yy af am al z0 boost ak s v aj gd;subst G j;have x:=p.plane;have hu:=p.plane_upper;have kd:=p.determinant;have hl:=p.companion;have ha:=p.leading;have hh:=p.middle;have r:0<= y/\y<=1:=by have:=p.source;omega
 have n:0<= i/\i<=1:=by have:=p.site;omega
 have q:=p.second_factor;have hf:=p.factor;have ab:=p.wronskian
 have ai (heavy:θ-m<(m+1)/2) :
   θ-m-i-a=2*R/\(y+m+i-a<=4*g\/m+i+(m+1)/2-2*d-1<=6*g):=by
  have ae:=p.polar heavy;refine ⟨ae,?_⟩;have hq:=p.second_wronskian;have lead:=p.leading_odd;clear*-hq lead ae ab q
  by_cases w:0<θ-(m+1)/2-a
  .right
   have c:2*((max 0 (θ-(m+1)/2-a)+1)/2)<=θ-(m+1)/2-a+1:=by
    clear*-w;omega
   omega
  .left
   have c:(max 0 (θ-(m+1)/2-a)+1)/2=0:=by clear*-w;omega
   rw[c] at lead;omega
 have fac:a+h=4*d+3*y:=by clear*-hf q;omega
 have fee:a<=4*d+3*y+i:=by clear*-fac hh;omega
 have dd : -2*i<=2*d:=by clear*-fee ha n r;omega
 have t:m-2*i<=k:=by clear*-kd;omega
 have pl:=p.polar_lower;have rl : -m-2*i-2*a<=4*R:=by clear*-pl hu x;omega
 have ft:=p.fourth;have hp:=p.quartic
 have lower:4*Z<=π₀+1-y:=by
  by_cases z:0< Z
  .have hz:=p.denominator
   obtain ⟨_,ll⟩:=p.second_companion z;clear*-ll ft hz r;omega
  .clear*-z hp ha n r;omega
 have cc:π₀=a+3*i\/π₀=4*m+4*i-e\/π₀=2*m+a+2*i-h:=by clear*-hp;omega
 have aa:0<=4*zd+2*v:=by
  have hz:=p.denominator;clear*-gd g0 hz;omega
 rcases cc with eq|eq|eq
 .rw[eq] at lower
  clear*-lower n r ha fee x t bs aa q s boost;omega
 .have he:i<= e/\e<=1:=by have:=p.site;omega
  have tl : -m-i<=T:=by clear*-eq he n ft;omega
  by_cases w:0< Z
  .have hz:=p.denominator
   obtain ⟨u,_⟩:=p.second_companion w;have cases:Z<=-R\/Z<=-g-T:=by clear*-hz u;omega
   rcases cases with hr|hg
   .have zm:Z<= m+i:=by clear*-lower eq he n r;omega
    clear*-hr zm x n r ha fee dd rl t bs aa q s boost
    by_cases dp:0< d
    .omega
    by_cases dn:d<0
    .by_cases b1:b=1
     .have a0:a=0:=by omega
      have b':=boost b1 a0;omega
     .omega
    by_cases y0:y=0<;>omega
   .have gL:2*g-2<=4*zd+2*v:=by clear*-gd hz;omega
    have zy:Z <= m+i-g:=by clear*-hg tl;omega
    by_cases ac:k= -2
    .have ad:i=1/\m=0/\g=0/\Z=1:=by clear*-ac t n x zy g0 w;omega
     have ag:0<= d:=by clear*-ad hu ab q r;omega
     clear*-ad ag boost ac aa q r ha bs
     by_cases b1:b=1
     .have ap:0< a:=by omega
      omega
     .omega
    suffices bound:0<=6*k-8*Z+a+4*d+y+19*i by
     linarith only[ah,bound,q]
    by_cases heavy:θ-m<(m+1)/2
    .obtain ⟨pp,f⟩:=ai heavy
     clear*-pp f s q fee ab ha n r t zy;rcases f with f|f
     .omega
     have cap : -1<=6*k-8*Z+a+4*d+y+19*i:=by
      clear*-f fee ha n t zy;omega
     by_cases km:k=m-2*i
     .have odd:(a+y+i)%2=0:=by clear*-pp km ab q s;omega
      clear*-odd cap;omega
     .omega
    .clear*-heavy zy t fee q ab g0 ha n r s x w ac
     by_cases i0:i=0<;>omega
  .clear*-w x n ha t bs aa dd q r boost s fee
   omega
 .rw[eq] at lower
  clear*-lower n r ha fee fac t s bs aa q boost x;omega
set_option maxHeartbeats 6500000 in
lemma uBkI (p:Rows)(s:0<=b/\b <= i)(g0:0<=g)(gg:g=G)(yy:y=j)(ah:e=1 -> y=(if 0<g then 1 else 0)/\j=(if 0<G then 1 else 0))(aa:l<=2*Z-o)(am:l%2=y)(z0:0<=Z)(boost:b=1 -> a=0 -> m+1<=k+2*i)(af:i=0 -> m=0 -> a=3 -> h=1 -> Z=1 -> 2<=k)(t:k%2=0)(v:ℤ)(al:(R+T)%2=0)(gd:g-zd-(g-zd)%2  <=  v) :
  0<=37*k-6*l-38*Z+7*a+14*d-a%2+124*i-4*b+4*zd+2*v:=by
 have aj:=uAly p s g0 gg yy ah aa am z0 boost af t v al gd;subst G j;have hm:=p.plane;have hu:=p.plane_upper;have kd:=p.determinant;have hl:=p.companion;have ha:=p.leading;have hh:=p.middle;have r:0<=y/\y<=1:=by have:=p.source;omega
 have n:0 <= i/\i<=1:=by have:=p.site;omega
 have q:=p.second_factor;have hf:=p.factor;have ac:=p.wronskian
 have ak (heavy:θ-m<(m+1)/2) :
   θ-m-i-a=2*R/\(y+m+i-a<=4*g\/m+i+(m+1)/2-2*d-1<=6*g):=by
  have ag:=p.polar heavy;refine ⟨ag,?_⟩;have hq:=p.second_wronskian;have lead:=p.leading_odd;clear*-hq lead ag ac q
  by_cases x:0<θ-(m+1)/2-a
  .right
   have c:2*((max 0 (θ-(m+1)/2-a)+1)/2)  <=  θ-(m+1)/2-a+1:=by
    clear*-x;omega
   omega
  .left
   have c:(max 0 (θ-(m+1)/2-a)+1)/2=0:=by clear*-x;omega
   rw[c] at lead;omega
 have fac:a+h=4*d+3*y:=by clear*-hf q;omega
 have fee:a  <=  4*d+3*y+i:=by clear*-fac hh;omega
 have dd : -2*i  <=  2*d:=by clear*-fee ha n r;omega
 have w:m-2*i  <=  k:=by clear*-kd;omega
 have pl:=p.polar_lower;have rl : -m-2*i-2*a  <=  4*R:=by clear*-pl hu hm;omega
 have ft:=p.fourth;have hp:=p.quartic
 have lower:4*Z  <=  π₀+1-y:=by
  by_cases z:0< Z
  .have hz:=p.denominator
   obtain ⟨_,ll⟩:=p.second_companion z;clear*-ll ft hz r;omega
  .clear*-z hp ha n r;omega
 have cc:π₀=a+3*i\/π₀=4*m+4*i-e\/π₀=2*m+a+2*i-h:=by clear*-hp;omega
 have ab:0<=4*zd+2*v:=by
  have hz:=p.denominator;clear*-gd g0 hz;omega
 rcases cc with eq|eq|eq
 .rw[eq] at lower
  clear*-lower n r ha fee hm w s ab q t boost aa af fac
  by_cases ix:i=0<;>by_cases yy:y=0<;>omega
 .have he:i<=e/\e<=1:=by have:=p.site;omega
  have tl : -m-i  <=  T:=by clear*-eq he n ft;omega
  by_cases x:0< Z
  .have hz:=p.denominator
   obtain ⟨u,_⟩:=p.second_companion x;have cases:Z <= -R\/Z <= -g-T:=by clear*-hz u;omega
   rcases cases with hr|hg
   .have zm:Z <= m+i:=by clear*-lower eq he n r;omega
    clear*-hr zm hm n r ha fee dd rl w s ab q t boost aa
    by_cases dp:0< d
    .omega
    by_cases dn:d<0
    .by_cases b1:b=1
     .have a0:a=0:=by omega
      have b':=boost b1 a0;omega
     .omega
    by_cases y0:y=0<;>omega
   .have gL:2*g-2  <=  4*zd+2*v:=by clear*-gd hz;omega
    have zy:Z  <=  m+i-g:=by clear*-hg tl;omega
    by_cases ad:k= -2
    .have ae:i=1/\m=0/\g=0/\Z=1:=by clear*-ad w n hm zy g0 x;omega
     have ai:0<=d:=by clear*-ae hu ac q r;omega
     clear*-ae ai boost ad ab q r ha s aa
     by_cases b1:b=1
     .have ap:0< a:=by omega
      omega
     .omega
    suffices bound:0<=6*k-8*Z+a+4*d+y+19*i by
     linarith only[aj,bound,q,aa,s.1,s.2]
    by_cases heavy:θ-m<(m+1)/2
    .obtain ⟨pp,f⟩:=ak heavy
     clear*-pp f t q fee ac ha n r w zy;rcases f with f|f
     .omega
     have cap : -1<=6*k-8*Z+a+4*d+y+19*i:=by
      clear*-f fee ha n w zy;omega
     by_cases km:k=m-2*i
     .have odd:(a+y+i)%2=0:=by clear*-pp km ac q t;omega
      clear*-odd cap;omega
     .omega
    .clear*-heavy zy w fee q ac g0 ha n r t hm x ad
     by_cases i0:i=0<;>omega
  .clear*-x hm n ha w s ab dd q r boost t fee aa
   omega
 .rw[eq] at lower
  clear*-lower n r ha fee fac w t s ab q boost hm aa;omega
end
end ucs
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
end _Merged_AlphaRow682
section _Merged_AlphaRow681
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
section
set_option maxHeartbeats 5600000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
set_option maxHeartbeats 6500000 in
lemma uBkH (p:Rows)(s:0  <=  b/\b  <=  i)(g0:0  <=  g)(gg:g=G)(yy:y=j)(aB:e=1 -> y=(if 0<g then 1 else 0)/\j=(if 0<G then 1 else 0))(aD:l  <=  2*Z-o)(aC:l%2=y)(z0:0  <=  Z)(boost:b=1 -> a=0 -> m+1  <=  k+2*i)(aA:i=0 -> m=0 -> a=3 -> h=1 -> Z=1 -> 2  <=  k)(ke:k%2=0)(v:ℤ)(ah:R+T-(R+T)%2   <=   v) :
  0   <=   234*k-260*Z+72*a+104*d-36*(a%2)+780*i-36*b+26*v:=by
 subst G j;have t:=p.plane;have hu:=p.plane_upper;have x:=p.determinant;have hl:=p.companion;have ha:=p.leading;have hh:=p.middle;have r:0<=y/\y<=1:=by have:=p.source;omega
 have n:0 <= i/\i<=1:=by have:=p.site;omega
 have ho:=p.second_factor;have hf:=p.factor;have ad:=p.wronskian
 have av (heavy:θ-m<(m+1)/2) :
   θ-m-i-a=2*R/\(y+m+i-a<=4*g\/m+i+(m+1)/2-2*d-1<=6*g):=by
  have ao:=p.polar heavy;refine ⟨ao,?_⟩;have hq:=p.second_wronskian;have lead:=p.leading_odd;clear*-hq lead ao ad ho
  by_cases ai:0<θ-(m+1)/2-a
  .right
   have c:2*((max 0 (θ-(m+1)/2-a)+1)/2)  <=  θ-(m+1)/2-a+1:=by
    clear*-ai;omega
   omega
  .left
   have c:(max 0 (θ-(m+1)/2-a)+1)/2=0:=by clear*-ai;omega
   rw[c] at lead;omega
 have fac:a+h=4*d+3*y:=by clear*-hf ho;omega
 have fee:a  <=  4*d+3*y+i:=by clear*-fac hh;omega
 have dd : -2*i  <=  2*d:=by clear*-fee ha n r;omega
 have kk:m-2*i  <=  k:=by clear*-x;omega
 have pl:=p.polar_lower;have rl : -m-2*i-2*a  <=  4*R:=by clear*-pl hu t;omega
 have ft:=p.fourth;have hp:=p.quartic
 have lower:4*Z  <=  π₀+1-y:=by
  by_cases z:0< Z
  .have hz:=p.denominator
   obtain ⟨_,ll⟩:=p.second_companion z;clear*-ll ft hz r;omega
  .clear*-z hp ha n r;omega
 have cc:π₀=a+3*i\/π₀=4*m+4*i-e\/π₀=2*m+a+2*i-h:=by clear*-hp;omega
 have he:i  <=  e/\e  <=  1:=by have:=p.site;omega
 have P:0  <=  117*k-130*Z+36*a+52*d-18*(a%2)+390*i-18*b+13*v:=by
  by_contra! bad
  have ac:117*(k+2*i-m)+117*m-130*Z+36*a+52*d-18*(a%2)+156*i-18*b+13*R+13*T  <=  12:=by
   clear*-bad ah;omega
  by_cases mp:m=0
  .have eq:π₀=a+3*i:=by clear*-hp ha hh mp n he;omega
   rw[eq] at ft lower
   have ak : -130*Z+36*a+52*d-18*(a%2)+138*i+13*R+13*T  <=  12:=by
    clear*-ac kk s mp;omega
   by_cases low:Z  <=  i
   .have af:105*a+208*d-72*(a%2)-33*i  <=  61:=by
     clear*-low mp ak rl ft;omega
    have bound:a<=1:=by clear*-af fee n r;by_cases d0:0<=d<;>omega
    have tt : -i<=T:=by clear*-bound n ft;omega
    have rr : -i<=R:=by clear*-bound mp n rl;omega
    have d0:d>=0:=by
     clear*-bound tt rr low ak mp n r ha fee lower
     by_cases ix:i=0<;>omega
    clear*-rr tt d0 low bad ah bound ha kk mp s boost n
    by_cases u:a=0<;>by_cases ix:i=0<;>omega
   .have bound:i=0/\a=3/\y=0/\Z=1/\d=1/\h=1:=by
     have an:3+i+y<=a:=by clear*-low lower;omega
     have dx:1<=d:=by clear*-an fee r;omega
     have af : -25*a+208*d-72*(a%2)+97*i+130*y+130*(a+3*i+1-y-4*Z)+26*(2*R+a+i)  <=  191:=by
      clear*-ft ak;omega
     have rr:0<=2*R+a+i:=by clear*-rl mp;omega
     have aj:4*Z=a+3*i+1-y:=by
      have ae:108*d-72*(a%2)+72*i+55*y+130*(a+3*i+1-y-4*Z)  <=  191:=by
       clear*-af fee rr;omega
      clear*-dx ae lower n r
      by_contra ht
      have w:i=0/\y=0/\a+3*i+1-y-4*Z=1:=by omega
      omega
     have az:1-y<=2*R+a+i:=by clear*-aj rr r;omega
     have ab : -25*a+208*d-72*(a%2)+97*i+104*y  <=  165:=by
      clear*-aj af az;omega
     clear*-dx aj ab an n r fac hh
     by_cases ix:i=0<;>by_cases yy:y=0<;>omega
    clear*-bound mp aA ac ft rl s;omega
  have eq:π₀=4*m+4*i-e:=by
   rcases cc with eq|eq|eq
   .clear*-eq ft lower ac x t ha n fee dd rl r s mp
    omega
   .exact eq
   .clear*-eq ft lower ac x t ha n fee dd rl r s hh mp
    by_cases dx:d= -1<;>omega
  have tl : -m-i  <=  T:=by clear*-eq he n ft;omega
  have zl:Z  <=  m+i:=by clear*-eq he n lower r;omega
  have ai:0< Z:=by clear*-ac tl t mp ha dd n rl s kk;omega
  have hz:=p.denominator;obtain ⟨u,_⟩:=p.second_companion ai
  have hg:Z  <=  m+i-g:=by
   have cases:Z <= -R\/Z <= m+i-g:=by clear*-tl hz u;omega
   rcases cases with hr|hg
   .have only:m=2/\i=0/\d=0/\a=3:=by
     clear*-hr tl zl n ha r rl fee t mp ac x s
     by_cases dx:d  <=  0
     .by_cases sx:a  <=  1
      .omega
      .by_cases ax:a=3<;>by_cases it:i=0<;>omega
     .omega
    clear*-only tl zl bad ah rl s kk;omega
   .exact hg
  have q:117*(k+2*i-m)-26*m+36*a+52*d-18*(a%2)+13*i-18*b+13*R+130*g  <=  12:=by
   clear*-ac hg tl;omega
  have extra (aa:a=0):b  <=  k+2*i-m:=by clear*-aa s boost n kk;omega
  have al:d>=0\/(d= -1/\i=1/\y=1/\a=0):=by clear*-n r fee ha;omega
  by_cases heavy:θ-m<(m+1)/2
  .obtain ⟨pp,f⟩:=av heavy
   have r0:234*(k+2*i-m)-65*m+59*a+130*d-36*(a%2)+13*i-36*b+13*y+286*g  <=  24:=by
    clear*-q pp ho ad;omega
   have aq:m=2/\i=0/\((a=0/\d=1/\0<=R)\/(a=3/\d=0 /\ -2<=R)):=by
    clear*-r0 f n r ha fee x kk s t mp g0 al extra pp ad ho;rcases f with f|f
    .have low:234*(k+2*i-m)-6*a+130*d-36*(a%2)+78*i-36*b+78*y+26*g  <=  24:=by
      clear*-f r0;omega
     rcases al with ds|ds
     .have ae:234*(k+2*i-m)+106*d-36*(a%2)+36*i+60*y+26*g  <=  24:=by
       clear*-low fee s;omega
      have am:g=0/\d=0/\k+2*i=m:=by
       have dc:d=0:=by clear*-ae ds n r kk g0;omega
       have au:0 <=  -36*(a%2)+36*i+60*y:=by
        clear*-dc n r fee ha
        by_cases aa:a=0<;>by_cases yy:y=0<;>omega
       clear*-ae dc kk g0 au;omega
      have ag:a=3/\y=1/\i=0:=by
       clear*-low am t mp f n r ha fee s
       by_cases yy:y=0<;>omega
      clear*-ag am mp t f x pp ad ho;omega
     .have hb:=extra ds.2.2.2
      clear*-low hb x ds g0;omega
    .have low:702*(k+2*i-m)+177*a+130*d-108*(a%2)+169*i-108*b+39*y+78*g  <=  202:=by
      clear*-f r0;omega
     have ab:0  <=  234*(k+2*i-m)+59*a-36*(a%2)+13*i-36*b:=by
      clear*-x ha n s extra
      by_cases aa:a=0<;>omega
     rcases al with ds|ds
     .have dx:d=1/\g=0:=by
       have aw:0  <=  702*(k+2*i-m)+177*a-108*(a%2)+169*i-108*b:=by
        clear*-ab n;omega
       have ap:130*d+78*g  <=  202:=by clear*-low aw r;omega
       have ay : -65*m+130*d+286*g  <=  24:=by clear*-r0 ab r;omega
       clear*-f ap ay t mp ds n g0
       by_cases d0:d=0
       .have mq:m<=4*g:=by clear*-d0 f n;omega
        omega
       .omega
      have ag:m=2/\i=0:=by clear*-dx mp t f r0 ab n r;omega
      have pay:59*a-36*(a%2)+13*y  <=  24:=by clear*-r0 ag dx s x;omega
      clear*-ag pay ha r dx pp ad ho
      by_cases aa:a=0<;>omega
     .clear*-ab f r0 n r t mp ds g0
      omega
   clear*-aq tl zl bad ah s kk;omega
  .have lo:(m+1)/2-i  <=  a+2*R:=by clear*-heavy pl;omega
   have ab:0  <=  468*(k+2*i-m)+118*a-72*(a%2)+26*i-72*b:=by
    clear*-ha n s extra x
    by_cases aa:a=0<;>omega
   have pay : -91*m+208*d+520*g  <=  48:=by clear*-ab q lo;omega
   have ar:m=2/\d=1/\g=0:=by
    clear*-heavy pay ho ad t mp g0 r;omega
   clear*-ar lo q extra n ha s x
   by_cases aa:a=0<;>by_cases it:i=0<;>omega
 linarith only[P]
end
end ucs
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
end _Merged_AlphaRow681
section _Merged_AlphaRow683
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma rowLog (p:Rows)(w:0<= b/\b<= i)(g0:0<= g)(gg:g=G)(yy:y=j)(af:e=1 -> y=(if 0< g then 1 else 0)/\j=(if 0< G then 1 else 0))(ai:l<=2*Z-o)(ah:l%2=y)(z0:0<= Z)(boost:b=1 -> a=0 -> m+1<= k+2*i)(ag:i=0 -> m=0 -> a=3 -> h=1 -> Z=1 -> 2<= k)(v J W H:ℤ)(hn:0<= H)(je:2*J=o-l+2*zd-2*a)(we:2*W=k-2*a+4*H)(ge:(g-zd)%2=0)(dw:W-W%2-J-g+zd<= v)(z : -(J%2)<= v) :
  0<=k-l+d+5*i-b+zd+v:=by
 subst G j;have hm:=p.plane;have hu:=p.plane_upper;have kd:=p.determinant;have hl:=p.companion;have ha:=p.leading;have q:=p.middle;have s:0<= y/\y<=1:=by have:=p.source;omega
 have r:0<= i/\i<=1:=by have:=p.site;omega
 have f:=p.second_factor;have n:=p.factor;have ad:=p.wronskian;have t:=p.denominator;clear*-hm hu kd hl ha q s r f n ad t hn je we dw z w boost
 by_cases x:l<=2*i
 .clear*-x hm kd ha q s r f n w boost t je z
  by_contra bad
  have dd : -i<=d:=by clear*-ha q s r f n;omega
  have aa : -2*i<=k:=by omega
  have ab:l%2=y:=by clear*-je f s;omega
  by_cases i0:i=0
  .have c:l=0/\d=0/\zd=0:=by clear*-bad z aa x i0 dd w t;omega
   have a0:a=0:=by clear*-i0 c ab f n ha q;omega
   omega
  .by_cases ae:d<0
   .have c:y=1/\a=0:=by clear*-ae f n s r ha q;omega
    by_cases b1:b=1
    .have hb:=boost b1 c.2
     omega
    .omega
   .have c:k= -2/\b=1/\l=2/\d=0/\zd=0:=by
     clear*-bad z aa x ae r w t i0;omega
    have a1:a=1:=by
     have hb:=boost c.2.1;clear*-c hb hm r ab f n q ha;omega
    omega
 .have ac:l<=2*m-θ+2*i:=by omega
  by_contra bad
  have bound:m+2*i+3*(k+2*i-m)+2*d<2*b+2:=by
   clear*-ac bad t hn je we dw f ad;omega
  have m0:0< m:=by clear*-x ac hu;omega
  have dd:0<=d+y:=by
   have he:i<=1:=by omega
   clear*-q n f he ha s;omega
  clear*-bound m0 dd n f q ha s kd r we w boost;have aa:m<=k+2*i:=by omega
  have eq:m=k+2*i:=by omega
  omega
end
end ucs
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
end _Merged_AlphaRow683
section _Merged_AlphaRow680
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
lemma rowBase (p:Rows)(n:0<= b/\b<= i)(g0:0<= g)(gg:g=G)(yy:y=j)(v:e=1 -> y=(if 0< g then 1 else 0)/\j=(if 0< G then 1 else 0))(f:l<=2*Z-o)(c:l%2=y)(z0:0<= Z)(boost:b=1 -> a=0 -> m+1<= k+2*i)(w:i=0 -> m=0 -> a=3 -> h=1 -> Z=1 -> 2<= k) :
  0<=15*k-20*Z+3*a+6*d+2*o-a%2+50*i-2*b:=by
 have t:=p.site;have hm:=p.plane;have hu:=p.plane_upper;have kd:=p.determinant;have r:=p.companion;have ha:=p.leading;have hh:=p.middle;have s:=p.source;have q:=p.second_source;have ho:=p.second_factor;have hf:=p.factor;have z:=p.wronskian;have hq:=p.second_wronskian;have x:=p.denominator;have aa:=p.polar;have pl:=p.polar_lower;have lead:=p.leading_odd;have hp:=p.quartic;have ft:=p.fourth;have zz:=p.second_companion;clear p;subst G j;clear q c f r
 rcases (show (i=0/\e=0/\b=0)\/(i=0/\e=1/\b=0)\/(i=1/\e=1/\b=0)\/(i=1/\e=1/\b=1) by clear*-t n;omega) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
  (rcases (show y=0\/y=1 by clear*-s;omega) with rfl|rfl <;> grind (splits:=25) -ring)
end
end ucs
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
end _Merged_AlphaRow680
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
theorem rowNonzero (p:Rows) (bs:0≤ b∧b≤ i) (g0:0≤ g) (G0:0≤ G)
  (at_node:e=1 → y=(if 0< g then 1 else 0)∧j=(if 0< G then 1 else 0))
  (par:l%2=j) (z0:0≤ Z) (boost:b=1 → a=0 → m+1≤ k+2*i)
  (P wp:ℤ) (wp0:0≤ wp) (cross:P=d+2*wp)
  (pay:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤P) :
  0≤6*k-4*l-2*Z+a+11*d-4*o-a%2+28*i-6*b+3*P:=by
 have si:=p.site
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ha:=p.leading
 have hh:=p.middle
 have hy:=p.source
 have hj:=p.second_source
 have ho:=p.second_factor
 have hf:=p.factor
 have hθ:=p.wronskian
 have hq:=p.second_wronskian
 have den:=p.denominator
 have pol:=p.polar
 have pl:=p.polar_lower
 have lead:=p.leading_odd
 have hp:=p.quartic
 have ft:=p.fourth
 have zz:=p.second_companion
 have cut:=p.uA99 par
 by_cases good:0<=k-l+d-j+6*i-2*b+P
 ·clear * - good cut ho; omega
 have ii:0<=i/\i<=1:=by clear * - si; omega
 have ev:(k-l+d-j+6*i-2*b+P = -1)/\i=1/\b=1/\a=0/\j=1/\k=m-1/\m%2=0:=by
  clear * - good ii hm hu kd hl ha hh hy hj ho hf hθ pol bs par boost cross wp0 pay
  have hPd : d <= P := by clear * - cross wp0; omega
  have hba : (b = 1 /\ a = 0 /\ m + 1 <= k + 2*i) \/ b = 0 \/ 1 <= a := by
   by_cases hb : b = 1
   · by_cases ha0 : a = 0
     · exact Or.inl ⟨hb, ha0, boost hb ha0⟩
     · exact Or.inr (Or.inr (by clear * - ha ha0; omega))
   · exact Or.inr (Or.inl (by clear * - bs ii hb; omega))
  have hd : 0 <= d \/ (d = -1 /\ i = 1 /\ y = 1 /\ j = 1 /\ a = 0 /\ h = -1 /\ o = -1) := by
   clear * - ii ha hh hy hj ho hf; omega
  clear boost
  by_cases lo:2*m<=θ
  · have hl0 : l <= 2*i := by clear * - hl lo; omega
    clear * - good ii hm ha hh hy hj ho hf kd hPd hl0 bs par hba hd
    rcases hd with hd0|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · rcases hba with ⟨rfl,rfl,hbo⟩|rfl|ha1 <;> omega
    · rcases hba with ⟨rfl,_,hbo⟩|rfl|ha1 <;> omega
  have high:l<=2*m-θ+2*i:=by clear * - hl lo; omega
  clear hl lo
  by_cases light:m<=θ
  · by_cases htm : θ = m
    · have hpol0 : m = 0 \/ θ - m - i - a = 2*R := by
       by_cases hm0 : m = 0
       · exact Or.inl hm0
       · exact Or.inr (pol (by clear * - htm hm hm0; omega))
      clear * - good ii hm ha hh hy hj ho hf kd hPd high htm bs par hba hd hpol0
      rcases hd with hd0|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · rcases hba with ⟨rfl,rfl,hbo⟩|rfl|ha1 <;> omega
      · rcases hpol0 with hm0|hpol0 <;> rcases hba with ⟨rfl,_,hbo⟩|rfl|ha1 <;> omega
    · clear * - good ii hm ha hh hy hj ho hf kd hPd high light htm bs par hba hd
      rcases hd with hd0|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · rcases hba with ⟨rfl,rfl,hbo⟩|rfl|ha1 <;> omega
      · rcases hba with ⟨rfl,_,hbo⟩|rfl|ha1 <;> omega
  have eq:=pol (by clear * - light hm; omega)
  clear pol hPd
  by_cases small:θ-(m+1)/2-h-i<=0
  · rw [max_eq_left small] at pay
    have hpay : g - i - R <= P := by clear * - pay; omega
    clear * - good ii hm hu ha hh hy hj ho hf hθ kd high bs par hba hd eq cross wp0 hpay small
    rcases hd with hd0|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · rcases hba with ⟨rfl,rfl,hbo⟩|rfl|ha1 <;> omega
    · rcases hba with ⟨rfl,_,hbo⟩|rfl|ha1 <;> omega
  · rw [max_eq_right (by clear * - small; omega : 0 <= θ - (m+1)/2 - h - i)] at pay
    obtain ⟨q, hm_eq, hm2_eq⟩ | ⟨q, hm_eq, hm2_eq⟩ : (∃ q, m = 2*q /\ (m+1)/2 = q) \/ (∃ q, m = 2*q + 1 /\ (m+1)/2 = q + 1) := by
     rcases (show m%2=0 \/ m%2=1 by omega) with hm0|hm1
     · exact Or.inl ⟨m/2, by omega, by omega⟩
     · exact Or.inr ⟨m/2, by omega, by omega⟩
    · rw [hm2_eq] at kd pay small; subst hm_eq
      clear * - good ii hm hu ha hh hy hj ho hf hθ kd high bs par hba hd eq cross wp0 pay small
      rcases hd with hd0|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · rcases hba with ⟨rfl,rfl,hbo⟩|rfl|ha1 <;> omega
      · rcases hba with ⟨rfl,_,hbo⟩|rfl|ha1 <;> omega
    · rw [hm2_eq] at kd pay small; subst hm_eq
      clear * - good ii hm hu ha hh hy hj ho hf hθ kd high bs par hba hd eq cross wp0 pay small
      rcases hd with hd0|⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · rcases hba with ⟨rfl,rfl,hbo⟩|rfl|ha1 <;> omega
      · rcases hba with ⟨rfl,_,hbo⟩|rfl|ha1 <;> omega
 obtain ⟨bad,rfl,rfl,rfl,rfl,rfl,even⟩:=ev
 have hi:e=1:=by clear * - si;omega
 have upper:Z<=m+1:=by
  clear * - zz hp ft den hm hh hi
  by_cases z:0<Z
  ·have u:=(zz z).2;omega
  ·omega
 have tight:l+2*Z<=3*m+3:=by
  by_cases big:m+1<l
  ·have high:l<=2*m-θ+2/\θ<=m/\0<m:=by clear * - hl big even hm par hu;omega
   have eq:=pol (by omega)
   have gt:1+m+1-2*((max 0 (θ-(m+1)/2-0)+1)/2)<=4*G:=by
    clear * - eq lead hθ hq ho;omega
   have zbound:Z<= -R\/Z<=m+1-G\/Z<=0:=by
    clear * - zz hp ft den hm hh hi
    by_cases z:0<Z
    ·have u:=(zz z).1;omega
    ·omega
   clear * - zbound eq gt high hu even;omega
  ·clear * - big upper;omega
 clear * - tight bad ho;omega
