import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import ProximityPrize.SubmissionBinaryLower.AlphaScalar680
import ProximityPrize.SubmissionBinaryLower.AlphaScalar681
import ProximityPrize.SubmissionBinaryLower.AlphaScalar682
import ProximityPrize.SubmissionBinaryLower.AlphaScalar685
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
set_option maxHeartbeats 1800000
namespace asK
variable {o g a h y m k Q Di R T θ g₁ z d₂ Z piBound zd i e:ℤ}
lemma l6O (data:asK o g a h y m k Q Di R T θ g₁ z d₂ Z piBound zd i e)
  (P l:ℤ) (f:0<=l) (d:P=d₂+2*l)
  (c:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2<=P):
  2*Di+2*Z<=4*k+P+d₂+14*i:=by
 let j:=(m+1)/2
 let p:=(max 0 (θ-j-a)+1)/2
 let q:=(max 0 (θ-j-h-i)+1)/2
 have n:0<Z->Z<=max (-(zd+R)) (-(g₁+T))/\4*Z<=max (piBound-4*zd) (-(z+4*T)):=by
  simpa only[show -(z+4*T)= -z-4*T by ring] using data.second_companion
 rcases data.site with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·have b:=lhp o g a h y m k P Q Di R T θ j q p g₁ z d₂ l Z piBound zd
   data.leading (by simpa only[neg_zero] using data.middle) data.factor data.wronskian data.plane
   data.plane_upper rfl data.determinant data.OU data.source data.second_source
   data.denominator data.second_factor data.second_wronskian rfl rfl data.polar data.leading_odd
   f d c (by simpa only[mul_zero,add_zero,sub_zero] using data.quartic) data.GW n
  simpa only[mul_zero,add_zero] using b
 ·have b:=lhr o g a h y m k P Q Di R T θ j q p g₁ z d₂ l Z piBound zd
   data.leading (by simpa only[neg_zero] using data.middle) data.factor data.wronskian data.plane
   data.plane_upper rfl data.determinant data.OU data.source data.second_source
   data.denominator data.second_factor data.second_wronskian rfl rfl data.polar data.leading_odd
   f d c (by simpa only[mul_zero,add_zero,sub_zero] using data.quartic) data.GW n
  simpa only[mul_zero,add_zero] using b
 ·have r:piBound=max (a+3) (max (4*m+3) (2*m+a+2-h)):=by
   simpa only[mul_one,show 4*m+4-1=4*m+3 by ring] using data.quartic
  exact lhu o g a h y m k P Q Di R T θ j q p g₁ z d₂ l Z piBound zd
   data.leading data.middle data.factor data.wronskian data.plane data.plane_upper rfl
   data.determinant data.OU data.source data.second_source data.denominator data.second_factor
   data.second_wronskian rfl rfl data.polar data.leading_odd f d c r data.GW n
lemma iC6 (data:asK o g a h y m k Q Di R T θ g₁ z d₂ Z piBound zd i e)
  (c:g=g₁) (f:y=z)
  (d:e=1->y=(if 0< g then 1 else 0)/\z=(if 0< g₁ then 1 else 0)):
  3*Di+18*Z<=18*k+4*a+6*d₂+60*i:=by
 let j:=(m+1)/2
 let n:=(max 0 (θ-j-a)+1)/2
 have l:0<Z->Z<=max (-(zd+R)) (-(g₁+T))/\4*Z<=max (piBound-4*zd) (-(z+4*T)):=by
  simpa only[show -(z+4*T)= -z-4*T by ring] using data.second_companion
 rcases data.site with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·have b:=lhq o g a h y m k Q Di R T θ j n g₁ z d₂ Z piBound zd
   data.leading (by simpa only[neg_zero] using data.middle) data.factor data.wronskian data.plane
   rfl data.determinant data.OU data.second_source data.denominator data.second_factor
   data.second_wronskian rfl data.polar data.polar_lower data.leading_odd c f
   (by simpa only[mul_zero,add_zero,sub_zero] using data.quartic) data.GW l
  simpa only[mul_zero,add_zero] using b
 ·have b:=lht o g a h y m k Q Di R T θ j n g₁ z d₂ Z piBound zd
   data.leading (by simpa only[neg_zero] using data.middle) data.factor data.wronskian data.plane
   rfl data.determinant data.OU data.source data.second_source data.denominator data.second_factor
   data.second_wronskian rfl data.polar data.polar_lower data.leading_odd c
   (by simpa only[mul_zero,add_zero,sub_zero] using data.quartic) data.GW l
  simpa only[mul_zero,add_zero] using b
 ·have r:piBound=max (a+3) (max (4*m+3) (2*m+a+2-h)):=by
   simpa only[mul_one,show 4*m+4-1=4*m+3 by ring] using data.quartic
  obtain⟨p,q⟩:=d rfl
  exact lhv o g a h y m k Q Di R T θ j n g₁ z d₂ Z piBound zd
   data.leading data.middle data.factor data.wronskian data.plane rfl data.determinant data.OU
   data.denominator data.second_factor data.second_wronskian rfl data.polar data.polar_lower
   data.leading_odd p q c r data.GW l
end asK
end ProximityPrize.SubmissionBinaryLower.ubQ
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.asK
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d Z π₀ zd i e
private lemma fv7 (p:Rows) (z:0<Z):
  4*(Z-i)<=a-i+1-j ∨
  ((Z-i<=m)/\(Z ≤ -R\/Z-i<=m-G)) ∨
  4*(Z-i)<=2*m+a-h-2*i+1-j:=by
 have g:=p.quartic
 have n:=p.denominator
 have f:=p.second_source
 have k:=p.site
 have d:=p.GW
 obtain⟨u,v⟩:=p.second_companion z
 have o:4*Z≤π₀+1-j:=by omega
 have c:π₀=a+3*i∨π₀=4*m+4*i-e∨π₀=2*m+a+2*i-h:=by omega
 rcases c with b|b|b
 ·left;omega
 ·have l: -m-i<=T:=by omega
  right;left;omega
 ·right;right;omega
private lemma hOP (p:Rows) (b:θ-m<(m+1)/2):
  θ-m-i-a=2*R/\j+m+i-a-2*((max 0 (θ-(m+1)/2-a)+1)/2)<=4*G:=by
 have c:=p.polar b
 exact⟨c,by linarith only[c,p.wronskian,p.second_factor,p.second_wronskian,p.leading_odd]⟩
lemma hBu (p:Rows) (o:l%2=j):
  l+2*Z+j<=3*k+10*i+a-a%2:=by
 have s:0<=i:=by have x:=p.site;clear*-x;omega
 have v:=p.plane
 have B:=p.plane_upper
 have n:=p.leading
 have N:=p.middle
 have f:0<=j/\j<=1:=by have x:=p.second_source;clear*-x;omega
 have y:θ=2*(d+g)+j:=by linarith only[p.wronskian,p.second_factor]
 let r:=(m+1)/2
 have w:2*r<=k+2*i:=sub_le_iff_le_add.mp p.determinant
 have δ:0<=2*r-m/\2*r-m<=1:=by dsimp[r];omega
 have e:l-2*i+j<=max 0 (2*m-θ+j):=by
  have P:=p.OU
  clear*-f P o;omega
 have H:l-2*i+j<=4*r:=by clear*-e f v B δ o;omega
 have last (h:4*(Z-i)<=2*m+a+1):l+2*Z+j<=3*k+10*i+a-a%2:=by
  have b:2*(Z-i)<=2*r+a-a%2:=by
   clear*-h δ n;omega
  clear*-w H b;omega
 by_cases z:0<Z
 ·rcases fv7 p z with J | ⟨D,E⟩ | K
  ·apply last;clear*-J s f v;omega
  ·by_cases O:m+j≤θ
   ·omega
   have R:0 < m:=by omega
   have q:1≤θ:=by omega
   obtain⟨A,I⟩:=hOP p (by omega)
   rcases E with M|L
   ·clear*-e w n D δ f A M q s y O;omega
   ·let t:=(max 0 (θ-r-a)+1)/2
    have u:j+m+i-a-2*t<=4*G:=I
    have S:r≤θ:=by clear*-B δ;omega
    have c:j+2*(a%2)+2*t<=2*(θ-r)+a+i+7*(2*r-m) ∨
      (θ=r/\i=0/\2*r=m/\a=1/\j=1/\t=0):=by
     clear*-f s n δ S y A
     dsimp[t]
     by_cases V:θ-r>a
     ·have Q:2*((max 0 (θ-r-a)+1)/2)≤θ-r-a+1:=by omega
      omega
     ·have Q:(max 0 (θ-r-a)+1)/2=0:=by omega
      by_cases C:a<=1<;>omega
    clear*-c r w δ D L u f e n R q y
    rcases c with c | ⟨x0,W,m0,T,F,p0⟩
    ·omega
    ·have U:r+1<=2*G:=by omega
     omega
  ·apply last;clear*-K s f N;omega
 ·apply last;clear*-z s v n;omega
lemma mgc (p:Rows) (b:ℤ) (bs:0<=b/\b<=i)
  (g0:0<=g) (V:g=G) (yy:y=j)
  (n:e=1->y=(if 0< g then 1 else 0)/\j=(if 0< G then 1 else 0))
  (O:l<=2*Z-o)
  (lI:b=1->a=0->m+1<=k+2*i)
  (P:i=0->m=0->a=3->h=1->Z=1->2<=k):
  3*l+18*Z+max (4*b) (b+3*(a%2))<=18*k+4*a+6*d+60*i:=by
 have si:0<=i/\i<=e/\e<=1:=by have H:=p.site;clear*-H;omega
 have F:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have ha:=p.leading
 have W:=p.middle
 have hy:0<=y/\y<=1:=by have H:=p.source;clear*-H;omega
 have ht:=p.factor
 have ho:=p.second_factor
 have M:=p.wronskian
 have c:=p.iC6 V yy n
 by_cases no:b=0/\a%2=0
 ·have wh:=c
  clear*-c no;omega
 clear c
 let w:=Z-i
 let u:=k+2*i
 let D:=18*u+4*a+12*d+3*y-24*w
 let s:=max (4*b) (b+3*(a%2))
 have kb:m<=u:=by dsimp[u];omega
 have k2:2*((m+1)/2)<=u:=sub_le_iff_le_add.mp kd
 have f:a=0->m+1<=u:=fun ax=> lI (by omega) ax
 have su:s<=4:=by dsimp[s];omega
 have K:b=0->s=3:=by dsimp[s];omega
 have x:a+h=4*d+3*y:=by omega
 suffices A:s<=D by
  dsimp[D,u,w,s] at A
  clear*-A O ho yy
  omega
 generalize se:s=S at su K ⊢
 clear se s
 rename' S=> s
 have lo: -1<=d:=by clear*-x hy ha W si;omega
 have ot:o=2*d+y:=by clear*-ho yy;omega
 have N:θ=2*d+y+2*g:=by clear*-M ot;omega
 have v:b=0->a%2=1:=by clear*-no;omega
 have wc:0<=u:=F.trans kb
 clear O lI ht ho M ot no kd
 by_cases z:0<Z
 ·by_cases C:d=-1
  ·have E:i=1/\a=0/\h= -1/\y=1:=by clear*-C x hy ha W si;omega
   have k1:=f E.2.1
   have pl:=p.polar_lower
   have U:4*w<=3*m:=by
    have L:=fv7 p z
    clear*-E hu F pl C N L yy V
    dsimp[w]
    rcases L with T|⟨_,hr|hg⟩|T<;>omega
   clear*-k1 E su C U
   dsimp[D]
   omega
  have dp:0<=d:=by omega
  by_cases wp:1<=w
  ·have first (aa:4*w<=a-i+1-y):s<=D:=by
    have J:18*u+a+3*h+6*i-6<=D:=by clear*-x hy aa;dsimp[D];omega
    by_cases up:1<=u
    ·omega
    have R:u=0/\m=0:=by clear*-kb F up;omega
    by_cases ii:i=1
    ·by_cases we:h= -1
     ·by_cases al:a<=6
      ·dsimp[D];omega
      ·omega
     ·omega
    have i0:i=0:=by omega
    have b0:b=0:=by omega
    have q:=K b0
    have wb:a%2=1:=v b0
    by_cases I:a+3*h<9
    ·have r:(a=7/\h=0/\y=1/\w=1)\/(a=3/\h=1/\y=0/\w=1):=by
      have Q:=p.source
      clear*-I x Q wb i0 aa W wp
      rcases Q with y0|y0 <;> omega
     rcases r with r|r
     ·dsimp[D];omega
     ·have B:=P i0 R.2 r.1 r.2.1 (by dsimp[w] at r;omega)
      dsimp[u] at R;omega
    ·omega
   rcases fv7 p z with T|⟨wm,br⟩|T
   ·apply first;dsimp[w];omega
   ·have wj:w<=m:=wm
    have mp:0< m:=by omega
    have wi:1≤θ:=by omega
    rcases br with hr|hg
    ·have pl:=p.polar_lower
     have B:2*w<=a-i-min ((m+1)/2) (θ-m):=by dsimp[w];omega
     by_cases wd:(m+1)/2≤θ-m
     ·have J:18*(u-m)+a+12*d+3*y+3*i+3*((m+1)/2)<=D:=by dsimp[D];omega
      by_cases t:a=0
      ·have:=f t;omega
      ·omega
     ·have J:18*(u-m)+6*θ+a+3*h+6*i-6*y<=D:=by dsimp[D];omega
      by_cases ii:i=1
      ·omega
      ·have q:=K (by omega);omega
    ·have wg:w<=m-g:=by clear*-hg V;dsimp[w];omega
     by_cases wa:3*m<=2*θ
     ·have J:18*(u-m)+4*a+4*d-y+8*g<=D:=by dsimp[D];omega
      by_cases t:a=0
      ·have:=f t;omega
      by_cases bb:b=1
      ·have wf:=(n (by omega)).1
       by_cases gp:0< g<;>omega
      ·have q:=K (by omega);omega
     obtain⟨R,g4⟩:=hOP p (by omega)
     clear R
     by_cases pa:θ-(m+1)/2<=a
     ·have J:18*(u-m)+a+3*h+6*i<=D:=by dsimp[D];omega
      clear g4
      by_cases t:a=0
      ·have:=f t;omega
      by_cases ii:i=1
      ·omega
      ·have q:=K (by omega);rcases p.source with y0|y0 <;> omega
     ·have g6:m+(m+1)/2+i-2*d-1<=6*g:=by omega
      have J:18*(u-m)+4*a+4*d+3*y+4*i-4<=D:=by dsimp[D];omega
      clear g4
      by_cases t:a=0
      ·have:=f t;omega
      by_cases ii:i=1
      ·omega
      ·have q:=K (by omega);omega
   ·by_cases mn:m=0
    ·apply first;dsimp[w];omega
    have J:18*u-12*m+a+9*h+12*i-6<=D:=by dsimp[D,w];omega
    omega
  ·dsimp[D]
   by_cases t:a=0
   ·have:=f t;omega
   ·omega
 ·dsimp[D,w]
  by_cases t:a=0
  ·have:=f t;omega
  ·omega
