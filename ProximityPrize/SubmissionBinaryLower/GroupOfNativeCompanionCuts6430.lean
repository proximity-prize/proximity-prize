import ProximityPrize.SubmissionBinaryLower.AlphaFrame68
import ProximityPrize.SubmissionBinaryLower.AlphaScalar680
import ProximityPrize.SubmissionBinaryLower.AlphaScalar681
import ProximityPrize.SubmissionBinaryLower.AlphaScalar682
import ProximityPrize.SubmissionBinaryLower.AlphaScalar683
import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import ProximityPrize.SubmissionBinaryLower.AlphaScalar685
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
set_option maxHeartbeats 1800000
namespace AlphaCompanionOrderRows
variable {o g a h y m k Q loss R T θ g₁ z d₂ Z piBound zd i e:ℤ}
theorem nonzero_cross (data:AlphaCompanionOrderRows o g a h y m k Q loss R T θ g₁ z d₂ Z piBound zd i e)
  (P wp:ℤ) (wp0:0≤wp) (cross:P=d₂+2*wp)
  (middle_odd:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤P):
  2*loss+2*Z≤4*k+P+d₂+14*i:=by
 let ep:=(m+1)/2
 let pa:=(max 0 (θ-ep-a)+1)/2
 let pb:=(max 0 (θ-ep-h-i)+1)/2
 have ZB:0<Z→Z≤max (-(zd+R)) (-(g₁+T))∧4*Z≤max (piBound-4*zd) (-(z+4*T)):=by
  simpa only [show -(z+4*T)= -z-4*T by ring] using data.second_companion
 rcases data.site with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·have b:=alpha_companion_exterior_nonzero o g a h y m k P Q loss R T θ ep pb pa g₁ z d₂ wp Z piBound zd
   data.leading (by simpa only [neg_zero] using data.middle) data.factor data.wronskian data.plane
   data.plane_upper rfl data.determinant data.companion data.source data.second_source
   data.denominator data.second_factor data.second_wronskian rfl rfl data.polar data.leading_odd
   wp0 cross middle_odd (by simpa only [mul_zero,add_zero,sub_zero] using data.quartic) data.fourth ZB
  simpa only [mul_zero,add_zero] using b
 ·have b:=alpha_companion_high_nonzero o g a h y m k P Q loss R T θ ep pb pa g₁ z d₂ wp Z piBound zd
   data.leading (by simpa only [neg_zero] using data.middle) data.factor data.wronskian data.plane
   data.plane_upper rfl data.determinant data.companion data.source data.second_source
   data.denominator data.second_factor data.second_wronskian rfl rfl data.polar data.leading_odd
   wp0 cross middle_odd (by simpa only [mul_zero,add_zero,sub_zero] using data.quartic) data.fourth ZB
  simpa only [mul_zero,add_zero] using b
 ·have pi:piBound=max (a+3) (max (4*m+3) (2*m+a+2-h)):=by
   simpa only [mul_one,show 4*m+4-1=4*m+3 by ring] using data.quartic
  exact alpha_companion_low_nonzero o g a h y m k P Q loss R T θ ep pb pa g₁ z d₂ wp Z piBound zd
   data.leading data.middle data.factor data.wronskian data.plane data.plane_upper rfl
   data.determinant data.companion data.source data.second_source data.denominator data.second_factor
   data.second_wronskian rfl rfl data.polar data.leading_odd wp0 cross middle_odd pi data.fourth ZB
theorem zero_cross (data:AlphaCompanionOrderRows o g a h y m k Q loss R T θ g₁ z d₂ Z piBound zd i e)
  (G_eq:g=g₁) (Y_eq:y=z)
  (at_node:e=1→y=(if 0< g then 1 else 0)∧z=(if 0< g₁ then 1 else 0)):
  3*loss+18*Z≤18*k+4*a+6*d₂+60*i:=by
 let ep:=(m+1)/2
 let pa:=(max 0 (θ-ep-a)+1)/2
 have ZB:0<Z→Z≤max (-(zd+R)) (-(g₁+T))∧4*Z≤max (piBound-4*zd) (-(z+4*T)):=by
  simpa only [show -(z+4*T)= -z-4*T by ring] using data.second_companion
 rcases data.site with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·have b:=alpha_companion_exterior_zero o g a h y m k Q loss R T θ ep pa g₁ z d₂ Z piBound zd
   data.leading (by simpa only [neg_zero] using data.middle) data.factor data.wronskian data.plane
   rfl data.determinant data.companion data.second_source data.denominator data.second_factor
   data.second_wronskian rfl data.polar data.polar_lower data.leading_odd G_eq Y_eq
   (by simpa only [mul_zero,add_zero,sub_zero] using data.quartic) data.fourth ZB
  simpa only [mul_zero,add_zero] using b
 ·have b:=alpha_companion_high_zero o g a h y m k Q loss R T θ ep pa g₁ z d₂ Z piBound zd
   data.leading (by simpa only [neg_zero] using data.middle) data.factor data.wronskian data.plane
   rfl data.determinant data.companion data.source data.second_source data.denominator data.second_factor
   data.second_wronskian rfl data.polar data.polar_lower data.leading_odd G_eq
   (by simpa only [mul_zero,add_zero,sub_zero] using data.quartic) data.fourth ZB
  simpa only [mul_zero,add_zero] using b
 ·have pi:piBound=max (a+3) (max (4*m+3) (2*m+a+2-h)):=by
   simpa only [mul_one,show 4*m+4-1=4*m+3 by ring] using data.quartic
  obtain ⟨hy,hz⟩:=at_node rfl
  exact alpha_companion_low_zero o g a h y m k Q loss R T θ ep pa g₁ z d₂ Z piBound zd
   data.leading data.middle data.factor data.wronskian data.plane rfl data.determinant data.companion
   data.denominator data.second_factor data.second_wronskian rfl data.polar data.polar_lower
   data.leading_odd hy hz G_eq pi data.fourth ZB
end AlphaCompanionOrderRows
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.AlphaCompanionOrderRows
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
private theorem split6430 (p:Rows) (z:0<Z):
  4*(Z-i)≤a-i+1-j ∨
  ((Z-i≤m)∧(Z ≤ -R∨Z-i≤m-G)) ∨
  4*(Z-i)≤2*m+a-h-2*i+1-j:=by
 have hp:=p.quartic
 have hz:=p.denominator
 have hj:=p.second_source
 have hs:=p.site
 have ft:=p.fourth
 obtain ⟨u,v⟩:=p.second_companion z
 have z4:4*Z≤π₀+1-j:=by omega
 have cc:π₀=a+3*i∨π₀=4*m+4*i-e∨π₀=2*m+a+2*i-h:=by omega
 rcases cc with eq|eq|eq
 ·left;omega
 ·have ht: -m-i≤T:=by omega
  right;left;omega
 ·right;right;omega
private theorem polar6430 (p:Rows) (low:θ-m<(m+1)/2):
  θ-m-i-a=2*R∧j+m+i-a-2*((max 0 (θ-(m+1)/2-a)+1)/2)≤4*G:=by
 have hr:=p.polar low
 exact ⟨hr,by linarith only[hr,p.wronskian,p.second_factor,p.second_wronskian,p.leading_odd]⟩
theorem nonzero_cross_add6430 (p:Rows) (par:l%2=j):
  l+2*Z+j≤3*k+10*i+a-a%2:=by
 have si:0≤i:=by have x:=p.site;clear * - x;omega
 have hm:=p.plane
 have hu:=p.plane_upper
 have ha:=p.leading
 have hh:=p.middle
 have hj:0≤j∧j≤1:=by have x:=p.second_source;clear * - x;omega
 have th:θ=2*(d+g)+j:=by linarith only[p.wronskian,p.second_factor]
 let r:=(m+1)/2
 have kr:2*r≤k+2*i:=sub_le_iff_le_add.mp p.determinant
 have δ:0≤2*r-m∧2*r-m≤1:=by dsimp[r];omega
 have cap:l-2*i+j≤max 0 (2*m-θ+j):=by
  have hl:=p.companion
  clear * - hj hl par;omega
 have c4:l-2*i+j≤4*r:=by clear * - cap hj hm hu δ par;omega
 have last (h:4*(Z-i)≤2*m+a+1):l+2*Z+j≤3*k+10*i+a-a%2:=by
  have strict:2*(Z-i)≤2*r+a-a%2:=by
   clear * - h δ ha;omega
  clear * - kr c4 strict;omega
 by_cases z:0<Z
 ·rcases split6430 p z with hA | ⟨wm,br⟩ | hC
  ·apply last;clear * - hA si hj hm;omega
  ·by_cases hi:m+j≤θ
   ·omega
   have ml:0 < m:=by omega
   have pos:1≤θ:=by omega
   obtain ⟨eq,g4⟩:=polar6430 p (by omega)
   rcases br with hR|hG
   ·clear * - cap kr ha wm δ hj eq hR pos si th hi;omega
   ·let pa:=(max 0 (θ-r-a)+1)/2
    have g4':j+m+i-a-2*pa≤4*G:=g4
    have rx:r≤θ:=by clear * - hu δ;omega
    have aux:j+2*(a%2)+2*pa≤2*(θ-r)+a+i+7*(2*r-m) ∨
      (θ=r∧i=0∧2*r=m∧a=1∧j=1∧pa=0):=by
     clear * - hj si ha δ rx th eq
     dsimp[pa]
     by_cases hx:θ-r>a
     ·have hp:2*((max 0 (θ-r-a)+1)/2)≤θ-r-a+1:=by omega
      omega
     ·have hp:(max 0 (θ-r-a)+1)/2=0:=by omega
      by_cases tiny:a≤1<;>omega
    clear * - aux r kr δ wm hG g4' hj cap ha ml pos th
    rcases aux with aux | ⟨x0,i0,m0,a1,j1,p0⟩
    ·omega
    ·have gr:r+1≤2*G:=by omega
     omega
  ·apply last;clear * - hC si hj hh;omega
 ·apply last;clear * - z si hm ha;omega
theorem zero_cross_add6430 (p:Rows) (b:ℤ) (bs:0≤ b∧b≤ i)
  (g0:0≤ g) (gg:g=G) (yy:y=j)
  (at_node:e=1→y=(if 0< g then 1 else 0)∧j=(if 0< G then 1 else 0))
  (rel:l≤2*Z-o)
  (boost:b=1→a=0→m+1≤ k+2*i)
  (tiny:i=0→m=0→a=3→h=1→Z=1→2≤ k):
  3*l+18*Z+max (4*b) (b+3*(a%2))≤18*k+4*a+6*d+60*i:=by
 have si:0≤i∧i≤e∧e≤1:=by have H:=p.site;clear * - H;omega
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have ha:=p.leading
 have hh:=p.middle
 have hy:0≤y∧y≤1:=by have H:=p.source;clear * - H;omega
 have ht:=p.factor
 have ho:=p.second_factor
 have hθ:=p.wronskian
 have baseZero:=p.zero_cross gg yy at_node
 by_cases no:b=0∧a%2=0
 ·have old:=baseZero
  clear * - baseZero no;omega
 clear baseZero
 let w:=Z-i
 let u:=k+2*i
 let D:=18*u+4*a+12*d+3*y-24*w
 let s:=max (4*b) (b+3*(a%2))
 have kb:m≤u:=by dsimp[u];omega
 have k2:2*((m+1)/2)≤u:=sub_le_iff_le_add.mp kd
 have plus:a=0→m+1≤u:=fun ax=> boost (by omega) ax
 have su:s≤4:=by dsimp[s];omega
 have sb:b=0→s=3:=by dsimp[s];omega
 have fac:a+h=4*d+3*y:=by omega
 suffices good:s≤D by
  dsimp[D,u,w,s] at good
  clear * - good rel ho yy
  omega
 generalize se:s=S at su sb ⊢
 clear se s
 rename' S => s
 have lo: -1≤d:=by clear * - fac hy ha hh si;omega
 have ot:o=2*d+y:=by clear * - ho yy;omega
 have hθ2:θ=2*d+y+2*g:=by clear * - hθ ot;omega
 have oddcase:b=0→a%2=1:=by clear * - no;omega
 have zeroH:0≤u:=hm.trans kb
 clear rel boost ht ho hθ ot no kd
 by_cases z:0<Z
 ·by_cases neg:d=-1
  ·have si1:i=1∧a=0∧h = -1∧y=1:=by clear * - neg fac hy ha hh si;omega
   have k1:=plus si1.2.1
   have pl:=p.polar_lower
   have few:4*w≤3*m:=by
    have cut:=split6430 p z
    clear * - si1 hu hm pl neg hθ2 cut yy gg
    dsimp[w]
    rcases cut with ac|⟨_,hr|hg⟩|ac<;>omega
   clear * - k1 si1 su neg few
   dsimp[D]
   omega
  have dp:0≤d:=by omega
  by_cases wp:1≤w
  ·have first (aa:4*w≤a-i+1-y):s≤D:=by
    have d0:18*u+a+3*h+6*i-6≤D:=by clear * - fac hy aa;dsimp[D];omega
    by_cases up:1≤u
    ·omega
    have eq:u=0∧m=0:=by clear * - kb hm up;omega
    by_cases ii:i=1
    ·by_cases hh0:h = -1
     ·by_cases al:a≤6
      ·dsimp[D];omega
      ·omega
     ·omega
    have i0:i=0:=by omega
    have b0:b=0:=by omega
    have save:=sb b0
    have odd:a%2=1:=oddcase b0
    by_cases small:a+3*h<9
    ·have opt:(a=7∧h=0∧y=1∧w=1)∨(a=3∧h=1∧y=0∧w=1):=by
      have yy0:=p.source
      clear * - small fac yy0 odd i0 aa hh wp
      rcases yy0 with y0|y0 <;> omega
     rcases opt with opt|opt
     ·dsimp[D];omega
     ·have bound:=tiny i0 eq.2 opt.1 opt.2.1 (by dsimp[w] at opt;omega)
      dsimp[u] at eq;omega
    ·omega
   rcases split6430 p z with ac|⟨wm,br⟩|ac
   ·apply first;dsimp[w];omega
   ·have wm':w≤ m:=wm
    have mp:0< m:=by omega
    have pos:1≤θ:=by omega
    rcases br with hr|hg
    ·have pl:=p.polar_lower
     have bound:2*w≤a-i-min ((m+1)/2) (θ-m):=by dsimp[w];omega
     by_cases high:(m+1)/2≤θ-m
     ·have d0:18*(u-m)+a+12*d+3*y+3*i+3*((m+1)/2)≤D:=by dsimp[D];omega
      by_cases a0:a=0
      ·have:=plus a0;omega
      ·omega
     ·have d0:18*(u-m)+6*θ+a+3*h+6*i-6*y≤D:=by dsimp[D];omega
      by_cases ii:i=1
      ·omega
      ·have save:=sb (by omega);omega
    ·have wg:w≤m-g:=by clear * - hg gg;dsimp[w];omega
     by_cases large:3*m≤2*θ
     ·have d0:18*(u-m)+4*a+4*d-y+8*g≤D:=by dsimp[D];omega
      by_cases a0:a=0
      ·have:=plus a0;omega
      by_cases bb:b=1
      ·have hhg:=(at_node (by omega)).1
       by_cases gp:0< g<;>omega
      ·have save:=sb (by omega);omega
     obtain ⟨eq,g4⟩:=polar6430 p (by omega)
     clear eq
     by_cases pa:θ-(m+1)/2≤a
     ·have d0:18*(u-m)+a+3*h+6*i≤D:=by dsimp[D];omega
      clear g4
      by_cases a0:a=0
      ·have:=plus a0;omega
      by_cases ii:i=1
      ·omega
      ·have save:=sb (by omega);rcases p.source with y0|y0 <;> omega
     ·have g6:m+(m+1)/2+i-2*d-1≤6*g:=by omega
      have d0:18*(u-m)+4*a+4*d+3*y+4*i-4≤D:=by dsimp[D];omega
      clear g4
      by_cases a0:a=0
      ·have:=plus a0;omega
      by_cases ii:i=1
      ·omega
      ·have save:=sb (by omega);omega
   ·by_cases mn:m=0
    ·apply first;dsimp[w];omega
    have d0:18*u-12*m+a+9*h+12*i-6≤D:=by dsimp[D,w];omega
    omega
  ·dsimp[D]
   by_cases a0:a=0
   ·have:=plus a0;omega
   ·omega
 ·dsimp[D,w]
  by_cases a0:a=0
  ·have:=plus a0;omega
  ·omega
