import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import ProximityPrize.SubmissionBinaryLower.AlphaScalar680
import ProximityPrize.SubmissionBinaryLower.AlphaScalar681
import ProximityPrize.SubmissionBinaryLower.AlphaScalar682
import ProximityPrize.SubmissionBinaryLower.AlphaScalar685
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
set_option maxHeartbeats 1800000
namespace BL7
variable {o g a h y m k Q XC R T θ KI z AHT Z A2Q zd i e:ℤ}
theorem STe (data:BL7 o g a h y m k Q XC R T θ KI z AHT Z A2Q zd i e)
  (P wp:ℤ) (wp0:0≤wp) (AFX:P=AHT+2*wp)
  (K2:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤P):
  2*XC+2*Z≤4*k+P+AHT+14*i:=by
 let ep:=(m+1)/2
 let pa:=(max 0 (θ-ep-a)+1)/2
 let pb:=(max 0 (θ-ep-h-i)+1)/2
 have ZB:0<Z→Z≤max (-(zd+R)) (-(KI+T))∧4*Z≤max (A2Q-4*zd) (-(z+4*T)):=by
  simpa only [show -(z+4*T)= -z-4*T by ring] using data.AFy
 rcases data.site with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·have b:=RiB o g a h y m k P Q XC R T θ ep pb pa KI z AHT wp Z A2Q zd
   data.leading (by simpa only [neg_zero] using data.middle) data.factor data.tX data.Sk
   data.AD6 rfl data.oA data.ADp data.source data.ABq
   data.Px data.Zd data.ADu rfl rfl data.polar data.AJY
   wp0 AFX K2 (by simpa only [mul_zero,add_zero,sub_zero] using data.Uu) data.mX ZB
  simpa only [mul_zero,add_zero] using b
 ·have b:=RiD o g a h y m k P Q XC R T θ ep pb pa KI z AHT wp Z A2Q zd
   data.leading (by simpa only [neg_zero] using data.middle) data.factor data.tX data.Sk
   data.AD6 rfl data.oA data.ADp data.source data.ABq
   data.Px data.Zd data.ADu rfl rfl data.polar data.AJY
   wp0 AFX K2 (by simpa only [mul_zero,add_zero,sub_zero] using data.Uu) data.mX ZB
  simpa only [mul_zero,add_zero] using b
 ·have pi:A2Q=max (a+3) (max (4*m+3) (2*m+a+2-h)):=by
   simpa only [mul_one,show 4*m+4-1=4*m+3 by ring] using data.Uu
  exact RiF o g a h y m k P Q XC R T θ ep pb pa KI z AHT wp Z A2Q zd
   data.leading data.middle data.factor data.tX data.Sk data.AD6 rfl
   data.oA data.ADp data.source data.ABq data.Px data.Zd
   data.ADu rfl rfl data.polar data.AJY wp0 AFX K2 pi data.mX ZB
theorem OgX (data:BL7 o g a h y m k Q XC R T θ KI z AHT Z A2Q zd i e)
  (K4:g=KI) (K9:y=z)
  (AcL:e=1→y=(if 0<g then 1 else 0)∧z=(if 0<KI then 1 else 0)):
  3*XC+18*Z≤18*k+4*a+6*AHT+60*i:=by
 let ep:=(m+1)/2
 let pa:=(max 0 (θ-ep-a)+1)/2
 have ZB:0<Z→Z≤max (-(zd+R)) (-(KI+T))∧4*Z≤max (A2Q-4*zd) (-(z+4*T)):=by
  simpa only [show -(z+4*T)= -z-4*T by ring] using data.AFy
 rcases data.site with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 ·have b:=RiC o g a h y m k Q XC R T θ ep pa KI z AHT Z A2Q zd
   data.leading (by simpa only [neg_zero] using data.middle) data.factor data.tX data.Sk
   rfl data.oA data.ADp data.ABq data.Px data.Zd
   data.ADu rfl data.polar data.AEc data.AJY K4 K9
   (by simpa only [mul_zero,add_zero,sub_zero] using data.Uu) data.mX ZB
  simpa only [mul_zero,add_zero] using b
 ·have b:=RiE o g a h y m k Q XC R T θ ep pa KI z AHT Z A2Q zd
   data.leading (by simpa only [neg_zero] using data.middle) data.factor data.tX data.Sk
   rfl data.oA data.ADp data.source data.ABq data.Px data.Zd
   data.ADu rfl data.polar data.AEc data.AJY K4
   (by simpa only [mul_zero,add_zero,sub_zero] using data.Uu) data.mX ZB
  simpa only [mul_zero,add_zero] using b
 ·have pi:A2Q=max (a+3) (max (4*m+3) (2*m+a+2-h)):=by
   simpa only [mul_one,show 4*m+4-1=4*m+3 by ring] using data.Uu
  obtain ⟨hy,hz⟩:=AcL rfl
  exact RiG o g a h y m k Q XC R T θ ep pa KI z AHT Z A2Q zd
   data.leading data.middle data.factor data.tX data.Sk rfl data.oA data.ADp
   data.Px data.Zd data.ADu rfl data.polar data.AEc
   data.AJY hy hz K4 pi data.mX ZB
end BL7
end ProximityPrize.SubmissionBinaryLower.ubQ
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.BL7
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
private theorem K5 (p:Rows) (z:0<Z):
  4*(Z-i)≤a-i+1-j∨
  ((Z-i≤m)∧(Z≤ -R∨Z-i≤m-G))∨
  4*(Z-i)≤2*m+a-h-2*i+1-j:=by
 have hp:=p.Uu
 have hz:=p.Px
 have hj:=p.ABq
 have hs:=p.site
 have ft:=p.mX
 obtain ⟨u,v⟩:=p.AFy z
 have z4:4*Z≤KZ+1-j:=by omega
 have cc:KZ=a+3*i∨KZ=4*m+4*i-e∨KZ=2*m+a+2*i-h:=by omega
 rcases cc with eq|eq|eq
 ·left;omega
 ·have ht: -m-i≤T:=by omega
  right;left;omega
 ·right;right;omega
private theorem K7 (p:Rows) (low:θ-m<(m+1)/2):
  θ-m-i-a=2*R∧j+m+i-a-2*((max 0 (θ-(m+1)/2-a)+1)/2)≤4*G:=by
 have hr:=p.polar low
 exact ⟨hr,by linarith only[hr,p.tX,p.Zd,p.ADu,p.AJY]⟩
theorem Mri (p:Rows) (par:l%2=j):
  l+2*Z+j≤3*k+10*i+a-a%2:=by
 have si:0≤ i:=by have x:=p.site;clear * - x;omega
 have hm:=p.Sk
 have hu:=p.AD6
 have ha:=p.leading
 have hh:=p.middle
 have hj:0≤j∧j≤1:=by have x:=p.ABq;clear * - x;omega
 have th:θ=2*(d+g)+j:=by linarith only[p.tX,p.Zd]
 let r:=(m+1)/2
 have kr:2*r≤k+2*i:=sub_le_iff_le_add.mp p.oA
 have δ:0≤2*r-m∧2*r-m≤1:=by dsimp[r];omega
 have Kw:l-2*i+j≤max 0 (2*m-θ+j):=by
  have hl:=p.ADp
  clear * - hj hl par;omega
 have c4:l-2*i+j≤4*r:=by clear * - Kw hj hm hu δ par;omega
 have last (h:4*(Z-i)≤2*m+a+1):l+2*Z+j≤3*k+10*i+a-a%2:=by
  have strict:2*(Z-i)≤2*r+a-a%2:=by
   clear * - h δ ha;omega
  clear * - kr c4 strict;omega
 by_cases z:0<Z
 ·rcases K5 p z with hA | ⟨wm,br⟩ | hC
  ·apply last;clear * - hA si hj hm;omega
  ·by_cases hi:m+j≤θ
   ·omega
   have ml:0<m:=by omega
   have pos:1≤θ:=by omega
   obtain ⟨eq,g4⟩:=K7 p (by omega)
   rcases br with hR|hG
   ·clear * - Kw kr ha wm δ hj eq hR pos si th hi;omega
   ·let pa:=(max 0 (θ-r-a)+1)/2
    have g4':j+m+i-a-2*pa≤4*G:=g4
    have rx:r≤θ:=by clear * - hu δ;omega
    have aux:j+2*(a%2)+2*pa≤2*(θ-r)+a+i+7*(2*r-m)∨
      (θ=r∧i=0∧2*r=m∧a=1∧j=1∧pa=0):=by
     clear * - hj si ha δ rx th eq
     dsimp[pa]
     by_cases hx:θ-r>a
     ·have hp:2*((max 0 (θ-r-a)+1)/2)≤θ-r-a+1:=by omega
      omega
     ·have hp:(max 0 (θ-r-a)+1)/2=0:=by omega
      by_cases AYf:a≤1<;>omega
    clear * - aux r kr δ wm hG g4' hj Kw ha ml pos th
    rcases aux with aux | ⟨x0,i0,m0,a1,j1,p0⟩
    ·omega
    ·have gr:r+1≤2*G:=by omega
     omega
  ·apply last;clear * - hC si hj hh;omega
 ·apply last;clear * - z si hm ha;omega
theorem SfI (p:Rows) (b:ℤ) (bs:0≤b∧b≤ i)
  (g0:0≤g) (gg:g=G) (yy:y=j)
  (AcL:e=1→y=(if 0<g then 1 else 0)∧j=(if 0<G then 1 else 0))
  (rel:l≤2*Z-o)
  (Ov:b=1→a=0→m+1≤k+2*i)
  (AYf:i=0→m=0→a=3→h=1→Z=1→2≤k):
  3*l+18*Z+max (4*b) (b+3*(a%2))≤18*k+4*a+6*d+60*i:=by
 have si:0≤ i∧i≤e∧e≤1:=by have H:=p.site;clear * - H;omega
 have hm:=p.Sk
 have hu:=p.AD6
 have kd:=p.oA
 have ha:=p.leading
 have hh:=p.middle
 have hy:0≤y∧y≤1:=by have H:=p.source;clear * - H;omega
 have ht:=p.factor
 have ho:=p.Zd
 have hθ:=p.tX
 have K3:=p.OgX gg yy AcL
 by_cases no:b=0∧a%2=0
 ·have yL:=K3
  clear * - K3 no;omega
 clear K3
 let w:=Z-i
 let u:=k+2*i
 let D:=18*u+4*a+12*d+3*y-24*w
 let s:=max (4*b) (b+3*(a%2))
 have kb:m≤u:=by dsimp[u];omega
 have k2:2*((m+1)/2)≤u:=sub_le_iff_le_add.mp kd
 have plus:a=0→m+1≤u:=fun ax=>Ov (by omega) ax
 have su:s≤4:=by dsimp[s];omega
 have sb:b=0→s=3:=by dsimp[s];omega
 have fac:a+h=4*d+3*y:=by omega
 suffices good:s≤D by
  dsimp[D,u,w,s] at good
  clear * - good rel ho yy
  omega
 generalize se:s=S at su sb ⊢
 clear se s
 rename' S=>s
 have lo: -1≤d:=by clear * - fac hy ha hh si;omega
 have ot:o=2*d+y:=by clear * - ho yy;omega
 have Kj:θ=2*d+y+2*g:=by clear * - hθ ot;omega
 have K8:b=0→a%2=1:=by clear * - no;omega
 have L5:0≤u:=hm.trans kb
 clear rel Ov ht ho hθ ot no kd
 by_cases z:0<Z
 ·by_cases neg:d=-1
  ·have K6:i=1∧a=0∧h = -1∧y=1:=by clear * - neg fac hy ha hh si;omega
   have k1:=plus K6.2.1
   have pl:=p.AEc
   have few:4*w≤3*m:=by
    have MG:=K5 p z
    clear * - K6 hu hm pl neg Kj MG yy gg
    dsimp[w]
    rcases MG with ac|⟨_,hr|hg⟩|ac<;>omega
   clear * - k1 K6 su neg few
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
    ·by_cases Tj:h= -1
     ·by_cases al:a≤6
      ·dsimp[D];omega
      ·omega
     ·omega
    have i0:i=0:=by omega
    have b0:b=0:=by omega
    have save:=sb b0
    have odd:a%2=1:=K8 b0
    by_cases small:a+3*h<9
    ·have opt:(a=7∧h=0∧y=1∧w=1)∨(a=3∧h=1∧y=0∧w=1):=by
      have yy0:=p.source
      clear * - small fac yy0 odd i0 aa hh wp
      rcases yy0 with y0|y0<;>omega
     rcases opt with opt|opt
     ·dsimp[D];omega
     ·have bound:=AYf i0 eq.2 opt.1 opt.2.1 (by dsimp[w] at opt;omega)
      dsimp[u] at eq;omega
    ·omega
   rcases K5 p z with ac|⟨wm,br⟩|ac
   ·apply first;dsimp[w];omega
   ·have L6:w≤m:=wm
    have mp:0<m:=by omega
    have pos:1≤θ:=by omega
    rcases br with hr|hg
    ·have pl:=p.AEc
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
     by_cases ZU:3*m≤2*θ
     ·have d0:18*(u-m)+4*a+4*d-y+8*g≤D:=by dsimp[D];omega
      by_cases a0:a=0
      ·have:=plus a0;omega
      by_cases bb:b=1
      ·have hhg:=(AcL (by omega)).1
       by_cases gp:0<g<;>omega
      ·have save:=sb (by omega);omega
     obtain ⟨eq,g4⟩:=K7 p (by omega)
     clear eq
     by_cases pa:θ-(m+1)/2≤a
     ·have d0:18*(u-m)+a+3*h+6*i≤D:=by dsimp[D];omega
      clear g4
      by_cases a0:a=0
      ·have:=plus a0;omega
      by_cases ii:i=1
      ·omega
      ·have save:=sb (by omega);rcases p.source with y0|y0<;>omega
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
