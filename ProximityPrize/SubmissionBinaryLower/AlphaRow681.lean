import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import Mathlib.Tactic.IntervalCases
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
section
set_option maxHeartbeats 5600000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
set_option maxHeartbeats 6500000 in
theorem Rsp (p:Rows) (bs:0<=b/\b<=i)
  (g0:0<=g) (gg:g=G) (yy:y=j)
  (AcL:e=1 ->y=(if 0<g then 1 else 0)/\j=(if 0<G then 1 else 0))
  (rel:l<=2*Z-o) (par:l%2=y) (z0:0<=Z)
  (Ov:b=1 ->a=0 ->m+1<=k+2*i)
  (AYf:i=0 ->m=0 ->a=3 ->h=1 ->Z=1 ->2<=k)
  (ke:k%2=0) (v:ℤ) (prod:R+T-(R+T)%2<=v):
  0<=234*k-260*Z+72*a+104*d-36*(a%2)+780*i-36*b+26*v:=by
 subst G j
 have hm:=p.Sk
 have hu:=p.AD6
 have kd:=p.oA
 have hl:=p.ADp
 have ha:=p.leading
 have hh:=p.middle
 have hy:0<=y/\y<=1:=by have:=p.source;omega
 have hi:0<=i/\i<=1:=by have:=p.site;omega
 have ho:=p.Zd
 have hf:=p.factor
 have hθ:=p.tX
 have AJO (AVB:θ-m<(m+1)/2):
   θ-m-i-a=2*R/\(y+m+i-a<=4*g\/m+i+(m+1)/2-2*d-1<=6*g):=by
  have OJ:=p.polar AVB
  refine ⟨OJ,?_⟩
  have hq:=p.ADu
  have ADK:=p.AJY
  clear * - hq ADK OJ hθ ho
  by_cases pos:0<θ-(m+1)/2-a
  .right
   have c:2*((max 0 (θ-(m+1)/2-a)+1)/2)<=θ-(m+1)/2-a+1:=by
    exact OB pos
   omega
  .left
   have c:(max 0 (θ-(m+1)/2-a)+1)/2=0:=OB pos
   rw[c] at ADK
   omega
 have fac:a+h=4*d+3*y:=OC hf ho
 have MO:a<=4*d+3*y+i:=OC fac hh
 have dd : -2*i  <=  2*d:=by clear * - MO ha hi hy; omega
 have kk:m-2*i<=k:=OB kd
 have pl:=p.AEc
 have rl: -m-2*i-2*a<=4*R:=OD pl hu hm
 have ft:=p.mX
 have hp:=p.Uu
 have lower:4*Z<=KZ+1-y:=by
  by_cases z:0<Z
  .have hz:=p.Px
   obtain ⟨_,ll⟩:=p.AFy z
   clear * - ll ft hz hy; omega
  .clear * - z hp ha hi hy; omega
 have cc:KZ=a+3*i\/KZ=4*m+4*i-e\/KZ=2*m+a+2*i-h:=OB hp
 have he:i<=e/\e<=1:=by have:=p.site;omega
 have P:0<=117*k-130*Z+36*a+52*d-18*(a%2)+390*i-18*b+13*v:=by
  by_contra! KG
  have AHd:117*(k+2*i-m)+117*m-130*Z+36*a+52*d-18*(a%2)+156*i-18*b+13*R+13*T<=12:=by
   clear * - KG prod
   omega
  by_cases mp:m=0
  .have eq:KZ=a+3*i:=by clear * - hp ha hh mp hi he; omega
   rw[eq] at ft lower
   have K2: -130*Z+36*a+52*d-18*(a%2)+138*i+13*R+13*T<=12:=by
    clear * - AHd kk bs mp
    omega
   by_cases low:Z<=i
   .have cost:105*a+208*d-72*(a%2)-33*i<=61:=by
     clear * - low mp K2 rl ft
     omega
    have bound:a<=1:=by clear * - cost MO hi hy; by_cases d0:0<=d<;>omega
    have tt: -i<=T:=OD bound hi ft
    have rr : -i<=R:=by clear * - bound mp hi rl; omega
    have d0:d>=0:=by
     clear * - bound tt rr low K2 mp hi hy ha MO lower
     by_cases ix:i=0<;>omega
    clear * - rr tt d0 low KG prod bound ha kk mp bs Ov hi
    by_cases u:a=0<;>by_cases ix:i=0<;>omega
   .have bound:i=0/\a=3/\y=0/\Z=1/\d=1/\h=1:=by
     have DgM:3+i+y<=a:=OC low lower
     have dx:1<=d:=OD DgM MO hy
     have cost: -25*a+208*d-72*(a%2)+97*i+130*y+130*(a+3*i+1-y-4*Z)+26*(2*R+a+i)<=191:=by
      exact OC ft K2
     have rr:0<=2*R+a+i:=OC rl mp
     have AD1:4*Z=a+3*i+1-y:=by
      have Ftc:108*d-72*(a%2)+72*i+55*y+130*(a+3*i+1-y-4*Z)<=191:=by
       exact OD cost MO rr
      clear * - dx Ftc lower hi hy
      by_contra ht
      have w:i=0/\y=0/\a+3*i+1-y-4*Z=1:=by omega
      omega
     have K5:1-y<=2*R+a+i:=OD AD1 rr hy
     have AAO: -25*a+208*d-72*(a%2)+97*i+104*y<=165:=by
      exact OD AD1 cost K5
     clear * - dx AD1 AAO DgM hi hy fac hh
     by_cases ix:i=0<;>by_cases yy:y=0<;>omega
    clear * - bound mp AYf AHd ft rl bs
    omega
  have eq:KZ=4*m+4*i-e:=by
   rcases cc with eq|eq|eq
   .clear * - eq ft lower AHd kd hm ha hi MO dd rl hy bs mp
    omega
   .exact eq
   .clear * - eq ft lower AHd kd hm ha hi MO dd rl hy bs hh mp
    by_cases dx:d= -1<;>omega
  have tl : -m-i  <=  T:=by clear * - eq he hi ft; omega
  have zl:Z  <=  m+i:=by clear * - eq he hi lower hy; omega
  have pos:0< Z:=by clear * - AHd tl hm mp ha dd hi rl bs kk; omega
  have hz:=p.Px
  obtain ⟨u,_⟩:=p.AFy pos
  have hg:Z<=m+i-g:=by
   have cases:Z<= -R\/Z<=m+i-g:=OD tl hz u
   rcases cases with hr|hg
   .have only:m=2/\i=0/\d=0/\a=3:=by
     clear * - hr tl zl hi ha hy rl MO hm mp AHd kd bs
     by_cases dx:d<=0
     .by_cases sx:a<=1
      .omega
      .by_cases ax:a=3<;>by_cases it:i=0<;>omega
     .omega
    clear * - only tl zl KG prod rl bs kk
    omega
   .exact hg
  have q:117*(k+2*i-m)-26*m+36*a+52*d-18*(a%2)+13*i-18*b+13*R+130*g<=12:=by
   clear * - AHd hg tl
   omega
  have extra (aa:a=0):b  <=  k+2*i-m:=by clear * - aa bs Ov hi kk; omega
  have K3:d>=0\/(d= -1/\i=1/\y=1/\a=0):=by clear * - hi hy MO ha; omega
  by_cases AVB:θ-m<(m+1)/2
  .obtain ⟨pp,f⟩:=AJO AVB
   have r0:234*(k+2*i-m)-65*m+59*a+130*d-36*(a%2)+13*i-36*b+13*y+286*g<=24:=by
    clear * - q pp ho hθ
    omega
   have K4:m=2/\i=0/\((a=0/\d=1/\0<=R)\/(a=3/\d=0/\ -2<=R)):=by
    clear * - r0 f hi hy ha MO kd kk bs hm mp g0 K3 extra pp hθ ho
    rcases f with f|f
    .have low:234*(k+2*i-m)-6*a+130*d-36*(a%2)+78*i-36*b+78*y+26*g<=24:=by
      exact OC f r0
     rcases K3 with ds|ds
     .have Ftc:234*(k+2*i-m)+106*d-36*(a%2)+36*i+60*y+26*g<=24:=by
       exact OD low MO bs
      have EI0:g=0/\d=0/\k+2*i=m:=by
       have dc:d=0:=by clear * - Ftc ds hi hy kk g0; omega
       have Hrl:0<=  -36*(a%2)+36*i+60*y:=by
        clear * - dc hi hy MO ha
        by_cases aa:a=0<;>by_cases yy:y=0<;>omega
       clear * - Ftc dc kk g0 Hrl
       omega
      have main:a=3/\y=1/\i=0:=by
       clear * - low EI0 hm mp f hi hy ha MO bs
       by_cases yy:y=0<;>omega
      clear * - main EI0 mp hm f kd pp hθ ho
      omega
     .have hb:=extra ds.2.2.2
      clear * - low hb kd ds g0
      omega
    .have low:702*(k+2*i-m)+177*a+130*d-108*(a%2)+169*i-108*b+39*y+78*g<=202:=by
      exact OC f r0
     have AAO:0<=234*(k+2*i-m)+59*a-36*(a%2)+13*i-36*b:=by
      clear * - kd ha hi bs extra
      by_cases aa:a=0<;>omega
     rcases K3 with ds|ds
     .have dx:d=1/\g=0:=by
       have lift:0<=702*(k+2*i-m)+177*a-108*(a%2)+169*i-108*b:=by
        exact OC AAO hi
       have EqZ:130*d+78*g<=202:=OD low lift hy
       have mass: -65*m+130*d+286*g<=24:=OD r0 AAO hy
       clear * - f EqZ mass hm mp ds hi g0
       by_cases d0:d=0
       .have mq:m<=4*g:=OD d0 f hi
        omega
       .omega
      have main:m=2/\i=0:=by clear * - dx mp hm f r0 AAO hi hy; omega
      have KX:59*a-36*(a%2)+13*y  <=  24:=by clear * - r0 main dx bs kd; omega
      clear * - main KX ha hy dx pp hθ ho
      by_cases aa:a=0<;>omega
     .clear * - AAO f r0 hi hy hm mp ds g0
      omega
   clear * - K4 tl zl KG prod bs kk
   omega
  .have lo:(m+1)/2-i<=a+2*R:=OC AVB pl
   have AAO:0<=468*(k+2*i-m)+118*a-72*(a%2)+26*i-72*b:=by
    clear * - ha hi bs extra kd
    by_cases aa:a=0<;>omega
   have KX: -91*m+208*d+520*g<=48:=OD AAO q lo
   have small:m=2/\d=1/\g=0:=by
    clear * - AVB KX ho hθ hm mp g0 hy
    omega
   clear * - small lo q extra hi ha bs kd
   by_cases aa:a=0<;>by_cases it:i=0<;>omega
 linarith only[P]
end
