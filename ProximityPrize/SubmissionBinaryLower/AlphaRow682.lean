import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import Mathlib.Tactic.IntervalCases
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OF" a:arg b:arg c:arg d:arg e:arg => (by clear * - a b c d e;omega)
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
theorem Jrp (p:Rows) (bs:0<=b/\b<=i)
  (g0:0<=g) (gg:g=G) (yy:y=j)
  (AcL:e=1 ->y=(if 0<g then 1 else 0)/\j=(if 0<G then 1 else 0))
  (rel:l<=2*Z-o) (par:l%2=y) (z0:0<=Z)
  (Ov:b=1 ->a=0 ->m+1<=k+2*i)
  (AYf:i=0 ->m=0 ->a=3 ->h=1 ->Z=1 ->2<=k)
  (ke:k%2=0) (v:ℤ) (prod:(R+T)%2=0) (gd:g-zd-(g-zd)%2<=v):
  0<=k-2*Z+a+2*d-a%2+6*i-2*b+4*zd+2*v:=by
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
 have dd: -2*i<=2*d:=OE MO ha hi hy
 have kk:m-2*i<=k:=OB kd
 have pl:=p.AEc
 have rl : -m-2*i-2*a<=4*R:=by clear * - pl hu hm; omega
 have ft:=p.mX
 have hp:=p.Uu
 have lower:4*Z<=KZ+1-y:=by
  by_cases z:0<Z
  .have hz:=p.Px
   obtain ⟨_,ll⟩:=p.AFy z
   exact OE ll ft hz hy
  .exact OF z hp ha hi hy
 have cc:KZ=a+3*i\/KZ=4*m+4*i-e\/KZ=2*m+a+2*i-h:=OB hp
 have AHd:0<=4*zd+2*v:=by
  have hz:=p.Px
  clear * - gd g0 hz
  omega
 rcases cc with eq|eq|eq
 .rw[eq] at lower
  clear * - lower hi hy ha MO hm kk bs AHd
  omega
 .have he:i<=e/\e<=1:=by have:=p.site;omega
  have tl: -m-i<=T:=OE eq he hi ft
  by_cases pos:0<Z
  .have hz:=p.Px
   obtain ⟨u,_⟩:=p.AFy pos
   have cases:Z<=-R\/Z<=-g-T:=OC hz u
   rcases cases with hr|hg
   .clear * - hr hm hi hy ha MO dd rl kk bs AHd
    omega
   .have gL:2*g-2<=4*zd+2*v:=OC gd hz
    have zy:Z<=m+i-g:=OC hg tl
    by_cases AVB:θ-m<(m+1)/2
    .obtain ⟨pp,f⟩:=AJO AVB
     by_contra KG
     have cost:2*d+2*(i-b)+2*(T+m+i)+2*(zd+1-(g-zd)%2)+
       (a-a%2)+(k+2*i-m)+(4*g-m)<=0:=by
      clear * - gd hg KG ke
      omega
     have af:a%2<=a:=OB ha
     have oi:a%2<=o+i:=by
      clear * - ho MO ha hi hy
      by_cases w:a=0<;>omega
     have odd:g%2=1/\m%2=0/\T=-m-i/\b=i/\k+2*i=m:=by
      have close:T+m+i=0/\zd+1-(g-zd)%2=0/\i-b=0/\k+2*i-m=0:=by
       clear * - cost oi ho tl bs kk f af dd hi hy hz
       rcases f with f|f<;>omega
      clear * - close hz ke; omega
     obtain ⟨odd,mm,te,bi,km⟩:=odd
     have pos:a=0 ->i=0:=OE bi km Ov hi
     have AD1:2*d+(a-a%2)+(4*g-m)<=0:=by
      clear * - cost km te bi hz
      omega
     clear * - AD1 pp f odd mm te pos MO prod hi hy ha ho hθ oi dd af
     rcases f with f|f
     .have sat:o+i=a%2/\4*g-m=y+i-a:=by
       exact OE f AD1 oi ho
      have oy:o=y:=by clear * - sat ho hi hy MO pos ha; omega
      clear * - sat oy pp hθ odd mm te prod
      omega
     .have sat:4*g-m= -2*d/\a=a%2:=by
       clear * - AD1 f dd hi af mm; omega
      have oy:y+i=a:=by
       clear * - sat pp ho hθ mm hy hi pos; omega
      clear * - sat oy pp ho hθ odd mm te prod
      omega
    .clear * - AVB zy gL AHd kd MO ho hθ g0 bs ha hi hy
     omega
  .clear * - pos hm hi ha kk bs AHd dd
   omega
 .rw[eq] at lower
  clear * - lower hi hy ha MO fac kk ke bs AHd
  omega
theorem OY7 (p:Rows) (bs:0<=b/\b<=i)
  (g0:0<=g) (gg:g=G) (yy:y=j)
  (AcL:e=1 ->y=(if 0<g then 1 else 0)/\j=(if 0<G then 1 else 0))
  (rel:l<=2*Z-o) (par:l%2=y) (z0:0<=Z)
  (Ov:b=1 ->a=0 ->m+1<=k+2*i)
  (AYf:i=0 ->m=0 ->a=3 ->h=1 ->Z=1 ->2<=k)
  (ke:k%2=0) (v:ℤ) (prod:(R+T)%2=0) (gd:g-zd-(g-zd)%2<=v):
  0<=8*k-12*Z+3*a+6*d+o-2*(a%2)+31*i-4*b+8*zd+4*v:=by
 have WW:=Jrp p bs g0 gg yy AcL rel par z0 Ov AYf ke v prod gd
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
 have dd: -2*i<=2*d:=OE MO ha hi hy
 have kk:m-2*i<=k:=OB kd
 have pl:=p.AEc
 have rl : -m-2*i-2*a<=4*R:=by clear * - pl hu hm; omega
 have ft:=p.mX
 have hp:=p.Uu
 have lower:4*Z<=KZ+1-y:=by
  by_cases z:0<Z
  .have hz:=p.Px
   obtain ⟨_,ll⟩:=p.AFy z
   exact OE ll ft hz hy
  .exact OF z hp ha hi hy
 have cc:KZ=a+3*i\/KZ=4*m+4*i-e\/KZ=2*m+a+2*i-h:=OB hp
 have AHd:0<=4*zd+2*v:=by
  have hz:=p.Px
  clear * - gd g0 hz
  omega
 rcases cc with eq|eq|eq
 .rw[eq] at lower
  clear * - lower hi hy ha MO hm kk bs AHd ho ke Ov
  omega
 .have he:i<=e/\e<=1:=by have:=p.site;omega
  have tl: -m-i<=T:=OE eq he hi ft
  by_cases pos:0<Z
  .have hz:=p.Px
   obtain ⟨u,_⟩:=p.AFy pos
   have cases:Z<=-R\/Z<=-g-T:=OC hz u
   rcases cases with hr|hg
   .have zm:Z<=m+i:=OF lower eq he hi hy
    clear * - hr zm hm hi hy ha MO dd rl kk bs AHd ho ke Ov
    by_cases dp:0<d
    .omega
    by_cases dn:d<0
    .by_cases b1:b=1
     .have a0:a=0:=by omega
      have b':=Ov b1 a0
      omega
     .omega
    by_cases y0:y=0<;>omega
   .have gL:2*g-2<=4*zd+2*v:=OC gd hz
    have zy:Z<=m+i-g:=OC hg tl
    by_cases BHa:k= -2
    .have C1H:i=1/\m=0/\g=0/\Z=1:=by clear * - BHa kk hi hm zy g0 pos; omega
     have nonneg:0<=d:=OF C1H hu hθ ho hy
     clear * - C1H nonneg Ov BHa AHd ho hy ha bs
     by_cases b1:b=1
     .have ap:0<a:=by omega
      omega
     .omega
    suffices bound:0<=6*k-8*Z+a+4*d+y+19*i by
     linarith only[WW,bound,ho]
    by_cases AVB:θ-m<(m+1)/2
    .obtain ⟨pp,f⟩:=AJO AVB
     clear * - pp f ke ho MO hθ ha hi hy kk zy
     rcases f with f|f
     .omega
     have Kw: -1<=6*k-8*Z+a+4*d+y+19*i:=by
      clear * - f MO ha hi kk zy
      omega
     by_cases km:k=m-2*i
     .have odd:(a+y+i)%2=0:=OF pp km hθ ho ke
      clear * - odd Kw
      omega
     .omega
    .clear * - AVB zy kk MO ho hθ g0 ha hi hy ke hm pos BHa
     by_cases i0:i=0<;>omega
  .clear * - pos hm hi ha kk bs AHd dd ho hy Ov ke MO
   omega
 .rw[eq] at lower
  clear * - lower hi hy ha MO fac kk ke bs AHd ho Ov hm
  omega
set_option maxHeartbeats 6500000 in
theorem Rsq (p:Rows) (bs:0<=b/\b<=i)
  (g0:0<=g) (gg:g=G) (yy:y=j)
  (AcL:e=1 ->y=(if 0<g then 1 else 0)/\j=(if 0<G then 1 else 0))
  (rel:l<=2*Z-o) (par:l%2=y) (z0:0<=Z)
  (Ov:b=1 ->a=0 ->m+1<=k+2*i)
  (AYf:i=0 ->m=0 ->a=3 ->h=1 ->Z=1 ->2<=k)
  (ke:k%2=0) (v:ℤ) (prod:(R+T)%2=0) (gd:g-zd-(g-zd)%2<=v):
  0<=37*k-6*l-38*Z+7*a+14*d-a%2+124*i-4*b+4*zd+2*v:=by
 have WW:=Jrp p bs g0 gg yy AcL rel par z0 Ov AYf ke v prod gd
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
 have dd: -2*i<=2*d:=OE MO ha hi hy
 have kk:m-2*i<=k:=OB kd
 have pl:=p.AEc
 have rl : -m-2*i-2*a  <=  4*R:=by clear * - pl hu hm; omega
 have ft:=p.mX
 have hp:=p.Uu
 have lower:4*Z<=KZ+1-y:=by
  by_cases z:0<Z
  .have hz:=p.Px
   obtain ⟨_,ll⟩:=p.AFy z
   exact OE ll ft hz hy
  .exact OF z hp ha hi hy
 have cc:KZ=a+3*i\/KZ=4*m+4*i-e\/KZ=2*m+a+2*i-h:=OB hp
 have AHd:0<=4*zd+2*v:=by
  have hz:=p.Px
  clear * - gd g0 hz
  omega
 rcases cc with eq|eq|eq
 .rw[eq] at lower
  clear * - lower hi hy ha MO hm kk bs AHd ho ke Ov rel AYf fac
  by_cases ix:i=0<;>by_cases yy:y=0<;>omega
 .have he:i<=e/\e<=1:=by have:=p.site;omega
  have tl: -m-i<=T:=OE eq he hi ft
  by_cases pos:0<Z
  .have hz:=p.Px
   obtain ⟨u,_⟩:=p.AFy pos
   have cases:Z<= -R\/Z<= -g-T:=OC hz u
   rcases cases with hr|hg
   .have zm:Z<=m+i:=OF lower eq he hi hy
    clear * - hr zm hm hi hy ha MO dd rl kk bs AHd ho ke Ov rel
    by_cases dp:0<d
    .omega
    by_cases dn:d<0
    .by_cases b1:b=1
     .have a0:a=0:=by omega
      have b':=Ov b1 a0
      omega
     .omega
    by_cases y0:y=0<;>omega
   .have gL:2*g-2<=4*zd+2*v:=OC gd hz
    have zy:Z<=m+i-g:=OC hg tl
    by_cases BHa:k= -2
    .have C1H:i=1/\m=0/\g=0/\Z=1:=by clear * - BHa kk hi hm zy g0 pos; omega
     have nonneg:0<=d:=OF C1H hu hθ ho hy
     clear * - C1H nonneg Ov BHa AHd ho hy ha bs rel
     by_cases b1:b=1
     .have ap:0<a:=by omega
      omega
     .omega
    suffices bound:0<=6*k-8*Z+a+4*d+y+19*i by
     linarith only[WW,bound,ho,rel,bs.1,bs.2]
    by_cases AVB:θ-m<(m+1)/2
    .obtain ⟨pp,f⟩:=AJO AVB
     clear * - pp f ke ho MO hθ ha hi hy kk zy
     rcases f with f|f
     .omega
     have Kw: -1<=6*k-8*Z+a+4*d+y+19*i:=by
      clear * - f MO ha hi kk zy
      omega
     by_cases km:k=m-2*i
     .have odd:(a+y+i)%2=0:=OF pp km hθ ho ke
      clear * - odd Kw
      omega
     .omega
    .clear * - AVB zy kk MO ho hθ g0 ha hi hy ke hm pos BHa
     by_cases i0:i=0<;>omega
  .clear * - pos hm hi ha kk bs AHd dd ho hy Ov ke MO rel
   omega
 .rw[eq] at lower
  clear * - lower hi hy ha MO fac kk ke bs AHd ho Ov hm rel
  omega
end
