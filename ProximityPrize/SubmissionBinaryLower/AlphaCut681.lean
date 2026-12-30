import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import Mathlib.Tactic.IntervalCases
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
theorem Sj5 (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (bs:0<=b/\b<=i) (AcL:e=1 ->y=(if 0<g then 1 else 0))
  (rel:l<=2*Z-o) (par:l%2=y) (z0:0<=Z)
  (Ov:b=1 ->a=0 ->m+1<=k+2*i)
  (AYf:i=0 ->m=0 ->a=3 ->h=1 ->Z=1 ->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (hex:H<=Ex) (site:e=1 ->i=0 ->0<a ->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -KZ-1+e<=4*R)
  (one:b=1 ->a=1 ->k= -2 ->0<=R)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%4=0)
  (AKY:(k+4*H-2*a-4*R)%8=0) (Aap:(o+2*g-l-2*a-4*R)%8=0)
  (Qw:0<Z ->l=2*Z-o):
  0<=9*k-12*Z+2*a+4*d+28*i:=by
 subst G j
 have ha:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have ho:=p.Zd
 have hm:=p.Sk
 have hu:=p.AD6
 have kd:=p.oA
 have hl:=p.ADp
 have hθ:=p.tX
 have hq:=p.ADu
 have hz:=p.Px
 have hp:=p.Uu
 have ft:=p.mX
 have pl:=p.AEc
 have po:=p.polar
 have bo:=p.AJY
 have pc:=p.AFy
 have pe:=p.ALS
 have hy:0<=y/\y<=1:=by have:=p.source;omega
 have hi:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have fac:a+h=4*d+3*y:=OC hf ho
 have MO:a<=4*d+3*y+i:=OC fac hh
 have dd: -i<=d:=OE MO ha hi hy
 have kk:m-2*i<=k:=OB kd
 have az:a%2<=a:=OB ha
 have AQr:a%2<=d+y+i:=OE MO ha hi hy
 have rl: -m-2*i-2*a<=4*R:=OD pl hu hm
 have h4:0<Z ->4*Z<=KZ+1-y:=by
  intro pos
  have:=(pc pos).2
  exact OE this ft hz hy
 clear * - hi hy ha hh hm kd hl hz ho hf hθ hq po bo ft pc hp AKY Qw fac MO dd kk az h4
 grind (liaSteps:=48000) (splits:=65) -ring
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 750000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
theorem M4f (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (bs:0<=b/\b<=i) (AcL:e=1 ->y=(if 0<g then 1 else 0))
  (rel:l<=2*Z-o) (par:l%2=y) (z0:0<=Z)
  (Ov:b=1 ->a=0 ->m+1<=k+2*i)
  (AYf:i=0 ->m=0 ->a=3 ->h=1 ->Z=1 ->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (hex:H<=Ex) (site:e=1 ->i=0 ->0<a ->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -KZ-1+e<=4*R)
  (one:b=1 ->a=1 ->k= -2 ->0<=R)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%4=0)
  (AKY:(k+4*H-2*a-4*R)%8=0) (Aap:(o+2*g-l-2*a-4*R)%8=0)
  (Qw:0<Z ->l=2*Z-o):
  0<=9*k-12*Z+2*a+4*d+30*i-2*(a%2)+2*H:=by
 have first:=Sj5 p g0 gg yy bs AcL rel par z0 Ov AYf hn hc ex hex site tp ro one WW even flat go AKY Aap Qw
 by_contra! KG
 have A3R:a%2=1/\i=0/\H=0/\9*k-12*Z+2*a+4*d+28*i=0:=by
  have:=p.site
  clear * - first KG this hn even;omega
 obtain ⟨odd,i0,h0,fe⟩:=A3R
 subst G j
 have ha:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have ho:=p.Zd
 have hm:=p.Sk
 have hu:=p.AD6
 have kd:=p.oA
 have hl:=p.ADp
 have hθ:=p.tX
 have hq:=p.ADu
 have hz:=p.Px
 have hp:=p.Uu
 have ft:=p.mX
 have pl:=p.AEc
 have po:=p.polar
 have bo:=p.AJY
 have pc:=p.AFy
 have pe:=p.ALS
 have hy:0<=y/\y<=1:=by have:=p.source;omega
 have hi:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have fac:a+h=4*d+3*y:=OC hf ho
 have MO:a<=4*d+3*y+i:=OC fac hh
 have dd: -i<=d:=OE MO ha hi hy
 have kk:m-2*i<=k:=OB kd
 have az:a%2<=a:=OB ha
 have AQr:a%2<=d+y+i:=OE MO ha hi hy
 have rl: -m-2*i-2*a<=4*R:=OD pl hu hm
 have h4:0<Z ->4*Z<=KZ+1-y:=by
  intro pos
  have:=(pc pos).2
  exact OE this ft hz hy
 subst i H
 have K2:0< Z:=by clear * - fe odd ha hm kk dd; omega
 have k2:k%4=2:=OC even odd
 have XC:=Qw K2
 have p4:=h4 K2
 have Avx:KZ<=2*m+a\/KZ=4*m-e:=OD hm hh hp
 obtain ⟨h1,h2⟩:=pc K2
 rcases Avx with At3|AVB
 .have Dtg:k<=1:=by
   clear * - At3 MO fe kk hm odd p4 hy ha
   omega
  exact OE Dtg kk hm k2
 .have bound:2*a+4*d<=3*k:=by clear * - p4 AVB fe kk hi hy;omega
  have mz:Z<=m:=OE AVB p4 hy hi
  have Bvh:1<=a:=OC odd ha
  have Wu:Z+g<=m:=by
   have K3:0< l:=by clear * - XC fe ho mz kk hy Bvh k2 hm; omega
   exact OE K3 hl hθ XC
  have nz:¬ (m=k/\a=1/\e=0):=by
   rintro ⟨eqm,ea,ez⟩
   have ge:2<=k:=OD hm kk k2
   have par:=pe (OC ge eqm) (OE ge eqm ea ez)
   clear * - par eqm ea ez k2;omega
  have hhg:2*θ<3*m:=by
   by_contra! hge
   have A5B:m=k/\a=1/\y=1/\g=0:=by
    clear * - hge Wu fe kk mz hy Bvh ho hθ g0
    omega
   have eo:e=1:=OD A5B nz hi
   have y0:=AcL eo
   exact OC A5B y0
  have OJ:=po (OB hhg)
  have FHg:m+y-a<=4*g\/3*m-4*d+2*e-2<=12*g:=by
   clear * - OJ WW hθ ho hq
   by_cases pos:0<θ-(m+1)/2-a-e<;>omega
  rcases FHg with EIr|ItW
  .have eq:k=m/\4*g=m+y-a:=by
    clear * - EIr Wu kk fe MO;omega
   clear * - eq OJ k2 hθ ho AKY MO fe Wu kk EIr
   omega
  .clear * - ItW Wu fe kk Bvh nz hi
   omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
