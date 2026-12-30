import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import Mathlib.Tactic.IntervalCases
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OF" a:arg b:arg c:arg d:arg e:arg => (by clear * - a b c d e;omega)
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
section
variable {r s D u:ℤ}
end
section
variable {r s D u:ℤ}
theorem SLN (ha:0<=a) (MO:a<=4*d+3*y+i) (hi:0<=i/\i<=e/\e<=1)
  (hy:0<=y/\y<=1) (bs:0<=b/\b<=i) (Ov:b=1 ->a=0 ->0<D)
  (MG:r<=a-y-i\/3*r<=4*d+2-2*e)
  (se:0<=s/\s<=3) (du:0<=D/\0<=u) (even:(r+D-2*i+2*a)%4=0)
  (flat:(6*s+r+2*d+y+i-a-2*u)%8=0)
  (pm:a+e-i<r+4*s ->(a+e-i-r)%2=0)
  (node:e=1 ->y=0 ->s=0/\0<r)
  (left:4*d+y-2*r+2*a-3*(a%2)+2*i-b+3*D+5*u<3*s)
  (right:4*d+y-2*r+2*a-3*(a%2)+2*i-b+3*D+5*u<3*(4-s)):
  False:=by
 have ct:(r-a+y+i)%2=0:=OB flat
 let k:ℤ:=(a-y-i-r)/2
 have sr : r=a-y-i-2*k := by unfold k; clear * - ct; omega
 have sd:(d-s-u-k)%4=0:=OC flat sr
 have sc:(a+y-i+2*k-D)%4=0:=OC even sr
 have sl:4*d+3*y+4*i-b-3*(a%2)+3*D+5*u+4*k<3*s:=OC left sr
 have su:4*d+3*y+4*i-b-3*(a%2)+3*D+5*u+4*k<3*(4-s):=OC right sr
 clear left right even flat node
 by_cases hk:0<=k
 .rcases (show s+u+k<=d \/ d<=s+u+k-4 by clear * - sd; omega) with h|h
  .have e0:y=0/\ i=0/\ D=0/\ k=0/\ a%2=1:=by
    clear * - h sl bs du hi hy se hk; omega
   exact OC e0 sc
  .have en:d<0:=by
    by_contra! de
    have wd:d=0/\y=0/\i=0/\a%2=1:=by clear * - de su h hk bs du hi hy; omega
    exact OD wd ha MO
   have eq:y=1/\ i=1/\ d= -1/\ a=0:=OF en ha MO hi hy
   have bc:b=1 /\ D=0:=by clear * - su h eq hk bs du; omega
   have hD:=Ov bc.1 eq.2.2.2
   exact (ne_of_gt hD) bc.2
 have AQr:3*r<=4*d+2-2*e:=OD sr hk MG
 have ap:a%2<=a:=OB ha
 have small:3*(a-a%2)+i-b+2*e+3*D+5*u-2*k-2<3*s/\
   3*(a-a%2)+i-b+2*e+3*D+5*u-2*k-2<3*(4-s):=by
  clear * - sr AQr sl su; omega
 have bd:1<=s/\a<=1/\D<=1/\u<=1/\-3<=k:=by clear * - small ap hi bs hk du; omega
 have pt:=pm (OF sr bd hk hy hi)
 have ey:e=y:=by clear * - pt sr hi hy; omega
 have aa:a%2=a:=OC bd ha
 rw[aa] at sl su
 have dk:3*a-y-3*i-6*k-2<=4*d:=OD sr ey AQr
 have z:0<=d:=OF dk ha hk hy hi
 have step:d=s+u+k \/s+u+k+4<=d:=OF sd bd z se hk
 clear * - step dk ha hk hy hi ey bd se du sc sl su bs
 by_cases cy:y=0<;>by_cases ci:i=0<;>by_cases ca:a=0<;>omega
end
theorem M4g (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (bs:0<=b/\b<=i) (AcL:e=1 ->y=(if 0<g then 1 else 0))
  (rel:l<=2*Z-o) (par:l%2=y) (z0:0<=Z)
  (Ov:b=1 ->a=0 ->m+1<=k+2*i)
  (AYf:i=0 ->m=0 ->a=3 ->h=1 ->Z=1 ->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (hex:H<=Ex) (site:e=1 ->i=0 ->0<a ->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -KZ-1+e<=4*R)
  (one:b=1 ->a=1 ->k= -2 ->0<=R)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%2=0)
  (KX:g-zd-(g-zd)%4<=v):
  0<=3*k-l-3*Z+2*a+2*d-3*(a%2)+13*i-b+6*zd+3*v:=by
 subst G j
 have hm:=p.Sk
 have hu:=p.AD6
 have kd:=p.oA
 have hl:=p.ADp
 have ha:=p.leading
 have hh:=p.middle
 have hy:0<=y/\y<=1:=by have:=p.source;omega
 have hi:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have ho:=p.Zd
 have hf:=p.factor
 have hθ:=p.tX
 have AJO (AVB:θ-m<(m+1)/2):
   θ-m-i-a=2*R/\(y+m+i-a<=4*g\/m+e+(m+1)/2-2*d-1<=6*g):=by
  have OJ:=p.polar AVB
  refine ⟨OJ,?_⟩
  have hq:=p.ADu
  clear * - hq WW OJ hθ ho
  by_cases pos:0<θ-(m+1)/2-a-e+i
  .right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)<=θ-(m+1)/2-a-e+i+1:=by
    exact OB pos
   omega
  .left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=OB pos
   rw[c] at WW
   omega
 have fac:a+h=4*d+3*y:=OC hf ho
 have MO:a<=4*d+3*y+i:=OC fac hh
 have dd : -2*i<=2*d:=by clear * - MO ha hi hy; omega
 have kk:m-2*i<=k:=OB kd
 have pl:=p.AEc
 have rl: -m-2*i-2*a<=4*R:=OD pl hu hm
 have low:0<=k+2*i-m:=OB kk
 have hz:=p.Px
 have hr:0<=v+2*zd/\g-2<=v+2*zd/\g-g%4<=v+2*zd/\g+g%4-4<=v+2*zd:=by
  clear * - g0 go KX hz
  by_cases q:g%4=3<;>omega
 have apr:a%2<=a:=OB ha
 have AQr: -i<=o:=OF MO hy ho hi ha
 by_contra! KG
 have br:3*k-5*Z+4*d+y+2*a-3*(a%2)+12*i<0:=by
  clear * - KG hr hz rel ho bs; omega
 have EJf (mm:m=0): -a-3*i-1+e<=4*R:=by
  have q:=p.Uu
  clear * - ro q mm hi hh ha; omega
 have noleft (sl:Z<= -R) (zm:Z<=m+i\/4*Z<=2*m+a+3*i+1-y):False:=by
  have Kw:m<=8/\k+2*i<=10/\o<=8/\a<=18:=by
   clear * - br sl rl low hm hi bs AQr ha MO ho hy apr zm; omega
  clear * - Kw br sl zm rl kd hm hi bs AQr ha MO ho hy apr even one Ov EJf
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0<;>
   grind (liaSteps:=2600) -ring
 have pos:0<Z:=by
  by_contra! zz
  clear * - br low hm hi bs AQr apr zz dd Ov even MO hy ha; by_cases it:i=0<;>by_cases ao:a=0<;>omega
 have hp:=p.Uu
 have ft:=p.mX
 obtain ⟨h1,h2⟩:=p.AFy pos
 have h4:4*Z<=KZ+1-y:=by clear * - h2 ft hz hy; omega
 have cc:KZ<=2*m+a+3*i\/KZ=4*m+4*i-e:=OD hp hm hh
 have AE6:=p.ALS
 have right:Z+g<= -T:=by
  rcases le_max_iff.mp h1 with h|h
  .exfalso
   apply noleft (OC h hz)
   clear * - h4 cc hy hi; omega
  .exact OB h
 rcases cc with aa|mm
 .have t1: -2*m-a-3*i-1<=4*T:=OC aa ft
  have r1: -2*m-a-3*i-1+e<=4*R:=OC aa ro
  have Kw:g=0/\m<=7/\a<=5/\d<=1:=by
   clear * - t1 right g0 br ha MO hy hi hm ho kd dd low hu hθ
   by_cases it:i=0<;>by_cases ao:a=0<;>omega
  clear * - Kw t1 r1 right br ha MO hy hi hm ho kd low pos flat even rl hu hθ AcL
  obtain ⟨rfl,mc,ac,dc⟩:=Kw
  norm_num at AcL
  interval_cases a<;>by_cases it:i=0<;>first | omega | (interval_cases m<;>omega)
 .have tl: -m-i<=T:=OD mm ft hi
  have hg:Z+g<=m+i:=OC right tl
  by_cases AVB:θ-m<(m+1)/2
  .obtain ⟨pp,MG⟩:=AJO AVB
   have m0:0<m:=OC hu AVB
   let r:=m-4*g
   let s:=g%4
   let D:=k+2*i-m
   let u:=T+m+i
   have bt:b=1 ->a=0 ->0<D:=by
    intro h q
    have h1:=Ov h q
    unfold D; clear * - h1; omega
   have cu:r<= a-y-i\/3*r<=4*d+2-2*e:=by unfold r; clear * - MG; omega
   have se:0<= s/\s<=3:=by unfold s; clear * - g; omega
   have du:0<= D/\0<= u:=by unfold D u; clear * - low tl; omega
   have ev:(r+D-2*i+2*a)%4=0:=by unfold r D; clear * - even; omega
   have fl:(6*s+r+2*d+y+i-a-2*u)%8=0:=by
    unfold s r u; clear * - pp flat ho hθ; omega
   have pm:a+e-i<r+4*s ->(a+e-i-r)%2=0:=by
    have sg:4*s<=4*g:=by unfold s; clear * - g0; omega
    intro lt
    have h:=AE6 m0 (by unfold r at lt; clear * - sg lt; omega)
    unfold r; clear * - h; omega
   have nd:e=1 ->y=0 ->s=0/\0<r:=by
    intro ee yy
    have z:g=0:=by have:=AcL ee; clear * - this yy g0; split at this<;>omega
    unfold r s; clear * - z m0; omega
   apply SLN ha MO hi hy bs bt cu se du ev fl pm nd
   .unfold r s D u; clear * - KG hr right pp ho hθ hz go rel; omega
   .unfold r s D u; clear * - KG hr right pp ho hθ hz go rel; omega
  .have r0:(m+1)/2-i<=a+2*R:=OC pl AVB
   have Kw:m<=16/\k+2*i<=18/\a<=8/\g<=6:=by
    clear * - hg low hm bs hi ha hy ho hθ AVB r0 br g0 pos
    by_cases it:i=0<;>by_cases aa:a=0<;>omega
   clear * - Kw hg right tl hm bs hi ha hy ho hθ AVB r0 br g0 pos flat even one Ov MO kd rl
   by_cases it:i=0<;>by_cases yt:y=0<;>by_cases aa:a=0<;>
    grind (liaSteps:=11000) -ring
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 450000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
