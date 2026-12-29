import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
section
variable {r s D u:ℤ}
end
section
variable {r s D u:ℤ}
theorem uCNa (ha:0<=a) (fee:a<=4*d+3*y+i) (hi:0 <= i/\i<=e/\e<=1)
  (hy:0<=y/\y<=1) (bs:0<=b/\b <= i) (boost:b=1 -> a=0 -> 0< D)
  (cut:r<=a-y-i\/3*r<=4*d+2-2*e)
  (se:0 <= s/\s<=3) (du:0<=D/\0<=u) (even:(r+D-2*i+2*a)%4=0)
  (flat:(6*s+r+2*d+y+i-a-2*u)%8=0)
  (pm:a+e-i< r+4*s -> (a+e-i-r)%2=0)
  (node:e=1 -> y=0 -> s=0/\0< r)
  (left:4*d+y-2*r+2*a-3*(a%2)+2*i-b+3*D+5*u<3*s)
  (right:4*d+y-2*r+2*a-3*(a%2)+2*i-b+3*D+5*u<3*(4-s)) :
  False:=by
 have ct : (r-a+y+i)%2=0 := by clear * - flat; omega
 let k:ℤ := (a-y-i-r)/2
 have sr : r=a-y-i-2*k := by unfold k; clear * - ct; omega
 have sd : (d-s-u-k)%4=0 := by clear * - flat sr; omega
 have sc : (a+y-i+2*k-D)%4=0 := by clear * - even sr; omega
 have sl : 4*d+3*y+4*i-b-3*(a%2)+3*D+5*u+4*k<3*s := by clear * - left sr; omega
 have su : 4*d+3*y+4*i-b-3*(a%2)+3*D+5*u+4*k<3*(4-s) := by clear * - right sr; omega
 clear left right even flat node
 by_cases hk:0<=k
 .rcases (show s+u+k<=d \/ d<=s+u+k-4 by clear * - sd; omega) with h|h
  .have e0:y=0 /\ i=0 /\ D=0 /\ k=0 /\ a%2=1:=by
    clear * - h sl bs du hi hy se hk; omega
   clear * - e0 sc; omega
  .have en:d<0:=by
    by_contra! de
    have wd:d=0/\y=0/\i=0/\a%2=1:=by clear * - de su h hk bs du hi hy; omega
    clear * - wd ha fee; omega
   have eq:y=1 /\ i=1 /\ d= -1 /\ a=0:=by clear * - en ha fee hi hy; omega
   have bc:b=1 /\ D=0:=by clear * - su h eq hk bs du; omega
   have hD:=boost bc.1 eq.2.2.2
   exact (ne_of_gt hD) bc.2
 have cheap:3*r<=4*d+2-2*e:=by clear * - sr hk cut; omega
 have ap:a%2<=a:=by clear * - ha; omega
 have small:3*(a-a%2)+i-b+2*e+3*D+5*u-2*k-2<3*s /\
   3*(a-a%2)+i-b+2*e+3*D+5*u-2*k-2<3*(4-s):=by
  clear * - sr cheap sl su; omega
 have bd:1<=s/\a<=1/\D<=1/\u<=1/\-3<=k:=by clear * - small ap hi bs hk du; omega
 have pt:=pm (by clear * - sr bd hk hy hi; omega)
 have ey:e=y:=by clear * - pt sr hi hy; omega
 have aa:a%2=a:=by clear * - bd ha; omega
 rw[aa] at sl su
 have dk : 3*a-y-3*i-6*k-2<=4*d:=by clear * - sr ey cheap;omega
 have z:0<=d:=by clear * - dk ha hk hy hi; omega
 have step:d=s+u+k \/ s+u+k+4<=d:=by clear * - sd bd z se hk; omega
 clear * - step dk ha hk hy hi ey bd se du sc sl su bs
 by_cases cy:y=0<;>by_cases ci:i=0<;>by_cases ca:a=0<;>omega
end
theorem uBFG (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (bs:0<=b/\b <= i) (at_node:e=1 -> y=(if 0<g then 1 else 0))
  (rel:l<=2*Z-o) (par:l%2=y) (z0:0<=Z)
  (boost:b=1 -> a=0 -> m+1<=k+2*i)
  (tiny:i=0 -> m=0 -> a=3 -> h=1 -> Z=1 -> 2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (hex:H<= Ex) (site:e=1 -> i=0 -> 0< a -> 1<=Ex)
  (tp:0<=T+k+3*i) (ro : -π₀-1+e<=4*R)
  (one:b=1 -> a=1 -> k= -2 -> 0<= R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%2=0)
  (pay:g-zd-(g-zd)%4<= v) :
  0<=3*k-l-3*Z+2*a+2*d-3*(a%2)+13*i-b+6*zd+3*v:=by
 subst G j
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have ha:=p.leading
 have hh:=p.middle
 have hy:0<= y/\y<=1:=by have:=p.source; omega
 have hi:0<= i/\i<= e/\e<=1:=by have:=p.site; omega
 have ho:=p.second_factor
 have hf:=p.factor
 have hθ:=p.wronskian
 have hard (heavy:θ-m<(m+1)/2) :
   θ-m-i-a=2*R/\(y+m+i-a<=4*g\/m+e+(m+1)/2-2*d-1<=6*g):=by
  have pol:=p.polar heavy
  refine ⟨pol, ?_⟩
  have hq:=p.second_wronskian
  clear * - hq sharp pol hθ ho
  by_cases pos:0<θ-(m+1)/2-a-e+i
  .right
   have c:2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2)<=θ-(m+1)/2-a-e+i+1:=by
    clear * - pos; omega
   omega
  .left
   have c:(max 0 (θ-(m+1)/2-a-e+i)+1)/2=0:=by clear * - pos; omega
   rw[c] at sharp
   omega
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have fee:a<=4*d+3*y+i:=by clear * - fac hh; omega
 have dd : -2*i<=2*d:=by clear * - fee ha hi hy; omega
 have kk:m-2*i<=k:=by clear * - kd; omega
 have pl:=p.polar_lower
 have rl : -m-2*i-2*a<=4*R:=by clear * - pl hu hm; omega
 have low:0<=k+2*i-m:=by clear * - kk; omega
 have hz:=p.denominator
 have hr:0<=v+2*zd/\g-2<=v+2*zd/\g-g%4<=v+2*zd/\g+g%4-4<=v+2*zd:=by
  clear * - g0 go pay hz
  by_cases q:g%4=3<;>omega
 have apr:a%2<= a:=by clear * - ha; omega
 have cheap : -i<= o:=by clear * - fee hy ho hi ha; omega
 by_contra! bad
 have br:3*k-5*Z+4*d+y+2*a-3*(a%2)+12*i<0:=by
  clear * - bad hr hz rel ho bs; omega
 have root0 (mm:m=0) : -a-3*i-1+e<=4*R:=by
  have q:=p.quartic
  clear * - ro q mm hi hh ha; omega
 have noleft (sl:Z<= -R) (zm:Z<= m+i\/4*Z<=2*m+a+3*i+1-y):False:=by
  have cap:m<=8/\k+2*i<=10/\o<=8/\a<=18:=by
   clear * - br sl rl low hm hi bs cheap ha fee ho hy apr zm; omega
  clear * - cap br sl zm rl kd hm hi bs cheap ha fee ho hy apr even one boost root0
  by_cases ii:i=0<;>by_cases yy:y=0<;>by_cases aa:a=0 <;>
   grind (liaSteps:=2600) -ring
 have pos:0< Z:=by
  by_contra! zz
  clear * - br low hm hi bs cheap apr zz dd boost even fee hy ha; by_cases it:i=0<;>by_cases ao:a=0<;>omega
 have hp:=p.quartic
 have ft:=p.fourth
 obtain ⟨h1,h2⟩:=p.second_companion pos
 have h4:4*Z<=π₀+1-y:=by clear * - h2 ft hz hy; omega
 have cc:π₀<=2*m+a+3*i\/π₀=4*m+4*i-e:=by clear * - hp hm hh; omega
 have parity:=p.parity37
 have right:Z+g<= -T:=by
  rcases le_max_iff.mp h1 with h|h
  .exfalso
   apply noleft (by clear * - h hz; omega)
   clear * - h4 cc hy hi; omega
  .clear * - h; omega
 rcases cc with aa|mm
 .have t1 : -2*m-a-3*i-1<=4*T:=by clear * - aa ft; omega
  have r1 : -2*m-a-3*i-1+e<=4*R:=by clear * - aa ro; omega
  have cap:g=0/\m<=7/\a<=5/\d<=1:=by
   clear * - t1 right g0 br ha fee hy hi hm ho kd dd low hu hθ
   by_cases it:i=0<;>by_cases ao:a=0<;>omega
  clear * - cap t1 r1 right br ha fee hy hi hm ho kd low pos flat even rl hu hθ at_node
  obtain ⟨rfl,mc,ac,dc⟩:=cap
  norm_num at at_node
  interval_cases a<;>by_cases it:i=0<;>first | omega | (interval_cases m<;>omega)
 .have tl : -m-i<=T:=by clear * - mm ft hi; omega
  have hg:Z+g<= m+i:=by clear * - right tl; omega
  by_cases heavy:θ-m<(m+1)/2
  .obtain ⟨pp,cut⟩:=hard heavy
   have m0:0< m:=by clear * - hu heavy; omega
   let r:=m-4*g
   let s:=g%4
   let D:=k+2*i-m
   let u:=T+m+i
   have bt:b=1 -> a=0 -> 0< D:=by
    intro h q
    have h1:=boost h q
    unfold D; clear * - h1; omega
   have cu:r<= a-y-i\/3*r<=4*d+2-2*e:=by unfold r; clear * - cut; omega
   have se:0<= s/\s<=3:=by unfold s; clear * - g; omega
   have du:0<= D/\0<= u:=by unfold D u; clear * - low tl; omega
   have ev:(r+D-2*i+2*a)%4=0:=by unfold r D; clear * - even; omega
   have fl:(6*s+r+2*d+y+i-a-2*u)%8=0:=by
    unfold s r u; clear * - pp flat ho hθ; omega
   have pm:a+e-i< r+4*s -> (a+e-i-r)%2=0:=by
    have sg:4*s<=4*g:=by unfold s; clear * - g0; omega
    intro lt
    have h:=parity m0 (by unfold r at lt; clear * - sg lt; omega)
    unfold r; clear * - h; omega
   have nd:e=1 -> y=0 -> s=0/\0< r:=by
    intro ee yy
    have z:g=0:=by have:=at_node ee; clear * - this yy g0; split at this<;>omega
    unfold r s; clear * - z m0; omega
   apply uCNa ha fee hi hy bs bt cu se du ev fl pm nd
   .unfold r s D u; clear * - bad hr right pp ho hθ hz go rel; omega
   .unfold r s D u; clear * - bad hr right pp ho hθ hz go rel; omega
  .have r0:(m+1)/2-i<= a+2*R:=by clear * - pl heavy; omega
   have cap:m<=16/\k+2*i<=18/\a<=8/\g<=6:=by
    clear * - hg low hm bs hi ha hy ho hθ heavy r0 br g0 pos
    by_cases it:i=0<;>by_cases aa:a=0<;>omega
   clear * - cap hg right tl hm bs hi ha hy ho hθ heavy r0 br g0 pos flat even one boost fee kd rl
   by_cases it:i=0<;>by_cases yt:y=0<;>by_cases aa:a=0 <;>
    grind (liaSteps:=11000) -ring
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
section
set_option maxHeartbeats 450000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
