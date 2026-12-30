import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import Mathlib.Tactic.IntervalCases
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
theorem OuA (p:Rows) (bs:0<=b/\b<=i)
  (g0:0<=g) (gg:g=G) (yy:y=j)
  (AcL:e=1 ->y=(if 0<g then 1 else 0)/\j=(if 0<G then 1 else 0))
  (rel:l<=2*Z-o) (par:l%2=y) (z0:0<=Z)
  (Ov:b=1 ->a=0 ->m+1<=k+2*i)
  (AYf:i=0 ->m=0 ->a=3 ->h=1 ->Z=1 ->2<=k)
  (even:(k+2*a)%4=0):
  0<=18*k-24*Z+4*a+6*d+o-a%2+57*i:=by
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
 have low:2*m<=2*k+4*i:=OB kd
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
 have fac:a+h=4*d+3*y:=by clear * - hf ho; omega
 have MO:a<=4*d+3*y+i:=by clear * - fac hh; omega
 have dd: -2*i<=2*d:=OE MO ha hi hy
 have kk:m-2*i<=k:=OB kd
 have pl:=p.AEc
 have rl: -m-2*i-2*a<=4*R:=OD pl hu hm
 have split (z:0<Z):
   4*(Z-i)<=a-i+1-y\/(Z-i<=m/\(Z<= -R\/Z-i<=m-g)) \/
   4*(Z-i)<=2*m+a-h-2*i+1-y:=by
  have hp:=p.Uu
  have hz:=p.Px
  have hs:=p.site
  have ft:=p.mX
  obtain ⟨u,v⟩:=p.AFy z
  have z4:4*Z<=KZ+1-y:=by omega
  have cc:KZ=a+3*i\/KZ=4*m+4*i-e\/KZ=2*m+a+2*i-h:=by omega
  rcases cc with eq|eq|eq
  .left;omega
  .have ht: -m-i<=T:=by omega
   right;left;omega
  .right;right;omega
 by_cases pos:0<Z
 .rcases split pos with aa|⟨hz,hr|hg⟩|cc
  .clear * - aa hm kk MO ha hy hi even AYf fac ho
   grind (splits:=15) -ring
  .clear * - hz hr hm kk MO ha hy hi even rl hu ho
   grind (splits:=15) -ring
  .by_cases AVB:θ-m<(m+1)/2
   .obtain ⟨pp,u|u⟩:=AJO AVB
    .clear * - hg pp u kk hu hθ ho ha g0 hi hy even
     grind (splits:=15) -ring
    .clear * - hg pp u kk hu hθ ho ha g0 hi hy even
     grind (splits:=15) -ring
   .have ni:i=1 ->y=1 ->0<g:=by
     intro i1 y1
     have e1:e=1:=by have:=p.site;omega
     have node:=(AcL e1).1
     split at node<;>omega
    clear * - hg AVB kk hθ ho MO ha hi hy g0 even hm pos ni kd
    grind (splits:=25) -ring
  .clear * - cc hm kk fac hh MO ha hy hi even ho
   have bound:2*Z<=m+2*d+y-h+i:=by omega
   have low:0<=6*k+13*i+y-a%2:=by
    by_cases h:k+2*i=0<;>omega
   omega
 .clear * - pos hm kk ha dd hi even ho hy; omega
set_option maxHeartbeats 3200000 in
theorem Rso (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (AAo:0<=18*k-24*Z+4*a+6*d+o-a%2+57*i)
  (even:(k+2*a)%4=0) (Ex:ℤ) (ex:0<=Ex)
  (site:e=1 ->i=0 ->0<a ->1<=Ex):
  0<=45*k-60*Z+12*a+20*d-6*(a%2)+144*i+4*Ex:=by
 by_contra! KG
 have sy:=p.site
 have hh:=p.middle
 have ho:=p.Zd
 have hy:=p.source
 have hf:=p.factor
 have ha:=p.leading
 have Ag7:45*k-60*Z+12*a+20*d-6*(a%2)+144*i+4*Ex<= -4:=by
  clear * - even KG
  omega
 have shape:a=1/\y=1/\i=0/\e=0/\0<=d/\12*Z=9*k+2+4*d:=by
  have AAO:4*a+3*i-7*(a%2)+8*Ex-5*y<= -8:=OE AAo Ag7 ho yy
  have av:a=1/\y=1/\i=0/\Ex=0:=by
   clear * - AAO sy hy ex ha
   by_cases a0:a=0<;>omega
  have e0:e=0:=OD site sy av
  clear * - Ag7 AAo av e0 ho yy even hf hh
  omega
 obtain ⟨av,yv,iv,ev,dv,zk⟩:=shape
 have hm:=p.Sk
 have km:m<=k:=by have:=p.oA; clear * - this iv; omega
 have pk:2<=k:=OE even km hm av
 have z:0<Z:=OD zk pk dv
 have OJ:=p.polar
 have bound:=p.AEc
 have hu:=p.AD6
 have pc:=p.ALS
 have hz:=p.Px
 have ft:=p.mX
 have hp:=p.Uu
 have ht:=p.tX
 obtain ⟨u,_⟩:=p.AFy z
 have Rlo : -m-2<=4*R:=by clear * - hu bound av iv hm; omega
 have K2 : -m<=T:=by clear * - hp hm iv ev av hf ho yy yv dv ft; omega
 have zm:Z+g <= m:=by clear * - u K2 Rlo hz gg zk pk km dv; omega
 have odd:m%2=1:=by
  have ps:0<m:=OD zm g0 z
  clear * - ps av pc iv ev
  by_cases v:1<m<;>omega
 have AVB:θ-m<(m+1)/2:=by
  clear * - ht ho yy yv zm km zk pk odd even av g0
  omega
 clear * - AVB OJ odd ht ho yy yv iv av
 omega
set_option maxHeartbeats 1300000 in
theorem STR (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (node:e=1 ->y=(if 0<g then 1 else 0))
  (AAo:0<=18*k-24*Z+4*a+6*d+o-a%2+57*i)
  (even:(k+2*a)%4=0)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q):
  0<=45*k-60*Z+12*a+20*d-6*(a%2)+144*i:=by
 by_contra! KG
 have en:e=1:=by
  by_contra AUr
  have low:=Rso p g0 gg yy AAo even 0 le_rfl (by intro eq;exact False.elim (AUr eq))
  clear * - KG low; omega
 have sy:=p.site
 have hh:=p.middle
 have ho:=p.Zd
 have hy:=p.source
 have hf:=p.factor
 have ha:=p.leading
 have Ag7:45*k-60*Z+12*a+20*d-6*(a%2)+144*i <= -4:=by clear * - even KG; omega
 have AAO:4*a+3*i-7*(a%2)-5*y<= -8:=OE AAo Ag7 ho yy
 have av:a=1/\y=1/\i=0:=by
  clear * - AAO sy hy ha
  by_cases aa:a=0<;>omega
 have shape:0<=d/\12*Z=9*k+2+4*d:=by
  clear * - Ag7 AAo av ho yy even hf hh
  omega
 obtain ⟨av,yv,iv⟩:=av
 obtain ⟨dv,zk⟩:=shape
 have hm:=p.Sk
 have km:m<=k:=by have:=p.oA; clear * - this iv; omega
 have pk:2<=k:=OE even km hm av
 have z:0<Z:=OD zk pk dv
 have bound:=p.AEc
 have hu:=p.AD6
 have hz:=p.Px
 have ft:=p.mX
 have hp:=p.Uu
 have ht:=p.tX
 obtain ⟨u,_⟩:=p.AFy z
 have Rlo : -m-2<=4*R:=by clear * - hu bound av iv hm; omega
 have K2 : -m<=T:=by clear * - hp hm iv en av hf ho yy yv dv ft; omega
 have zm:Z+g <= m:=by clear * - u K2 Rlo hz gg zk pk km dv; omega
 have gv:0<g:=by have H:=node en; clear * - H yv; split at H<;>omega
 have AVB:θ-m<(m+1)/2:=by
  clear * - ht ho yy yv zm km zk pk even av gv
  omega
 have OJ:=p.polar AVB
 have hq:=p.ADu
 have hg:m<=4*g\/m+(m+1)/2-2*d<=6*g:=by
  clear * - WW ht OJ hq av yy gg ho yv iv en
  by_cases pos:0<θ-(m+1)/2-a-e+i<;>omega
 clear * - hg zm km zk dv
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
