import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import Mathlib.Tactic.IntervalCases
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 420000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z KZ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d Z KZ zd i e
private theorem K2 {D u:ℤ}
  (ha:0<=a) (MO:a<=4*d+3*y+i) (hi:0<=i/\i<=e/\e<=1)
  (hy:0<=y/\y<=1) (bs:0<=b/\b<=i) (Ov:b=1 ->a=0 ->0<D)
  (MG:m-4*g<=a-y-i\/3*(m-4*g)<=4*d+2-2*e)
  (hm:1<=m) (g0:0<=g) (hz:0<=zd) (go:(g-zd)%4=0) (dd:0<=D)
  (he:4*d+2*y+4*g<3*m) (pc:0<=u\/2*m+i-a-1<=4*u)
  (even:(m+D-2*i+2*a)%4=0) (flat:(m+2*g+2*d+y+i-a-2*u)%8=0)
  (node:i=1 ->y=(if 0<g then 1 else 0))
  (KG:4*d+y+2*g+4*a-4*(a%2)-13*b+5*zd+12*D+8*u<8):False:=by
 have blo: -i<=d:=OE ha MO hy hi
 have apr:a%2<=a:=OB ha
 have ul:0<=u:=by
  clear * - KG pc hm MO hi hy bs dd g0 hz
  by_cases ii:i=0<;>omega
 have phase:(D+y+i-a)%2=0:=OC even flat
 by_cases ii:i=0
 .have sm:0<=d/\d<=1/\a<=1/\g<=1/\D=0/\u=0:=by
   clear * - ii blo dd ul g0 hz go hy ha apr bs KG
   omega
  obtain ⟨dl,dh,ah,gh,rfl,rfl⟩:=sm
  clear * - dl dh ha ah g0 gh hy ii MG even flat he hi hm KG hz go bs MO
  interval_cases g<;>interval_cases a<;>by_cases yy:y=0<;>omega
 have i1:i=1:=OC ii hi
 have e1:e=1:=OC i1 hi
 by_cases gz:g=0
 .have y0:y=0:=by simpa [gz] using node i1
  have mc:m+1<= a:=by clear * - gz y0 MG he i1 e1; omega
  have sm:1<=d/\d<=2/\a<=5/\D<=1/\u<=2:=by
   clear * - gz y0 mc he hm i1 bs dd ul ha MO KG hz
   omega
  obtain ⟨dl,dh,ah,Dh,uh⟩:=sm
  clear * - dl dh ha ah hm mc dd Dh ul uh even flat i1 gz y0 he KG bs hz
  interval_cases d<;>interval_cases D<;>by_cases u0:u=0<;>omega
 have gp:0<g:=OC g0 gz
 have y1:y=1:=by simpa [gp] using node i1
 have ZU:7<=2*g+5*zd:=OD gp hz go
 have D1:D<=1:=by clear * - KG ZU y1 blo i1 apr bs ul; omega
 have pair:g=1\/g=4\/14<=2*g+5*zd:=by
  clear * - gp hz go
  by_cases z0:zd=0<;>by_cases z1:zd=1<;>omega
 have sm:d<=1/\(a=0\/a=1\/a=2)/\(g=1\/g=4)/\u=0:=by
  clear * - KG gp hz go ZU pair D1 dd ul ha apr bs phase i1 y1 Ov MO blo
  by_cases d0:d<0<;>by_cases D0:D=0<;>by_cases a0:a=0<;>omega
 obtain ⟨dh,aa,gg,uz⟩:=sm
 clear * - dh aa gg uz blo i1 y1 e1 MG he D1 dd even flat KG bs MO hz go Ov
 rcases aa with a0|a0|a0<;>rcases gg with g1|g1<;>omega
private theorem K3 {z t D u:ℤ}
  (ha:0<=a) (dd:0<=D) (tt:4*ξ<=D) (ul:0<=u)
  (hi:0<=i/\i<=1) (hy:0<=y/\y<=1) (bs:0<=b/\b<=i)
  (bt:b=1 ->a=0 ->0<D)
  (hm:D<=16*z-6*a+4*ξ+4*u+6*i-2)
  (MO:7*i+4+4*D-3*y<=16*t+7*a)
  (nd:i=1 ->y=0 ->4*z-2*a+2*i+ξ+u<=t)
  (KG:16*z+2*a-4*(a%2)+8*t+2*D+12*u+2*((D+y+i+a)%2)+2*i-y-13*b<8*(ξ%2)):False:=by
 have AHd:16*z+2*a-4*(a%2)+8*t+2*D+12*u+2*i-y-13*b<=7:=by
  exact OB KG
 have zz:6*a+2<=16*z+4*u+6*i:=OC hm tt
 have lo:9*a+8*D+16*u<=46:=by
  have hu:9*a+8*D+16*u<=6+8*(a%2)+i+5*y+26*b:=by
   clear * - AHd zz MO
   omega
  exact OE hu hi hy bs
 have ah:a<=5:=OD lo dd ul
 have zl:0<= z:=by clear * - lo dd ha zz hi; omega
 have zh:z<=1:=by
  have hu:32*z<=10+3*a+8*(a%2)-8*D-24*u-11*i+5*y+26*b:=by
   clear * - AHd MO
   omega
  clear * - hu hi hy bs ah dd ul; omega
 interval_cases z<;>interval_cases a<;>grind (liaSteps:=900) -ring
private theorem K4 {D u t:ℤ}
  (ha:0<=a) (MO:a<=4*d+3*y+i) (hi:0<=i/\i<=1)
  (hy:0<=y/\y<=1) (bs:0<=b/\b<=i) (Ov:b=1 ->a=0 ->0<D)
  (hm:2<=m) (hz:0<=zd) (go:(g-zd)%4=0)
  (dd:0<=D) (tt:0<=t) (ul:0<=u)
  (he:2*d+y+2*g<2*m) (xe:4*ξ=D-t)
  (flat:(5*m+2*i-2*a+t+4*D-4*u)%16=0)
  (node:i=1 ->y=(if 0<g then 1 else 0)) (g0:0<=g)
  (KG:3*m-2*g-y+4*a-4*(a%2)-13*b+5*zd+t+4*D+8*u+2*((m-y+i+a)%2)<8*(ξ%2)):False:=by
 let z:=(m+D+2*i-2*a+8*a-8*i-4*ξ-4*u)/16
 let s:=(m-g+zd-2*a+2*i+D)/4
 have mz:m=16*z-6*a+6*i+4*ξ+4*u-D:=by
  unfold z
  clear * - flat xe
  omega
 have gs:m-g+zd=4*s+2*a-2*i-D:=by
  unfold s
  clear * - flat xe go
  omega
 have pe:(m-y+i+a)%2=(D+y+i+a)%2:=OC flat xe
 rw[pe] at KG
 refine K3 (z:=z) (t:=s) (ξ:=ξ) (u:=u) ha dd (OC tt xe) ul hi hy bs Ov ?_ ?_ ?_ ?_
 .exact OC hm mz
 .have dg:d+1<=m-g:=OC he hy
  exact OE dg gs MO hz
 .intro it yt
  have nd:=node it
  have gz:g=0:=by clear * - g0 nd yt; split at nd<;>omega
  exact OE gs hz gz mz
 .clear * - KG mz gs xe hz; omega
private theorem K6 {x r n D u h q':ℤ}
  (ha:0<=a) (hz:0<=zd) (dd:0<=D) (ul:0<=u) (hh:0<=h)
  (hi:0<=i/\i<=1) (hy:0<=y/\y<=1) (bs:0<=b/\b<=i)
  (bt:b=1 ->a=0 ->0<D)
  (hm:D<=4*x+2*a-2*i)
  (rt:4*x+8*a-8*i<=16*r+D+4*u)
  (MO:13*a+4*zd+4*h+y<=8*n+13*i+8*u)
  (one:b=1 ->a=1 ->x=0 ->0<=4*r-2*a+i+u)
  (ft:D<=u\/2*(4*x+2*a-2*i-D)+4*D+i<=a+4*u+1)
  (Kw:2*n-zd-(2*h+y)-3*a+4*i+2*u<=0 \/
      2*n-(2*h+y)-5*a+5*i+3*u+4*r<=0 \/
      (2*n+4*q'-(2*h+y)-5*a+5*i+3*u-4*x<=0/\
      0<=4*n+8*q'-(2*h+y)-10*a+10*i+4*u-8*x+2*D/\0<=4*q'+zd))
  (KG:16*r+8*x+4*n-4*a+8*i+4*h+y-4*(a%2)-13*b+3*zd+16*u<8*(n%2)):False:=by
 have AHd:32*r+16*x+5*a+3*i+12*h+3*y-8*(a%2)-26*b+10*zd+24*u<=14:=by
  clear * - KG MO
  omega
 have rw:6*a-6*i-4*u<=16*r:=OC rt hm
 have wx:32*r-3*a+11*i+4*D+12*h+3*y-8*(a%2)-26*b+10*zd+24*u<=14:=by
  exact OC AHd hm
 have wa:9*a+4*D+12*h+3*y+10*zd+16*u<=49:=by
  exact OE wx rw bs hi
 have ah:a<=5:=by clear * - wa hz dd hh hy ul; omega
 have rl:0<=r:=by
  clear * - ha hz dd hh hy ul hi bs wa rw wx bt
  by_cases b0:b=0<;>by_cases a0:a=0<;>omega
 have rh:r<=1:=by clear * - ah hz dd hh hy ul hi bs wx; omega
 have xl: -2<=x:=OE hm ah dd hi
 have xh:x<=2:=by clear * - AHd rl hi hy bs hz hh ul ha; omega
 clear rw wx wa
 interval_cases r<;>interval_cases x<;>
  first | grind (liaSteps:=1200) -ring |
   by_cases it:i=0<;>by_cases b0:b=0<;>grind (liaSteps:=1800) -ring
private theorem K5
  (ha:0<=a) (MO:a<=4*d+3*y+i) (hi:0<=i/\i<=1)
  (hy:0<=y/\y<=1) (bs:0<=b/\b<=i)
  (Ov:b=1 ->a=0 ->m+1<=k+2*i)
  (hm:0<=m) (hz:0<=zd) (g0:0<=g) (go:(g-zd)%4=0)
  (km:m<=k+2*i) (tp:0<=T+k+3*i)
  (sh:2*m<=2*d+y+2*g) (ll:l<=2*i) (ly:l%2=y)
  (ev:(k+2*a)%4=0) (flat:(R-T)%4=0)
  (ro:m-2*i-2*a<=4*R)
  (ye:4*ψ=2*d+y+2*g-l-2*a-4*R)
  (one:b=1 ->a=1 ->k= -2 ->0<=R)
  (ft: -m-i<=T \/ -2*m-a-3*i-1<=4*T)
  (rel:l+2*d+y<=2*Z) (Kw:0<Z ->Z<=max (-(zd+R)) (-(g+T)))
  (KG:10*k-3*l+6*a+2*d-4*(a%2)+36*i-13*b+5*zd+8*T+4*R<8*(ψ%2)):False:=by
 obtain ⟨D,kD⟩:∃D:ℤ,k=m+D-2*i:=⟨k+2*i-m,OD k m i⟩
 obtain ⟨x,kx⟩:∃x:ℤ,k=4*x+2*a-4*i:=by
  refine ⟨(k-2*a+4*i)/4,?_⟩
  exact OB ev
 obtain ⟨u,Tu⟩:∃u:ℤ,T=u-4*x-2*a+i:=⟨T+4*x+2*a-i,OE T x a i⟩
 obtain ⟨r,Rr⟩:∃r:ℤ,R=4*r-2*a+i+u:=by
  refine ⟨(R+2*a-i-u)/4,?_⟩
  exact OC flat Tu
 obtain ⟨h,lh⟩:∃h:ℤ,l=2*i-(2*h+y):=by
  refine ⟨(2*i-l-y)/2,?_⟩
  exact OB ly
 obtain ⟨q',gq⟩:∃q':ℤ,g=4*q'+zd:=by
  refine ⟨(g-zd)/4,?_⟩
  exact OB go
 let n:=ψ-2*q'+4*r
 have pe:ψ%2=n%2:=by unfold n; clear * - ψ r q'; omega
 have de:2*d=4*n-y-2*zd-(2*h+y)-6*a+6*i+4*u:=by
  unfold n
  clear * - ye gq Rr lh
  omega
 have mm:m=4*x+2*a-2*i-D:=OC kD kx
 have D0:0<=D:=OC km kD
 have u0:0<=u:=OD Tu kx tp
 have h0:0<=h:=OD ll ly lh
 refine K6 (x:=x) (r:=r) (n:=n) (q':=q') ha hz D0 u0 h0 hi hy bs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .intro b1 a0
  have:=Ov b1 a0
  exact OC this kD
 .exact OC hm mm
 .exact OD mm Rr ro
 .exact OC de MO
 .intro b1 a1 x0
  have k2:k= -2:=by clear * - kx bs hi b1 a1 x0; omega
  rw[<-Rr];exact one b1 a1 k2
 .exact OE ft kD Tu kx
 .by_cases pos:0<Z
  .rcases le_max_iff.mp (Kw pos) with lef|rig
   .right;left
    clear * - rel lef lh de Rr; omega
   .right;right
    clear * - rel rig lh de Tu gq g0 mm sh; omega
  .left; clear * - pos rel lh de; omega
 .rw[pe] at KG
  clear * - KG kx Tu lh Rr de
  omega
theorem Sj6 (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (bs:0<=b/\b<=i) (AcL:e=1 ->y=(if 0<g then 1 else 0))
  (rel:l<=2*Z-o) (par:l%2=y) (z0:0<=Z)
  (Ov:b=1 ->a=0 ->m+1<=k+2*i)
  (AYf:i=0 ->m=0 ->a=3 ->h=1 ->Z=1 ->2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (hex:H<=Ex) (site:e=1 ->i=0 ->0<a ->1<=Ex)
  (tp:0<=T+k+3*i) (ro: -KZ-1+e<=4*R)
  (one:b=1 ->a=1 ->k= -2 ->0<=R)
  (WW:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%4=0)
  (xe:4*ξ=k+4*H-2*a-4*R) (ye:4*ψ=o+2*g-l-2*a-4*R)
  (lc:T-ψ%2<=v) (lv:T+ξ-ξ%2-ψ<=v):
  0<=10*k-3*l+6*a+2*d-4*(a%2)+36*i-13*b+5*zd+8*v+4*R:=by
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
 have hz:=p.Px
 have pl:=p.AEc
 have hy:0<= y/\y<=1:=by have:=p.source; clear * - this; omega
 have hi:0<= i/\i<= e/\e<=1:=by have:=p.site; clear * - this; omega
 have hi':0<=i/\i<=1:=OB hi
 have MO:a<=4*d+3*y+i:=OD hf ho hh
 have km:m<=k+2*i:=OB kd
 have nd (ii:i=1):y=(if 0<g then 1 else 0):=AcL (OC ii hi)
 have th:θ=2*d+y+2*g:=OC ho hθ
 have ft: -m-i<=T \/ -2*m-a-3*i-1<=4*T:=by
  have:=p.mX
  have hq:=p.Uu
  clear * - this hq hm hi hh
  omega
 by_contra! KG
 by_cases Ccq:2*m<=θ
 .have sh:2*m<=2*d+y+2*g:=OC Ccq th
  have ll:l<=2*i:=OC Ccq hl
  have K7:m-2*i-2*a<=4*R:=OD hm Ccq pl
  have ye':4*ψ=2*d+y+2*g-l-2*a-4*R:=OC ye ho
  have EOW:l+2*d+y<=2*Z:=OC rel ho
  apply K5 ha MO hi' hy bs Ov hm hz g0 go km tp sh ll par even flat K7 ye' one ft EOW
   (fun z=>(p.AFy z).1)
  clear * - KG lc
  omega
 have ll:l<=2*m-θ+2*i:=OC hl Ccq
 have v0:12*k-l+6*a+2*d-4*(a%2)+36*i-13*b+5*zd+8*T+8*H-2*θ+4*R<8*(ξ%2):=by
  clear * - KG lv xe ye hθ
  omega
 obtain ⟨D,kD⟩:∃D:ℤ,k=m+D-2*i:=⟨k+2*i-m,OD k m i⟩
 have D0:0<=D:=OC km kD
 have bt:b=1 ->a=0 ->0<D:=by
  intro b1 a0
  have:=Ov b1 a0
  exact OC this kD
 by_cases AVB:θ-m<(m+1)/2
 .have OJ:=p.polar AVB
  have hq:=p.ADu
  have MG:m-4*g<=a-y-i\/3*(m-4*g)<=4*d+2-2*e:=by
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
  obtain ⟨u,Tu⟩:∃u:ℤ,T=u-m-i:=⟨T+m+i,OD T m i⟩
  have m1:1<=m:=OC AVB hu
  have he:4*d+2*y+4*g<3*m:=OC AVB th
  have pc:0<=u\/2*m+i-a-1<=4*u:=OC ft Tu
  have ev:(m+D-2*i+2*a)%4=0:=by rw[<-kD];exact even
  have fl:(m+2*g+2*d+y+i-a-2*u)%8=0:=by
   exact OE flat Tu OJ th
  apply K2 ha MO hi hy bs bt MG m1 g0 hz go D0 he pc ev fl nd
  clear * - v0 ll kD Tu OJ th hn
  omega
 .obtain ⟨u,Tu⟩:∃u:ℤ,T=u-k-3*i:=⟨T+k+3*i,OD T k i⟩
  obtain ⟨t,Rt⟩:∃t:ℤ,4*R=m-2*i-2*a+t:=⟨4*R-m+2*i+2*a,OE R m i a⟩
  have u0:0<=u:=OC tp Tu
  have t0:0<=t:=OD AVB pl Rt
  have m2:2<=m:=OC AVB Ccq
  have he:2*d+y+2*g<2*m:=OC Ccq th
  have K8:4*(ξ-H)=D-t:=OD xe kD Rt
  have fl:(5*m+2*i-2*a+t+4*D-4*u)%16=0:=OE flat Rt Tu kD
  have le:2*((m-y+i+a)%2)<=2*m-θ+2*i-l:=by
   have hh:(2*m-θ+2*i-l)%4=2*((m-y+i+a)%2):=by
    exact OD ye hθ th
   clear * - hh ll
   omega
  have vl:ξ%2-H<=(ξ-H)%2:=by clear * - hn; by_cases h0:H=0<;>omega
  apply K4 ha MO hi' hy bs bt m2 hz go D0 t0 u0 he K8 fl nd g0
  clear * - v0 le vl Rt Tu kD th
  omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
