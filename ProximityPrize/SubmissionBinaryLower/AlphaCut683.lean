import ProximityPrize.SubmissionBinaryLower.AlphaScalar684
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option linter.all false
section
section
set_option maxHeartbeats 420000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ucs
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e
private theorem uDi3 {D u:ℤ}
  (ha:0<=a) (fee:a<=4*d+3*y+i) (hi:0 <= i/\i<=e/\e<=1)
  (hy:0<=y/\y<=1) (bs:0<=b/\b <= i) (boost:b=1 -> a=0 -> 0< D)
  (cut:m-4*g<=a-y-i\/3*(m-4*g)<=4*d+2-2*e)
  (hm:1<= m) (g0:0<= g) (hz:0<= zd) (go:(g-zd)%4=0) (dd:0<= D)
  (he:4*d+2*y+4*g<3*m) (pc:0<= u\/2*m+i-a-1<=4*u)
  (even:(m+D-2*i+2*a)%4=0) (flat:(m+2*g+2*d+y+i-a-2*u)%8=0)
  (node:i=1 -> y=(if 0< g then 1 else 0))
  (bad:4*d+y+2*g+4*a-4*(a%2)-13*b+5*zd+12*D+8*u<8):False:=by
 have blo : -i<=d:=by clear * - ha fee hy hi; omega
 have apr:a%2<= a:=by clear * - ha; omega
 have ul:0<= u:=by
  clear * - bad pc hm fee hi hy bs dd g0 hz
  by_cases ii:i=0<;>omega
 have phase:(D+y+i-a)%2=0:=by clear * - even flat; omega
 by_cases ii:i=0
 .have sm:0<= d/\d<=1/\a<=1/\g<=1/\D=0/\u=0:=by
   clear * - ii blo dd ul g0 hz go hy ha apr bs bad
   omega
  obtain ⟨dl,dh,ah,gh,rfl,rfl⟩:=sm
  clear * - dl dh ha ah g0 gh hy ii cut even flat he hi hm bad hz go bs fee
  interval_cases g<;>interval_cases a<;>by_cases yy:y=0<;>omega
 have i1:i=1:=by clear * - ii hi; omega
 have e1:e=1:=by clear * - i1 hi; omega
 by_cases gz:g=0
 .have y0:y=0:=by simpa [gz] using node i1
  have mc:m+1<= a:=by clear * - gz y0 cut he i1 e1; omega
  have sm:1<= d/\d<=2/\a<=5/\D<=1/\u<=2:=by
   clear * - gz y0 mc he hm i1 bs dd ul ha fee bad hz
   omega
  obtain ⟨dl,dh,ah,Dh,uh⟩:=sm
  clear * - dl dh ha ah hm mc dd Dh ul uh even flat i1 gz y0 he bad bs hz
  interval_cases d<;>interval_cases D<;>by_cases u0:u=0<;>omega
 have gp:0< g:=by clear * - g0 gz; omega
 have y1:y=1:=by simpa [gp] using node i1
 have large:7<=2*g+5*zd:=by clear * - gp hz go; omega
 have D1:D<=1:=by clear * - bad large y1 blo i1 apr bs ul; omega
 have pair:g=1\/g=4\/14<=2*g+5*zd:=by
  clear * - gp hz go
  by_cases z0:zd=0<;>by_cases z1:zd=1<;>omega
 have sm:d<=1/\(a=0\/a=1\/a=2)/\(g=1\/g=4)/\u=0:=by
  clear * - bad gp hz go large pair D1 dd ul ha apr bs phase i1 y1 boost fee blo
  by_cases d0:d<0<;>by_cases D0:D=0<;>by_cases a0:a=0<;>omega
 obtain ⟨dh,aa,gg,uz⟩:=sm
 clear * - dh aa gg uz blo i1 y1 e1 cut he D1 dd even flat bad bs fee hz go boost
 rcases aa with a0|a0|a0<;>rcases gg with g1|g1<;>omega
private theorem uDi4 {z t D u:ℤ}
  (ha:0<= a) (dd:0<= D) (tt:4*ξ<= D) (ul:0<= u)
  (hi:0<= i/\i<=1) (hy:0<= y/\y<=1) (bs:0<= b/\b<= i)
  (bt:b=1 -> a=0 -> 0< D)
  (hm:D<=16*z-6*a+4*ξ+4*u+6*i-2)
  (fee:7*i+4+4*D-3*y<=16*t+7*a)
  (nd:i=1 -> y=0 -> 4*z-2*a+2*i+ξ+u<= t)
  (bad:16*z+2*a-4*(a%2)+8*t+2*D+12*u+2*((D+y+i+a)%2)+2*i-y-13*b<8*(ξ%2)):False:=by
 have weak:16*z+2*a-4*(a%2)+8*t+2*D+12*u+2*i-y-13*b<=7:=by
  clear * - bad; omega
 have zz:6*a+2<=16*z+4*u+6*i:=by clear * - hm tt; omega
 have lo:9*a+8*D+16*u<=46:=by
  have hu:9*a+8*D+16*u<=6+8*(a%2)+i+5*y+26*b:=by
   clear * - weak zz fee
   omega
  clear * - hu hi hy bs; omega
 have ah:a<=5:=by clear * - lo dd ul; omega
 have zl:0<= z:=by clear * - lo dd ha zz hi; omega
 have zh:z<=1:=by
  have hu:32*z<=10+3*a+8*(a%2)-8*D-24*u-11*i+5*y+26*b:=by
   clear * - weak fee
   omega
  clear * - hu hi hy bs ah dd ul; omega
 interval_cases z<;>interval_cases a<;>grind (liaSteps:=900) -ring
private theorem uDi5 {D u t:ℤ}
  (ha:0<=a) (fee:a<=4*d+3*y+i) (hi:0 <= i/\i<=1)
  (hy:0<=y/\y<=1) (bs:0<=b/\b <= i) (boost:b=1 -> a=0 -> 0< D)
  (hm:2<= m) (hz:0<= zd) (go:(g-zd)%4=0)
  (dd:0<= D) (tt:0<= t) (ul:0<= u)
  (he:2*d+y+2*g<2*m) (xe:4*ξ=D-t)
  (flat:(5*m+2*i-2*a+t+4*D-4*u)%16=0)
  (node:i=1 -> y=(if 0< g then 1 else 0)) (g0:0<= g)
  (bad:3*m-2*g-y+4*a-4*(a%2)-13*b+5*zd+t+4*D+8*u+2*((m-y+i+a)%2)<8*(ξ%2)):False:=by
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
 have pe:(m-y+i+a)%2=(D+y+i+a)%2:=by clear * - flat xe; omega
 rw[pe] at bad
 refine uDi4 (z:=z) (t:=s) (ξ:=ξ) (u:=u) ha dd (by clear * - tt xe; omega) ul hi hy bs boost ?_ ?_ ?_ ?_
 .clear * - hm mz; omega
 .have dg:d+1<= m-g:=by clear * - he hy; omega
  clear * - dg gs fee hz; omega
 .intro it yt
  have nd:=node it
  have gz:g=0:=by clear * - g0 nd yt; split at nd<;>omega
  clear * - gs hz gz mz; omega
 .clear * - bad mz gs xe hz; omega
private theorem uDi7 {x r n D u h q':ℤ}
  (ha:0<= a) (hz:0<= zd) (dd:0<= D) (ul:0<= u) (hh:0<= h)
  (hi:0<= i/\i<=1) (hy:0<= y/\y<=1) (bs:0<= b/\b<= i)
  (bt:b=1 -> a=0 -> 0< D)
  (hm:D<=4*x+2*a-2*i)
  (rt:4*x+8*a-8*i<=16*r+D+4*u)
  (fee:13*a+4*zd+4*h+y<=8*n+13*i+8*u)
  (one:b=1 -> a=1 -> x=0 -> 0<=4*r-2*a+i+u)
  (ft:D<= u\/2*(4*x+2*a-2*i-D)+4*D+i<= a+4*u+1)
  (cap:2*n-zd-(2*h+y)-3*a+4*i+2*u<=0 \/
      2*n-(2*h+y)-5*a+5*i+3*u+4*r<=0 \/
      (2*n+4*q'-(2*h+y)-5*a+5*i+3*u-4*x<=0 /\
      0<=4*n+8*q'-(2*h+y)-10*a+10*i+4*u-8*x+2*D/\0<=4*q'+zd))
  (bad:16*r+8*x+4*n-4*a+8*i+4*h+y-4*(a%2)-13*b+3*zd+16*u<8*(n%2)):False:=by
 have weak:32*r+16*x+5*a+3*i+12*h+3*y-8*(a%2)-26*b+10*zd+24*u<=14:=by
  clear * - bad fee
  omega
 have rw:6*a-6*i-4*u<=16*r:=by clear * - rt hm; omega
 have wx:32*r-3*a+11*i+4*D+12*h+3*y-8*(a%2)-26*b+10*zd+24*u<=14:=by
  clear * - weak hm; omega
 have wa:9*a+4*D+12*h+3*y+10*zd+16*u<=49:=by
  clear * - wx rw bs hi; omega
 have ah:a<=5:=by clear * - wa hz dd hh hy ul; omega
 have rl:0<= r:=by
  clear * - ha hz dd hh hy ul hi bs wa rw wx bt
  by_cases b0:b=0<;>by_cases a0:a=0<;>omega
 have rh:r<=1:=by clear * - ah hz dd hh hy ul hi bs wx; omega
 have xl : -2<= x:=by clear * - hm ah dd hi; omega
 have xh:x<=2:=by clear * - weak rl hi hy bs hz hh ul ha; omega
 clear rw wx wa
 interval_cases r<;>interval_cases x <;>
  first | grind (liaSteps:=1200) -ring |
   by_cases it:i=0<;>by_cases b0:b=0<;>grind (liaSteps:=1800) -ring
private theorem uDi6
  (ha:0<= a) (fee:a<=4*d+3*y+i) (hi:0<= i/\i<=1)
  (hy:0<= y/\y<=1) (bs:0<= b/\b<= i)
  (boost:b=1 -> a=0 -> m+1<= k+2*i)
  (hm:0<= m) (hz:0<= zd) (g0:0<= g) (go:(g-zd)%4=0)
  (km:m<= k+2*i) (tp:0<= T+k+3*i)
  (sh:2*m<=2*d+y+2*g) (ll:l<=2*i) (ly:l%2=y)
  (ev:(k+2*a)%4=0) (flat:(R-T)%4=0)
  (ro:m-2*i-2*a<=4*R)
  (ye:4*ψ=2*d+y+2*g-l-2*a-4*R)
  (one:b=1 -> a=1 -> k= -2 -> 0<= R)
  (ft : -m-i<= T \/ -2*m-a-3*i-1<=4*T)
  (rel:l+2*d+y<=2*Z) (cap:0< Z -> Z<= max (-(zd+R)) (-(g+T)))
  (bad:10*k-3*l+6*a+2*d-4*(a%2)+36*i-13*b+5*zd+8*T+4*R<8*(ψ%2)):False:=by
 obtain ⟨D,kD⟩:∃D:ℤ,k=m+D-2*i:=⟨k+2*i-m,by clear * - k m i; omega⟩
 obtain ⟨x,kx⟩:∃x:ℤ,k=4*x+2*a-4*i:=by
  refine ⟨(k-2*a+4*i)/4, ?_⟩
  clear * - ev; omega
 obtain ⟨u,Tu⟩:∃u:ℤ,T=u-4*x-2*a+i:=⟨T+4*x+2*a-i,by clear * - T x a i; omega⟩
 obtain ⟨r,Rr⟩:∃r:ℤ,R=4*r-2*a+i+u:=by
  refine ⟨(R+2*a-i-u)/4, ?_⟩
  clear * - flat Tu; omega
 obtain ⟨h,lh⟩:∃h:ℤ,l=2*i-(2*h+y):=by
  refine ⟨(2*i-l-y)/2, ?_⟩
  clear * - ly; omega
 obtain ⟨q',gq⟩:∃q':ℤ,g=4*q'+zd:=by
  refine ⟨(g-zd)/4, ?_⟩
  clear * - go; omega
 let n:=ψ-2*q'+4*r
 have pe:ψ%2=n%2:=by unfold n; clear * - ψ r q'; omega
 have de:2*d=4*n-y-2*zd-(2*h+y)-6*a+6*i+4*u:=by
  unfold n
  clear * - ye gq Rr lh
  omega
 have mm:m=4*x+2*a-2*i-D:=by clear * - kD kx; omega
 have D0:0<= D:=by clear * - km kD; omega
 have u0:0<= u:=by clear * - Tu kx tp; omega
 have h0:0<= h:=by clear * - ll ly lh; omega
 refine uDi7 (x:=x) (r:=r) (n:=n) (q':=q') ha hz D0 u0 h0 hi hy bs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .intro b1 a0
  have:=boost b1 a0
  clear * - this kD; omega
 .clear * - hm mm; omega
 .clear * - mm Rr ro; omega
 .clear * - de fee; omega
 .intro b1 a1 x0
  have k2:k= -2:=by clear * - kx bs hi b1 a1 x0; omega
  rw[<- Rr]; exact one b1 a1 k2
 .clear * - ft kD Tu kx; omega
 .by_cases pos:0< Z
  .rcases le_max_iff.mp (cap pos) with lef|rig
   .right; left
    clear * - rel lef lh de Rr; omega
   .right; right
    clear * - rel rig lh de Tu gq g0 mm sh; omega
  .left; clear * - pos rel lh de; omega
 .rw[pe] at bad
  clear * - bad kx Tu lh Rr de
  omega
theorem uDIX (p:Rows) (g0:0<=g) (gg:g=G) (yy:y=j)
  (bs:0<=b/\b <= i) (at_node:e=1 -> y=(if 0<g then 1 else 0))
  (rel:l<=2*Z-o) (par:l%2=y) (z0:0<=Z)
  (boost:b=1 -> a=0 -> m+1<=k+2*i)
  (tiny:i=0 -> m=0 -> a=3 -> h=1 -> Z=1 -> 2<=k)
  (hn:0<=H) (hc:H+i<=1) (ex:0<=Ex) (hex:H<= Ex) (site:e=1 -> i=0 -> 0< a -> 1<=Ex)
  (tp:0<=T+k+3*i) (ro : -π₀-1+e<=4*R)
  (one:b=1 -> a=1 -> k= -2 -> 0<= R)
  (sharp:o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=Q)
  (even:(k+2*a)%4=0) (flat:(R-T)%4=0) (go:(g-zd)%4=0)
  (xe:4*ξ=k+4*H-2*a-4*R) (ye:4*ψ=o+2*g-l-2*a-4*R)
  (lc:T-ψ%2<= v) (lv:T+ξ-ξ%2-ψ<= v) :
  0<=10*k-3*l+6*a+2*d-4*(a%2)+36*i-13*b+5*zd+8*v+4*R:=by
 subst G j
 have ha:=p.leading
 have hh:=p.middle
 have hf:=p.factor
 have ho:=p.second_factor
 have hm:=p.plane
 have hu:=p.plane_upper
 have kd:=p.determinant
 have hl:=p.companion
 have hθ:=p.wronskian
 have hz:=p.denominator
 have pl:=p.polar_lower
 have hy:0<= y/\y<=1:=by have:=p.source; clear * - this; omega
 have hi:0<= i/\i<= e/\e<=1:=by have:=p.site; clear * - this; omega
 have hi':0<= i/\i<=1:=by clear * - hi; omega
 have fee:a<=4*d+3*y+i:=by clear * - hf ho hh; omega
 have km:m<= k+2*i:=by clear * - kd; omega
 have nd (ii:i=1):y=(if 0< g then 1 else 0):=at_node (by clear * - ii hi; omega)
 have th:θ=2*d+y+2*g:=by clear * - ho hθ; omega
 have ft : -m-i<= T \/ -2*m-a-3*i-1<=4*T:=by
  have:=p.fourth
  have hq:=p.quartic
  clear * - this hq hm hi hh
  omega
 by_contra! bad
 by_cases shallow:2*m<=θ
 .have sh:2*m<=2*d+y+2*g:=by clear * - shallow th; omega
  have ll:l<=2*i:=by clear * - shallow hl; omega
  have ro':m-2*i-2*a<=4*R:=by clear * - hm shallow pl; omega
  have ye':4*ψ=2*d+y+2*g-l-2*a-4*R:=by clear * - ye ho; omega
  have rel':l+2*d+y<=2*Z:=by clear * - rel ho; omega
  apply uDi6 ha fee hi' hy bs boost hm hz g0 go km tp sh ll par even flat ro' ye' one ft rel'
   (fun z => (p.second_companion z).1)
  clear * - bad lc
  omega
 have ll:l<=2*m-θ+2*i:=by clear * - hl shallow; omega
 have v0:12*k-l+6*a+2*d-4*(a%2)+36*i-13*b+5*zd+8*T+8*H-2*θ+4*R<8*(ξ%2):=by
  clear * - bad lv xe ye hθ
  omega
 obtain ⟨D,kD⟩:∃D:ℤ,k=m+D-2*i:=⟨k+2*i-m,by clear * - k m i; omega⟩
 have D0:0<= D:=by clear * - km kD; omega
 have bt:b=1 -> a=0 -> 0< D:=by
  intro b1 a0
  have:=boost b1 a0
  clear * - this kD; omega
 by_cases heavy:θ-m<(m+1)/2
 .have pol:=p.polar heavy
  have hq:=p.second_wronskian
  have cut:m-4*g<=a-y-i\/3*(m-4*g)<=4*d+2-2*e:=by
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
  obtain ⟨u,Tu⟩:∃u:ℤ,T=u-m-i:=⟨T+m+i,by clear * - T m i; omega⟩
  have m1:1<= m:=by clear * - heavy hu; omega
  have he:4*d+2*y+4*g<3*m:=by clear * - heavy th; omega
  have pc:0<= u\/2*m+i-a-1<=4*u:=by clear * - ft Tu; omega
  have ev:(m+D-2*i+2*a)%4=0:=by rw[<- kD]; exact even
  have fl:(m+2*g+2*d+y+i-a-2*u)%8=0:=by
   clear * - flat Tu pol th; omega
  apply uDi3 ha fee hi hy bs bt cut m1 g0 hz go D0 he pc ev fl nd
  clear * - v0 ll kD Tu pol th hn
  omega
 .obtain ⟨u,Tu⟩:∃u:ℤ,T=u-k-3*i:=⟨T+k+3*i,by clear * - T k i; omega⟩
  obtain ⟨t,Rt⟩:∃t:ℤ,4*R=m-2*i-2*a+t:=⟨4*R-m+2*i+2*a,by clear * - R m i a; omega⟩
  have u0:0<= u:=by clear * - tp Tu; omega
  have t0:0<= t:=by clear * - heavy pl Rt; omega
  have m2:2<= m:=by clear * - heavy shallow; omega
  have he:2*d+y+2*g<2*m:=by clear * - shallow th; omega
  have xi0:4*(ξ-H)=D-t:=by clear * - xe kD Rt; omega
  have fl:(5*m+2*i-2*a+t+4*D-4*u)%16=0:=by clear * - flat Rt Tu kD; omega
  have le:2*((m-y+i+a)%2)<=2*m-θ+2*i-l:=by
   have hh:(2*m-θ+2*i-l)%4=2*((m-y+i+a)%2):=by
    clear * - ye hθ th; omega
   clear * - hh ll
   omega
  have vl:ξ%2-H<=(ξ-H)%2:=by clear * - hn; by_cases h0:H=0<;>omega
  apply uDi5 ha fee hi' hy bs bt m2 hz go D0 t0 u0 he xi0 fl nd g0
  clear * - v0 le vl Rt Tu kD th
  omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ucs
end
