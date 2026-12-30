import ProximityPrize.SubmissionBinaryLower.ContactFee72
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.RatioStep70
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
structure Okt (i k r e w g a u h:ℤ):Prop where
 low: -i-((-i-w)%2)<=h
 one:g=0 ->r=1 ->k=0 ->w=0 ->i=0 ->2<=h
 high:0<u ->r+i<2*g ->min (u-1-i) (min (g-(r+i)/2-1-i) (2*r-e-a))<=h
theorem SO4 {i b v k r e w g a z u n D h:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (mid:AZh i v k r e w g a)
 (nd:u=0 ->0<n ->n-n%2<=D)
 (MO:Okt i k r e w g a u h):
 0<=9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h:=by
 have ii:=ft.st.ii
 have iv:=ft.st.iv
 have vn:=ft.st.vn
 have en:=ft.st.en
 have eu:=ft.st.eu
 have er:=ft.st.er
 have ki:=ft.st.k
 have rn:=ft.st.rn
 have so:4*v-3*i<=2*k-w:=by
   have p:=ft.st.so
   have q:=ft.st.bn
   omega
 have an:=ft.an
 have lo:=ft.lo
 have ff:=MO.low
 have sh:=mid.shift
 have od:=ft.ord
 have gd:=ft.gd
 have ca:=ft.cases
 norm_num at ca od gd
 rcases ca with ⟨gz,wr,_,vr,dd⟩|⟨gp,zz,ve,ca⟩
 .have sp:=MO.one gz
  clear * - ii vn iv en eu er rn so an lo sh ff sp gz wr vr dd
  by_cases q:v=1
  .obtain ⟨r2,wn,ww⟩:=vr q
   by_cases ww1:w<0
   .specialize ww ww1;omega
   omega
  by_cases hh:r=1/\ k=0/\ w=0/\ i=0
  .have p:=sp hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
   omega
  have vv:v=0:=by omega
  rcases (show i=0 \/i=1 by omega) with j|j
  .by_cases k0:k=0
   .by_cases w0:w=0<;>omega
   have kn:0<k:=by omega
   by_cases w0:w<=0<;>omega
  by_cases k0:k= -1
  .by_cases w0:w<=0<;>omega
  omega
 have gg:32<=g:=by omega
 rcases ca with ⟨gr,_,alt,_,_⟩|⟨kr,dg₀,_,uz,nn,alt⟩|⟨w0,w1,w2,_⟩
 .clear * - ii vn iv en eu so an gg lo sh ff gr alt
  omega
 .have ge:g%2=0:=by omega
  have dn:=nd uz nn
  have dn0:0<=D:=by omega
  have dg:g-D<=r+i:=by omega
  clear * - ii vn iv en eu er ki so an gg dn dn0 dg sh ff ge ve kr alt
  have wc:w=r-k:=by omega
  by_cases small:r<=5
  .have rr:r=0 \/r=1 \/r=2 \/r=3 \/r=4 \/r=5:=by omega
   rcases rr with r0|r0|r0|r0|r0|r0<;>(by_cases v1:v=1<;>first | omega | (specialize ve v1;omega))
  omega
 .have up:=MO.high
  have gl:g=32 \/64<=g:=by omega
  clear * - ii vn iv en eu so an gg lo ff up od zz w0 w1 w2 gl
  by_cases pp:0<u/\ r+i<2*g
  .specialize up pp.1 pp.2
   rw[min_le_iff,min_le_iff] at up
   rcases up with f|f|f
   .omega
   .have h2:2*g-r-3*i-2<=2*h:=by omega
    have d0: -1<=D:=by omega
    have main:r+7*a-4*e-i-22<=2*(9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h):=by omega
    by_cases good:0<=r+7*a-4*e-i-22
    .omega
    have az:a=0:=by omega
    have gx:g=32:=by omega
    have rx:r=21 \/r=22 \/r=23 \/r=24 \/r=25 \/r=26:=by omega
    have ux:42<=u ->42<=D+u:=by omega
    rcases rx with r0|r0|r0|r0|r0|r0<;>rcases (show i=0 \/i=1 by omega) with ic|ic<;>omega
   omega
  omega
set_option maxHeartbeats 3200000 in
theorem OJ1 {i b v k r e w g a z u n D middle fd AFX y₀ h χ:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (mid:AZh i v k r e w g a)
 (K9:-i<=middle)
 (low:-i-((-i-w)%2)<=h) (K6:middle-(middle-w)%2<=h)
 (one:g=0 ->r=1 ->k=0 ->w=0 ->i=0 ->2<=h)
 (high:0<u ->r+i<2*g ->min (min (middle+u-1) (middle+g-(r+i)/2-1)) (2*r-e-a)<=h)
 (tw:(e+u)%8<=1)
 (Wu:u=0 ->0<n ->0<g ->n-n%2<=D/\ (D+e<=0 \/8∣D+2*e))
 (L9:u=0 ->0<n ->0<g ->(n+e)%8<=1)
 (AA0:0<g ->r+i<2*g ->w+r<a+2*g ->u=0/\ 0<n/\
   (a+2*g-w-r<=n \/2*g-r-i<=2*n))
 (source:g=0 ->e=1 ->i+v=0)
 (polar:g=0 ->(w<=0 \/1<=i \/2<=a))
 (node:0<g ->i<=e)
 (three:v=1 ->a=1/\ 2<=middle)
 (first:0<=fd) (cn:0<=AFX) (cl:2*AFX<=r+i)
 (mass:middle+a-y₀+4*AFX=2*r) (yn:0<=y₀) (yl:y₀<=1)
 (charge:HRi r e w g a z middle fd AFX u n D h \/
    HSI r e w g a z middle fd AFX u n D χ h):
 0<=7*k+7*r-6*e-3*w-7*g+48*i-8*b-20*v+7*D+3*h+35*z:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,dl,cf⟩:=ft
 norm_num at cf ord gd zd
 let P:=7*k+7*r-6*e-3*w-7*g+48*i-8*b-20*v+7*D+3*h+35*z
 change 0<=P
 have ih:-i-1<=h:=OB low
 have mh:middle-1<=h:=OB K6
 have K3:-1<=D:=OB dl
 have vb:v=0\/v=1:=OD ii vn iv
 have EH4:-i-1+2*v<=h:=by
  rcases vb with vz|vo
  .exact OC ih vz
  have m2:=(three vo).2
  clear * - ii mh m2 vo
  omega
 rcases cf with ⟨gz,wi,zero,v3,zl⟩|⟨gp,zz,ve,caseG⟩
 .have mth:=mid.three gz
  have sm:=mid.small gz
  have ss:=source gz
  have sh:=mid.shift
  have hw (rr:r=1):w<=0:=by
   have e1:e=1:=by clear * - rr er en eu;omega
   have i0:i=0:=by have p:=ss e1;clear * - p ii vn;omega
   have sw:w≠1:=sm rr
   clear * - wi rr sw i0
   omega
  have vv (im:0< i+v):e=0:=by
   by_contra! h
   have e1:e=1:=OD en eu h
   have p:=ss e1
   clear * - p im
   omega
  have hk0 (ee:e=1) (kk:k=0) (ww:w=0):2<=h:=by
   have aa:a=0:=by clear * - en eu er rn ee kk ww gz sh an;omega
   have i0:i=0:=by have j:=ss ee;clear * - j ii vn;omega
   have mm:2<=middle:=by clear * - er ee cl mass aa yn i0;omega
   clear * - K6 mm ww
   omega
  have h0 (ii0:i=0) (ww:w=0):0<=h:=OD low ii0 ww
  have left(d:-k+r-w<=D):14*r-6*e-10*w+48*i-8*b-20*v+3*h<=P:=by
   dsimp only[P]
   clear * - d gz zn
   omega
  have right(d:k-r+w<=D):14*k+4*w-6*e+48*i-8*b-20*v+3*h<=P:=by
   dsimp only[P]
   clear * - d gz zn
   omega
  rcases vb with v0|v1
  .have is:i=0\/i=1:=OD ii iv v0
   rcases is with i0|i1
   .have b0:b=0:=OD bn bi i0
    rcases zl with d|d
    .have est:=left (OB d)
     by_cases ww:w=0
     .have hh:=h0 i0 ww
      clear * - est en eu er rn b0 v0 i0 ww hh
      omega
     by_cases rr:r=1
     .have wz:=hw rr
      clear * - est ih en eu rr wz b0 v0 i0
      omega
     clear * - est ih en eu er rn wi rr ww b0 v0 i0
     omega
    have est:=right d
    by_cases ww:w<0
    .have wz:=zero ww
     clear * - est ih en eu ww wz b0 v0 i0
     omega
    by_cases kk:k=0
    .have w0:w=0:=by clear * - ww kk so v0 i0 b0;omega
     by_cases ee:e=1
     .have hh:=hk0 ee kk w0
      clear * - est ee kk w0 hh b0 v0 i0
      omega
     have hh:=h0 i0 w0
     clear * - est en eu ee kk w0 hh b0 v0 i0
     omega
    clear * - est ih en eu ww kk ki b0 v0 i0
    omega
   have e0:=vv (by omega)
   rcases zl with d|d
   .have est:=left (OB d)
    clear * - est ih rn wi bi e0 v0 i1
    omega
   have est:=right d
   by_cases ww:w<0
   .have wz:=zero ww
    clear * - est ih ww wz bi e0 v0 i1
    omega
   clear * - est ih ww ki bi e0 v0 i1
   omega
  have i0:i=0:=OD ii iv v1
  have b0:b=0:=OD bn bi i0
  have e0:=vv (by omega)
  have ⟨r2,wz,wextra⟩:=v3 v1
  have m2:=(three v1).2
  rcases zl with d|d
  .have est:=left (OB d)
   clear * - est v1 i0 b0 e0 r2 wz mh m2
   omega
  have est:=right d
  by_cases ww:w<0
  .have extra:=wextra ww
   clear * - est mth v1 i0 b0 e0 ww extra r2 mh m2
   omega
  have hh:2<=h:=by
   have eq:w=0:=OC ww wz
   clear * - eq m2 K6
   omega
  clear * - est mth v1 i0 b0 e0 ww wz r2 hh
  omega
 have g32:32<=g:=OC gp gd
 rcases caseG with ⟨gr,fb,gc,wl,wr⟩|⟨ke,dg,vr,u0,np,nl⟩|⟨we,wb,wf,va⟩
 .have bound:14*(r-g)+w-32<=2*P:=by
   dsimp only[P]
   clear * - ii so bi eu EH4 K3 zz
   omega
  rcases fb with AD1|Yw
  .clear * - bound AD1 gr g32
   omega
  by_cases wh:0<=w
  .clear * - bound Yw wh g32 ii iv vn
   omega
  have sh:=mid.shift
  dsimp only[P]
  clear * - sh wh Yw gr g32 ii iv vn bi so EH4 K3 en eu zz an
  omega
 .have nd:=Wu u0 np (by omega:0<g)
  have de:n-1<=D:=OB nd
  have dn:0<=D:=OC nd np
  have ws:3*w<=2*r+3*i-b-4*v:=OC ke so
  have ZU:r>=29 ->0<=P:=by
   intro rr
   dsimp only[P]
   clear * - rr ke dg ws en eu ii bi vn iv EH4 zz
   omega
  by_cases rr:r>=29
  .exact ZU rr
  rcases nl with lhs|rhs
  .have dd:a+2*g-w-r-1<=D:=OC lhs de
   dsimp only[P]
   clear * - rr ke dd ws g32 en eu ii bi vn iv EH4 zz an
   omega
  have dd:2*g-r-i-2<=2*D:=OC rhs de
  by_cases r5:5<=r
  .dsimp only[P]
   clear * - r5 ke dd ws en eu ii bi vn iv EH4 zz
   omega
  have L8:v=1→e=1:=ve
  have K4:r<=4:=by omega
  have K7:8∣D+2*e:=nd.2.resolve_left (by clear * - g32 dg K4 ii iv vn en;omega)
  have K8:8∣g:=OB gd
  have K2:g-2*e<=D:=by
   obtain ⟨p,hp⟩:=K7
   obtain ⟨q,hq⟩:=K8
   clear * - hp hq dg K4 ii vn iv en
   omega
  have ip:=node (by omega:0<g)
  have L6:i=0\/i=1:=OD ii vn iv
  rcases L6 with i0|i1
  .have b0:b=0:=OD bn bi i0
   rcases vb with v0|v1
   .by_cases e0:e=0
    .by_cases k0:k=0
     .have w0:w=0:=by clear * - ke k0 ws i0 b0 v0 rn;omega
      have h0:0<=h:=OD low w0 i0
      dsimp only[P]
      clear * - h0 k0 w0 i0 b0 v0 e0 rn zz K2
      omega
     dsimp only[P]
     clear * - k0 ke ws rn e0 i0 b0 v0 ih zz K2
     omega
    have e1:e=1:=OD en eu e0
    have rs:r=1\/r=3:=by clear * - e1 er rn K4;omega
    rcases rs with r1|r3
    .have d1:g<=D:=by
      obtain ⟨p,hp⟩:=K7
      obtain ⟨q,hq⟩:=K8
      clear * - hp hq dd i0 r1 e1
      omega
     dsimp only[P]
     clear * - r1 e1 i0 b0 v0 ws ke ih zz d1
     omega
    by_cases w2:w=2
    .have h0:0<=h:=OD w2 i0 low
     dsimp only[P]
     clear * - r3 e1 i0 b0 v0 w2 ke h0 zz K2
     omega
    dsimp only[P]
    clear * - r3 e1 i0 b0 v0 w2 ws ke ih zz K2
    omega
   have e1:=L8 v1
   have rs:r=3:=by have r2:=vr v1;clear * - e1 r2 er K4;omega
   dsimp only[P]
   clear * - rs e1 i0 b0 v1 ws ke EH4 zz K2
   omega
  have e1:e=1:=OD ip eu i1
  have v0:v=0:=OD vn iv i1
  dsimp only[P]
  clear * - rn e1 i1 v0 ws ke bi ih zz K2
  omega
 have MG:2*r-e-a<=h \/D+u<=h-middle \/g+fd-AFX-1<=h-middle:=by
  by_cases hh:2*r-e-a<=h
  .exact .inl hh
  have ordered (j:ℤ) (o:C5v h (2*r-e-a) j):j=h:=by
   unfold C5v at o
   clear * - hh o
   omega
  have main:z+a+2*g-w-r=0:=OC zz we
  rcases charge with c|c
  .have eq:=ordered _ c.derivative.1
   exact .inr (.inl (OC eq main))
  have L7:=c.Ohy.1
  rcases c.derivative with ⟨he,_⟩|⟨j,jo,_,_,fj⟩
  .exact False.elim (hh (le_of_eq he.symm))
  rw[ordered _ jo,main,zero_add] at fj
  unfold C5v at fj
  clear * - fj L7
  omega
 have common:w+14*r-12*e-14*g+66*i-12*v-14+6*h<=2*P:=by
  dsimp only[P]
  clear * - so bi K3 zz
  omega
 have gr:3*r>=2*g+a-i+4*v:=OC we wb
 have shape:6*g+5*a+2*e<=9*r+5*i+2:=OC we wf
 rcases MG with hi|ju|hcross
 .have est:25*r-12*g-18*e-5*a+66*i-12*v-14<=2*P:=by
   clear * - common we hi
   omega
  clear * - est shape gr g32 eu ii iv vn an
  omega
 .have Kj:13*r-12*g+a-12*e+66*i-12*v-20+6*middle<=2*P:=by
   clear * - common we mh
   omega
  have L5:6*g-2*r+10*a-12*e+60*i-20+6*middle<=2*P:=by
   dsimp only[P]
   clear * - zz so bi ju ord K3 we
   omega
  clear * - Kj L5 g32 eu ii iv vn an K9
  omega
 have est:25*r-6*g-5*a-12*e+66*i-12*v-20-30*AFX+6*y₀+6*fd<=2*P:=by
  clear * - common hcross mass we
  omega
 by_cases iz:i=0
 .by_cases ez:e=0
  .have v0:v=0:=OD ez ve vb
   clear * - est shape gr g32 an cl first yn iz ez v0
   omega
  have e1:e=1:=OD en eu ez
  have AD1:2*AFX<=r-1:=by clear * - cl er iz e1;omega
  have K5:10*r-6*g-5*a-12*v-17<=2*P:=by
   clear * - est AD1 iz e1 first yn
   omega
  rcases vb with v0|v1
  .clear * - K5 shape gr iz e1 v0 g32 an
   omega
  have a1:=va v1
  by_cases rr:29<=r
  .clear * - K5 shape rr iz e1 v1
   omega
  have g0:g=32:=by clear * - gd g32 gr rr iz a1 v1;omega
  clear * - K5 gr iz g0 a1 v1
  omega
 have i1:i=1:=by clear * - ii iv vn iz;omega
 have v0:v=0:=OD i1 iv vn
 clear * - est cl shape gr g32 an yn eu first i1 v0
 omega
end ProximityPrize.SubmissionBinaryLower.T60
