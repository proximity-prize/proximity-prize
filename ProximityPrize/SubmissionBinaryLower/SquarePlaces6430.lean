import ProximityPrize.SubmissionBinaryLower.FlatPivot70
import ProximityPrize.SubmissionBinaryLower.IntSum73
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
open ucP
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
attribute [local irreducible] Ndom
set_option maxRecDepth 4900
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "G" =>FractionRing L[X]
local notation "I" =>BinaryIRSProfile.Index
local notation "jK" =>(algebraMap K L)
local notation "ext" =>(extend jK)
private theorem uBPf (x y z:E) (hn:x+y+z≠0):
 spatialDegree (x+y+z)<=max (max (spatialDegree x) (spatialDegree y)) (spatialDegree z):=by
 by_cases c:x+y=0
 ·rw[c,zero_add];exact le_max_right _ _
 exact (ukm hn).trans (max_le_max (ukm c) le_rfl)
namespace Data
variable (d:Data)
theorem uBlL {b g:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
   (bn:b≠0) (dn:d.den≠0) (nn:d.num=0) (gl:g^2=d.lam)
   (z:rationalDerivative d.root≠0):
  4*spatialDegree (rationalDerivative d.root) <=
   max (max (spatialDegree b+2*spatialDegree d.o) (7+4*spatialDegree d.o))
    (2*(spatialDegree d.a+spatialDegree d.V-spatialDegree d.P)):=by
 obtain ⟨low,high,lp,ls,_,de⟩:=uA9n
 have ln:planeMap low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let m:=planeMap high
 let h:=d.root+m^2*d.o
 have hd:rationalDerivative h=rationalDerivative d.root:=by
  unfold h
  rw[ufR,ugO,uhJ,d.od,zero_mul,mul_zero,zero_add,add_zero]
 have hn:h≠0:=fun e=>z (by rw[<-hd,e,umm])
 have eq:h^4=d.lam*b*d.o^2+planeMap low*d.o^4+d.lam*d.a^2*d.V^2/d.P^2:=by
  have sp:d.root^2=d.Q*d.o+g*d.a*d.V/d.P:=(d.spec dn nn gl).2
  unfold h
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,sp,add_pow_char _ _ 2,
    add_pow_char _ _ 2,div_pow,mul_pow,mul_pow,mul_pow,gl,bg,de,map_add,map_pow]
  unfold m
  linear_combination ((planeMap high)^8*d.o^4)*CharTwo.two_eq_zero (R:=E)
 have hh:=uBPf _ _ _ (eq ▸ pow_ne_zero 4 hn)
 rw[<-eq,udA hn,uc8 (mul_ne_zero d.ln bn) (pow_ne_zero _ d.onz),
    uc8 d.ln bn,udA d.onz,uc8 ln (pow_ne_zero _ d.onz),
    udA d.onz,spatialDegree_algebraMap,
    ufz (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    uc8 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn),
    uc8 d.ln (pow_ne_zero _ d.an),udA d.an,udA d.vn,
    udA d.pn,d.ld] at hh
 have db:=ujh h (by rwa[hd])
 rw[hd] at db
 clear*-db hh ls
 omega
theorem uCNR {b g:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
   (bn:b≠0) (dn:d.den≠0) (nn:d.num=0) (gl:g^2=d.lam)
   {y₀:E} (ys:d.root*d.o=y₀^2) (z:rationalDerivative y₀≠0):
  8*spatialDegree (rationalDerivative y₀)-4*spatialDegree d.o <=
   max (max (spatialDegree b+2*spatialDegree d.o) (15+4*spatialDegree d.o))
    (2*(spatialDegree d.a+spatialDegree d.V-spatialDegree d.P)):=by
 obtain ⟨low,high,lp,ls,_,de⟩:=usP 4 (by decide)
 change low.natDegree<16 at ls
 change Ndom=low+high^16 at de
 have ln:planeMap low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let m:=(planeMap high)^2
 let h:=d.root+m^2*d.o
 let U:=y₀+m*d.o
 have hd:rationalDerivative U=rationalDerivative y₀:=by
  unfold U m
  rw[ufR,ugO,uhJ,d.od,zero_mul,mul_zero,zero_add,add_zero]
 have un:U≠0:=fun e=>z (by rw[<-hd,e,umm])
 have uu:h*d.o=U^2:=by
  unfold h U
  rw[add_pow_char _ _ 2,add_mul,ys,mul_pow]
  ring
 have hn:h≠0:=fun e=>pow_ne_zero 2 un (by rw[<-uu,e,zero_mul])
 have ss:=congrArg spatialDegree uu
 rw[uc8 hn d.onz,udA un] at ss
 norm_num at ss
 have eq:h^4=d.lam*b*d.o^2+planeMap low*d.o^4+d.lam*d.a^2*d.V^2/d.P^2:=by
  have sp:d.root^2=d.Q*d.o+g*d.a*d.V/d.P:=(d.spec dn nn gl).2
  unfold h
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,sp,add_pow_char _ _ 2,
    add_pow_char _ _ 2,div_pow,mul_pow,mul_pow,mul_pow,gl,bg,de,map_add,map_pow]
  unfold m
  linear_combination ((planeMap high)^16*d.o^4)*CharTwo.two_eq_zero (R:=E)
 have hh:=uBPf _ _ _ (eq ▸ pow_ne_zero 4 hn)
 rw[<-eq,udA hn,uc8 (mul_ne_zero d.ln bn) (pow_ne_zero _ d.onz),
    uc8 d.ln bn,udA d.onz,uc8 ln (pow_ne_zero _ d.onz),
    udA d.onz,spatialDegree_algebraMap,
    ufz (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    uc8 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn),
    uc8 d.ln (pow_ne_zero _ d.an),udA d.an,udA d.vn,
    udA d.pn,d.ld] at hh
 have db:=ujh U (by rwa[hd])
 rw[hd] at db
 clear*-db hh ls ss
 omega
theorem nlim (nn:d.num=0):
   2*spatialDegree d.o+4*spatialDegree d.V=2*spatialDegree d.a+6*spatialDegree d.P:=by
 unfold num at nn
 have e:=eq_neg_of_add_eq_zero_left nn
 have z:=congrArg spatialDegree e
 dsimp only[spatialDegree] at z
 rw[map_neg,RatFunc.intDegree_neg] at z
 change spatialDegree (d.o^2*d.V^4)=spatialDegree (d.lam*d.a^2*d.P^6) at z
 rw[uc8 (pow_ne_zero _ d.onz) (pow_ne_zero _ d.vn),udA d.onz,
  udA d.vn,uc8 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn),
  uc8 d.ln (pow_ne_zero _ d.an),udA d.an,udA d.pn,d.ld] at z
 norm_num at z;exact z
theorem nup (nn:d.num≠0):
   spatialDegree d.num<=max (2*spatialDegree d.o+4*spatialDegree d.V)
     (2*spatialDegree d.a+6*spatialDegree d.P):=by
 unfold num at nn
 have z:=ukm nn
 rw[uc8 (pow_ne_zero _ d.onz) (pow_ne_zero _ d.vn),udA d.onz,
  udA d.vn,uc8 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn),
  uc8 d.ln (pow_ne_zero _ d.an),udA d.an,udA d.pn,d.ld] at z
 norm_num only[Nat.cast_ofNat,zero_add] at z
 exact z
theorem dbig (h:2*spatialDegree d.P<spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V):
   d.den≠0/\spatialDegree d.den=spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V:=by
 have he:spatialDegree (d.o*d.R^2*d.V)=spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V:=by
  rw[uc8 (mul_ne_zero d.onz (pow_ne_zero _ d.rn)) d.vn,
    uc8 d.onz (pow_ne_zero _ d.rn),udA d.rn]
  norm_num
 rw[<-he] at h ⊢
 exact usV (pow_ne_zero _ d.pn) (mul_ne_zero (mul_ne_zero d.onz (pow_ne_zero _ d.rn)) d.vn)
   (by rw[udA d.pn];norm_num;exact h)
end Data
namespace Data
variable (d:Data)
private theorem uDH6 {a o p v r i l j w y:ℤ} (lo:l=0\/l=1)
  (sub:i<=l) (ha:0<=a) (ho:0<=o) (hp:-3*l<=p) (eo:o%2=0)
  (eq:o+2*v=a+3*p) (credit:j=0\/j=1/\4-3*l<=p)
  (h:w=2*a+3*r+p-v) (ww:0<=2*w\/a+v-p<=2*w)
  (even:w%2=0) (dy:2*y=w+o):
  a+p-v+r-l+j<=y-y%2:=by
 have h1:0<=y:=by rcases ww with hh|hh<;>omega
 have h2:0<=p+3*l-3*j:=by rcases credit with rfl|⟨rfl,_⟩<;>omega
 have h3:2*(y+p)=3*(a+r+2*p-v):=by omega
 have h4:3*(y%2)<=y+p+3*l-3*j:=by
  have hcase:y%2=0\/y%2=1:=by omega
  have dv:y+p+3*l-3*j=3*(y+p-(a+r+2*p-v)+l-j):=by omega
  clear*-h1 h2 hcase dv
  omega
 omega
private theorem uDCM {a o p v r i l w:ℤ}
  (sub:i<=l) (ha:0<=a) (eo:o%2=0) (ev:v%2=0)
  (eq:o+2*v=a+3*p) (h:w=2*a+3*r+p-v)
  (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
  (lo:l=0\/l=1):
  p+r+i-v-l<=w-w%2:=by
 have hw:w%2=(a+r)%2:=by omega
 have hn:0<=a+r:=by omega
 have hx:w%2<=2*(a+r):=by rw[hw];omega
 omega
theorem VJI (x:L) {i l:ℤ} (s:Site d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam):
  atX x d.o+2*atX x d.V=atX x d.a+3*atX x d.P/\
  atX x d.root=2*atX x d.a+3*atX x d.R+atX x d.P-atX x d.V/\
  (0<=2*atX x d.root\/atX x d.a+atX x d.V-atX x d.P<=2*atX x d.root):=by
 obtain ⟨r,eq⟩:=d.spec dn nn gl
 have gn:g≠0:=fun e=>d.ln (by rw[<-gl,e];simp)
 have gx:=wg3 gn;have ax:=wg3 d.an;have vx:=wg3 d.vn;have px:=wg3 d.pn
 have ox:=wg3 d.onz;have rx:=wg3 d.rn;have lx:=wg3 d.ln
 have go:ord x (ext g)=0:=by
  have gg:=d.lo x
  rw[<-gl,map_pow,ord_pow x gx] at gg;omega
 have rel:=congrArg (fun u=>ord x (ext u)) r
 rw[map_mul,map_pow,map_mul,map_mul,map_pow,ord_mul x ox (pow_ne_zero _ vx),ord_pow x vx,
  ord_mul x (mul_ne_zero gx ax) (pow_ne_zero _ px),ord_mul x gx ax,ord_pow x px,go] at rel
 norm_num at rel
 have ww:=oa x (pow_ne_zero 2 (wg3 d.nzroot)) (a:=ext d.Q*ext d.o)
    (b:=ext g*ext d.a*ext d.V/ext d.P)
    (by rw[<-map_pow];unfold root;rw[eq,map_add,map_mul,map_div₀,map_mul,map_mul])
 rw[ord_pow x (wg3 d.nzroot),ord_mul x (wg3 d.qn) ox,
     ord_div x (mul_ne_zero (mul_ne_zero gx ax) vx) px,
     ord_mul x (mul_ne_zero gx ax) vx,ord_mul x gx ax,go] at ww
 have h:atX x d.root=2*atX x d.a+3*atX x d.R+atX x d.P-atX x d.V:=by
  unfold atX root
  rw[map_div₀,map_mul,map_mul,map_mul,map_pow,map_pow,
     ord_div x (mul_ne_zero (mul_ne_zero (mul_ne_zero lx (pow_ne_zero _ ax)) (pow_ne_zero _ rx)) px) vx,
     ord_mul x (mul_ne_zero (mul_ne_zero lx (pow_ne_zero _ ax)) (pow_ne_zero _ rx)) px,
     ord_mul x (mul_ne_zero lx (pow_ne_zero _ ax)) (pow_ne_zero _ rx),
     ord_mul x lx (pow_ne_zero _ ax),ord_pow x ax,ord_pow x rx,d.lo]
  norm_num
 have hq:=s.hq
 have ho:=s.ho
 refine ⟨rel,h,?_⟩
 clear*-ww hq ho
 unfold atX at *
 norm_num at ww
 omega
theorem uD2D (x:L) {i l:ℤ} (s:Site d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam)
   (j:ℤ) (credit:j=0\/j=1/\4-3*l<=atX x d.k/\4-3*l<=atX x d.P/\
    4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R))):
  atX x d.a%2+4*j<=atX x d.P+4*l:=by
 have eo:atX x d.o%2=0:=wgE x d.onz d.od
 have eq:=(d.VJI x s dn nn gl).1
 have lo:=s.lo
 have hp:=s.ht
 clear*-lo hp eo eq credit
 rcases credit with rfl|⟨rfl,_,_,_⟩<;>omega
theorem uCNN (x:L) {i l:ℤ} (s:Site d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam)
   (j:ℤ) (credit:j=0\/j=1/\4-3*l<=atX x d.k/\4-3*l<=atX x d.P/\
    4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
   (z:rationalDerivative d.root=0) {y₀:E} (yn:y₀≠0) (ys:d.root*d.o=y₀^2):
  atX x d.a+atX x d.P-atX x d.V+atX x d.R-l+j<=atX x y₀-atX x y₀%2:=by
 obtain ⟨eq,h,ww⟩:=d.VJI x s dn nn gl
 have ox:=wg3 d.onz
 have dy:2*atX x y₀=atX x d.root+atX x d.o:=by
  unfold atX
  rw[<-ord_mul x (wg3 d.nzroot) ox,<-map_mul,ys,map_pow,ord_pow x (wg3 yn)]
  norm_num
 exact uDH6 s.lo s.sub s.ha s.ho s.ht (wgE x d.onz d.od) eq
  (credit.imp_right fun hh=>⟨hh.1,hh.2.2.1⟩) h ww (wgE x d.nzroot z) dy
theorem uBlB (x:L) {i l:ℤ} (s:Site d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam)
   (z:rationalDerivative d.root≠0):
  atX x d.P+atX x d.R+i-atX x d.V-l<=atX x (rationalDerivative d.root):=by
 obtain ⟨eq,h,_⟩:=d.VJI x s dn nn gl
 apply le_trans (uDCM s.sub s.ha (wgE x d.onz d.od) s.ev eq h s.fj s.lo)
 unfold atX
 rw[<-uh8]
 apply ugV x (wg3 d.nzroot)
 rw[uh8]
 exact wg3 z
end Data
namespace Data
theorem zln (x:L) {a b:E} (an:a≠0) (bn:b≠0):atX x (a*b)=atX x a+atX x b:=by
 unfold atX;rw[map_mul,ord_mul x (wg3 an) (wg3 bn)]
theorem zlq (x:L) {a b:E} (an:a≠0) (bn:b≠0):atX x (a/b)=atX x a-atX x b:=by
 unfold atX;rw[map_div₀,ord_div x (wg3 an) (wg3 bn)]
theorem zlp (x:L) {a:E} (an:a≠0) (n:ℕ):atX x (a^n)=n*atX x a:=by
 unfold atX;rw[map_pow,ord_pow x (wg3 an)]
theorem zlK (x:L) {a b c:E} (cn:c≠0) (e:c=a+b):
 min (atX x a) (atX x b)<=atX x c:=by
 apply oa x (wg3 cn)
 rw[e,map_add]
theorem zlw (x:L) {a b c:E} (cn:c≠0) (an:a≠0) (bn:b≠0) (e:c=a+b):
 min (atX x a) (atX x b)<=atX x c/\min (atX x c) (atX x b)<=atX x a/\
 min (atX x c) (atX x a)<=atX x b:=by
 refine ⟨zlK x cn e,zlK x an ?_,zlK x bn ?_⟩
 ·rw[e,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 ·rw[e,add_comm a,add_assoc,CharTwo.add_self_eq_zero,add_zero]
theorem zls (x:L) {a:E} (an:a≠0) (hn:rationalDerivative a≠0):
 atX x a-atX x a%2<=atX x (rationalDerivative a):=by
 unfold atX;rw[<-uh8];apply ugV x (wg3 an);rw[uh8];exact wg3 hn
theorem zlx {a k p v r l j:ℤ}
 (ev:v%2=0)
 (ht:-3*l<=p)
 (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
 (credit:j=0\/j=1/\4-3*l<=k/\4-3*l<=p/\4<=v+max 0 (-(a+2*r)))
 :
  0<=a+v+4*l-4*j-a%2+(r+p-v-(r+p-v)%2):=by
 omega
theorem zly {a q o k p v r i l j h e:ℤ}
 (lo:l=0\/l=1)
 (sub:i<=l)
 (ev:v%2=0)
 (one:i=0\/i=1)
 (ek:k%2=0)
 (oEven:o%2=0)
 (hk:-2*l<=k)
 (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
 (hq:0<=q)
 (he:h%2=0)
 (ze:(r+p-v)%2=0)
 (ha:0<=a)
 (ho:0<=o)
 (keep71:a<=2*o+2)
 (ht:-3*l<=p)
 (hv:i<=2*v+8*l+a)
 (v0:-4*l<=v+max 0 (-(a+2*r)))
 (credit:j=0\/j=1/\4-3*l<=k/\4-3*l<=p/\4<=v+max 0 (-(a+2*r)))
 (uord0:min (o+2*r) (q+2*(p-k))<=v-k)
 (al:min (v-k) (q+2*(p-k))<=o+2*r)
 (aj:min (v-k) (o+2*r)<=q+2*(p-k))
 (keyord0:min (k) (2*a+4*r)<=q+(v-k))
 (ai:min (q+(v-k)) (2*a+4*r)<=k)
 (ab:min (q+(v-k)) (k)<=2*a+4*r)
 (am:min (2*p) (o+2*r+v)<=e)
 (denord1:min (e) (o+2*r+v)<=2*p)
 (ak:min (k+2*o+2*v) (2*a+2*p+e)<=h)
 (auxord2:min (h) (k+2*o+2*v)<=2*a+2*p+e)
 (qord:a-a%2<=2*q)
 :
  let dd:=o/2+v+p-(h+v)/2
  let bb:=2*p-o/2-3*(v/2)
  let xx:=a-(h+v+o)/2+4*p-v
  0<= -a+o-2*p+2*v-4*i+16*l+2*j+h+a%2+2*(max (dd-dd%2) (min (bb-bb%2) (xx-xx%2))-dd):=by
 have subh:k+2*o+2*v<=h\/2*a+4*p<=h\/2*a+2*p+o+2*r+v<=h:=by clear*-ak am;omega
 have jn:0<=j:=by clear*-credit;omega
 suffices (a/2+v/2)%2<= -(a/2)+o/2-p+v-2*i+8*l+h/2\/
    ((a/2+v/2)%2<= -(a/2)-o/2-v-2*i+8*l+2*(h/2)/\
     (a/2+v/2)%2<=a-a/2-o/2-v-2*i+8*l+2*p+h/2) by
  clear*-this ev oEven he jn
  dsimp only
  omega
 rcases subh with g|g|g
 ·clear*-g one ab aj hk fj hq qord ai al v0 ht ek keep71 ho lo sub hv ev he oEven ha
  by_contra! no
  have nt:-(a/2)+o/2-p+v-2*i+8*l+h/2<=0:=by clear*-no;omega
  have ny:-(a/2)-o/2-v-2*i+8*l+2*(h/2)<=0\/a-a/2-o/2-v-2*i+8*l+2*p+h/2<=0:=by clear*-no;omega
  suffices a/2=0/\v/2= -2*l/\0<= -(a/2)-o/2-v-2*i+8*l+2*(h/2) by
   clear*-this no ha ev oEven he sub lo ht g
   rcases lo with rfl|rfl<;>omega
  clear no
  rw[min_le_iff] at ai al
  have small:a<=3:=by rcases lo with rfl|rfl<;>omega
  have vl:-4*l<=v:=by clear*-small hv ev one;omega
  by_cases gg:k= -2*l<;>rcases lo with rfl|rfl<;>by_cases g1:a<=1<;>omega
 ·clear*-g ht ev ho ha lo sub hv he oEven
  rcases lo with rfl|rfl<;>omega
 ·clear*-g one ho ek fj v0 ab aj oEven ht hk keep71 hq ha lo sub hv he ev
  by_contra! no
  have nt:-(a/2)+o/2-p+v-2*i+8*l+h/2<=0:=by clear*-no;omega
  have ny:-(a/2)-o/2-v-2*i+8*l+2*(h/2)<=0\/a-a/2-o/2-v-2*i+8*l+2*p+h/2<=0:=by clear*-no;omega
  suffices a/2=0/\v/2= -2*l/\0<= -(a/2)+o/2-p+v-2*i+8*l+h/2 by
   clear*-this no ha ev oEven he sub lo ht g
   rcases lo with rfl|rfl<;>omega
  clear no
  rw[min_le_iff] at ab aj
  have small:a<=3:=by rcases lo with rfl|rfl<;>omega
  have vl:-4*l<=v:=by clear*-small hv ev one;omega
  by_cases gg:k= -2*l<;>rcases lo with rfl|rfl<;>by_cases g1:a<=1<;>omega
theorem zlz {a q o k p v r i l j h:ℤ}
 (lo:l=0\/l=1)
 (sub:i<=l)
 (ev:v%2=0)
 (one:i=0\/i=1)
 (ek:k%2=0)
 (hq:0<=q)
 (ho:0<=o)
 (ha:0<=a)
 (keep71:a<=2*o+2)
 (hk:-2*l<=k)
 (ht:-3*l<=p)
 (hv:i<=2*v+8*l+a)
 (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
 (v0:-4*l<=v+max 0 (-(a+2*r)))
 (credit:j=0\/j=1/\4-3*l<=k/\4-3*l<=p/\4<=v+max 0 (-(a+2*r)))
 (oEven:o%2=0)
 (uord0:min (o+2*r) (q+2*(p-k))<=v-k)
 (uord2:min (v-k) (o+2*r)<=q+2*(p-k))
 (keyord0:min (k) (2*a+4*r)<=q+(v-k))
 (keyord1:min (q+(v-k)) (2*a+4*r)<=k)
 (keyord2:min (q+(v-k)) (k)<=2*a+4*r)
 (qord:a-a%2<=2*q)
 (ze:(r+p-v)%2=0)
 (ap:(o/2+v+p-(h+v)/2)%2=0)
 :
  0<=a+2*v-4*i+10*l-8*j+a%2-2*((a+(h+v+o)/2)%2):=by
 have vpar:v%2=0:=by omega
 have op:(a+(h+v+o)/2)%2=(a+p)%2:=by clear*-ap oEven vpar;omega
 rw[op]
 clear h ap op
 rcases lo with rfl|rfl<;>rcases credit with rfl|⟨rfl,c1,c2,c3⟩<;>by_cases a2:a+2*r<0<;>omega
theorem zlA {a q o k p v r i l j:ℤ}
 (one:i=0\/i=1)
 (sub:i<=l)
 (lo:l=0\/l=1)
 (ek:k%2=0)
 (hk:-2*l<=k)
 (v0:-4*l<=v+max 0 (-(a+2*r)))
 (keep71:a<=2*o+2)
 (ha:0<=a)
 (hq:0<=q)
 (ho:0<=o)
 (ev:v%2=0)
 (ht:-3*l<=p)
 (hv:i<=2*v+8*l+a)
 (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
 (credit:j=0\/j=1/\4-3*l<=k/\4-3*l<=p/\4<=v+max 0 (-(a+2*r)))
 (aj:min (v-k) (o+2*r)<=q+2*(p-k))
 (ab:min (q+(v-k)) (2*a+4*r)<=k)
 (ai:min (q+(v-k)) (k)<=2*a+4*r)
 (ze:(r+p-v)%2=0)
 (kt:(k-2*p)%4=0)
 :
  0<=a+p+r-i+5*l-2*j-a%2-2*((k+r-p)/2%2):=by
 have w:((k+r-p)/2%2)=(p+r)/2%2:=by clear*-kt;omega
 rw[w]
 have even:(r+p)%2=0:=by clear*-ev ze;omega
 clear w ze
 by_contra! no
 have rare:a=3/\p=0/\r= -2:=by
  clear aj ab ai
  rcases lo with rfl|rfl<;>rcases credit with rfl|⟨rfl,c1,c2,c3⟩<;>by_cases o:a<=3<;>omega
 obtain ⟨rfl,rfl,rfl⟩:=rare
 omega
theorem zlB {a q o k p v r i l j:ℤ}
 (lo:l=0\/l=1)
 (sub:i<=l)
 (one:i=0\/i=1)
 (hq:0<=q)
 (hk:-2*l<=k)
 (hv:i<=2*v+8*l+a)
 (keep71:a<=2*o+2)
 (ha:0<=a)
 (ho:0<=o)
 (ek:k%2=0)
 (ev:v%2=0)
 (ht:-3*l<=p)
 (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
 (v0:-4*l<=v+max 0 (-(a+2*r)))
 (reg:i=1->a=1->v= -4->0<=r)
 (credit:j=0\/j=1/\4-3*l<=k/\4-3*l<=p/\4<=v+max 0 (-(a+2*r)))
 (aj:min (o+2*r) (q+2*(p-k))<=v-k)
 (ai:min (k) (2*a+4*r)<=q+(v-k))
 (ab:min (q+(v-k)) (2*a+4*r)<=k)
 (qord:a-a%2<=2*q)
 (neg:i=1->a+2*r< -1->a+2*r-2<=v)
 (ap:(a+p)%2=0)
 (w4:(k+r-p)%4=0)
 :
  0<=17*a+19*v+10*r-38*i+100*l-76*j-31*(a%2):=by
 by_contra! no
 have rare:a<=3/\(a=1\/a=3):=by
  clear aj ai ab
  rcases lo with rfl|rfl<;>rcases credit with rfl|⟨rfl,c1,c2,c3⟩<;>by_cases o:a<=3<;>omega
 have pat:(a=1/\r=1/\(v=4/\l=0\/v=0/\l=0\/v= -4/\l=1))\/(a=3/\r= -1/\v= -4/\l=1):=by
  clear aj ai ab
  rcases rare.2 with rfl|rfl<;>rcases lo with rfl|rfl<;>rcases credit with rfl|⟨rfl,c1,c2,c3⟩<;>omega
 clear*-credit no sub one pat qord aj ai ab ek w4 hk ht ho ap
 rcases pat with ⟨rfl,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,rfl,rfl,rfl⟩<;>omega
theorem zlC {a q o k p v r i l j:ℤ}
 (lo:l=0\/l=1)
 (sub:i<=l)
 (ev:v%2=0)
 (one:i=0\/i=1)
 (ho:0<=o)
 (hk:-2*l<=k)
 (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
 (v0:-4*l<=v+max 0 (-(a+2*r)))
 (hv:i<=2*v+8*l+a)
 (ha:0<=a)
 (hq:0<=q)
 (keep71:a<=2*o+2)
 (ek:k%2=0)
 (ht:-3*l<=p)
 (reg:i=1->a=1->v= -4->0<=r)
 (credit:j=0\/j=1/\4-3*l<=k/\4-3*l<=p/\4<=v+max 0 (-(a+2*r)))
 (oEven:o%2=0)
 (uord1:min (v-k) (q+2*(p-k))<=o+2*r)
 (uord2:min (v-k) (o+2*r)<=q+2*(p-k))
 (keyord2:min (q+(v-k)) (k)<=2*a+4*r)
 (pivot:o+2*v=a+3*p)
 (dpar:(2*a+3*r+p-v)%2=0)
 (jl:((2*a+3*r+p-v+o)/2)%2=0)
 :
  0<=a+o+p+2*r-8*i+8*l-8*j-4*(a%2):=by
 have par:(a+r-v)%4=0:=by
  have t:(3*(a+r-v))%4=0:=by clear*-pivot dpar jl oEven;omega
  clear*-t
  have u:3*(a+r-v)=4*(3*(a+r-v)/4):=by omega
  have cut:a+r-v=4*(a+r-v)-3*(a+r-v):=by omega
  rw[cut,u];omega
 have ar:a%2=p%2:=by clear*-pivot oEven;omega
 suffices 0<=a+r-v+2*(p-p%2)-4*(i-l+j) by clear*-this ar pivot;omega
 clear jl dpar ar
 rcases lo with rfl|rfl<;>rcases credit with rfl|⟨rfl,c1,c2,c3⟩<;>by_cases cf:p%2=0<;>by_cases z:v<=4<;>omega
structure zBe (d:Data) (x:L):Prop where
 uord:min (atX x d.o+2*atX x d.R) (atX x d.Q+2*(atX x d.P-atX x d.k))<=atX x d.V-atX x d.k/\min (atX x d.V-atX x d.k) (atX x d.Q+2*(atX x d.P-atX x d.k))<=atX x d.o+2*atX x d.R/\min (atX x d.V-atX x d.k) (atX x d.o+2*atX x d.R)<=atX x d.Q+2*(atX x d.P-atX x d.k)
 keyord:min (atX x d.k) (2*atX x d.a+4*atX x d.R)<=atX x d.Q+(atX x d.V-atX x d.k)/\min (atX x d.Q+(atX x d.V-atX x d.k)) (2*atX x d.a+4*atX x d.R)<=atX x d.k/\min (atX x d.Q+(atX x d.V-atX x d.k)) (atX x d.k)<=2*atX x d.a+4*atX x d.R
theorem wkn (d:Data) (x:L):zBe d x:=by
 have u:=zlw x d.un (mul_ne_zero d.onz (pow_ne_zero 2 d.rn)) (mul_ne_zero d.qn (pow_ne_zero 2 d.tn)) d.rel
 rw[zln x d.onz (pow_ne_zero _ d.rn),zln x d.qn (pow_ne_zero _ d.tn),zlp x d.rn,zlp x d.tn] at u
 have e:=zlw x (mul_ne_zero d.qn d.un) d.kn (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero 2 d.an)) (pow_ne_zero 4 d.rn)) d.key
 rw[zln x d.qn d.un,zln x (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.rn),zln x d.ln (pow_ne_zero _ d.an),zlp x d.an,zlp x d.rn,show atX x d.lam=0 from d.lo x] at e
 norm_num only [Nat.cast_ofNat,zero_add] at u e
 constructor <;>rw[d.atV] <;>try rw[d.atP]
 ·clear*-u;omega
 ·clear*-e;omega
structure jEi (d:Data) (x:L):Prop where
 denord:min (2*atX x d.P) (atX x d.o+2*atX x d.R+atX x d.V)<=atX x d.den/\min (atX x d.den) (atX x d.o+2*atX x d.R+atX x d.V)<=2*atX x d.P/\min (atX x d.den) (2*atX x d.P)<=atX x d.o+2*atX x d.R+atX x d.V
 auxord:min (atX x d.k+2*atX x d.o+2*atX x d.V) (2*atX x d.a+2*atX x d.P+atX x d.den)<=atX x d.aux/\min (atX x d.aux) (2*atX x d.a+2*atX x d.P+atX x d.den)<=atX x d.k+2*atX x d.o+2*atX x d.V/\min (atX x d.aux) (atX x d.k+2*atX x d.o+2*atX x d.V)<=2*atX x d.a+2*atX x d.P+atX x d.den
theorem zlD (d:Data) (x:L) (dn:d.den≠0) (hn:d.aux≠0):jEi d x:=by
 have u:=zlw x dn (pow_ne_zero 2 d.pn) (mul_ne_zero (mul_ne_zero d.onz (pow_ne_zero 2 d.rn)) d.vn) rfl
 rw[zlp x d.pn,zln x (mul_ne_zero d.onz (pow_ne_zero _ d.rn)) d.vn,zln x d.onz (pow_ne_zero _ d.rn),zlp x d.rn] at u
 have h:=zlw x hn (mul_ne_zero (mul_ne_zero d.kn (pow_ne_zero 2 d.onz)) (pow_ne_zero 2 d.vn)) (mul_ne_zero (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero 2 d.an)) (pow_ne_zero 2 d.pn)) dn) rfl
 rw[zln x (mul_ne_zero d.kn (pow_ne_zero _ d.onz)) (pow_ne_zero _ d.vn),zln x d.kn (pow_ne_zero _ d.onz),zlp x d.onz,zlp x d.vn,zln x (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn)) dn,zln x (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn),zln x d.ln (pow_ne_zero _ d.an),zlp x d.an,zlp x d.pn,show atX x d.lam=0 from d.lo x] at h
 norm_num only [Nat.cast_ofNat,zero_add] at u h
 exact ⟨u,h⟩
theorem zlt (w:E) (cost:ℤ)
 (wn:w^4+planeMap Ndom≠0) (wc:spatialDegree (w^4+planeMap Ndom)<=cost)
 (hd:rationalDerivative w≠0):
 4*spatialDegree (rationalDerivative w)<=cost\/4*spatialDegree (rationalDerivative w)<=8:=by
 obtain ⟨low,high,lp,ls,_,de⟩:=usP 3 (by decide)
 change low.natDegree<8 at ls
 change Ndom=low+high^8 at de
 have ln:planeMap low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let f:=w+(planeMap high)^2
 have eq:rationalDerivative f=rationalDerivative w:=by unfold f;rw[ufR,uhJ,add_zero]
 have fn:f≠0:=fun e=>hd (by rw[<-eq,e,umm])
 have e:f^4=(w^4+planeMap Ndom)+planeMap low:=by
  have p:w^(2^2)+((planeMap high)^2)^(2^2)=(w+(planeMap high)^2)^(2^2):=
   (add_pow_char_pow _ _ 2 2).symm
  change (w+(planeMap high)^2)^(2^2)=_
  rw[<-p,<-pow_mul,de,map_add,map_pow]
  change w^4+(planeMap high)^8=w^4+(planeMap low+(planeMap high)^8)+planeMap low
  rw[add_assoc,add_comm (planeMap low),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have up:=ukm (e ▸ pow_ne_zero 4 fn)
 rw[<-e,udA fn,spatialDegree_algebraMap] at up
 have lim:=ujh f (by rwa[eq])
 rw[eq] at lim
 clear*-up lim wc ls
 omega
theorem zlu (w:E) (cost:ℤ)
 (wn:w^8+planeMap Ndom≠0) (wc:spatialDegree (w^8+planeMap Ndom)<=cost)
 (hd:rationalDerivative w≠0):
 8*spatialDegree (rationalDerivative w)<=cost\/8*spatialDegree (rationalDerivative w)<=16:=by
 obtain ⟨low,high,lp,ls,_,de⟩:=usP 4 (by decide)
 change low.natDegree<16 at ls
 change Ndom=low+high^16 at de
 have ln:planeMap low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let f:=w+(planeMap high)^2
 have eq:rationalDerivative f=rationalDerivative w:=by unfold f;rw[ufR,uhJ,add_zero]
 have fn:f≠0:=fun e=>hd (by rw[<-eq,e,umm])
 have e:f^8=(w^8+planeMap Ndom)+planeMap low:=by
  have p:w^(2^3)+((planeMap high)^2)^(2^3)=(w+(planeMap high)^2)^(2^3):=
   (add_pow_char_pow _ _ 2 3).symm
  change (w+(planeMap high)^2)^(2^3)=_
  rw[<-p,<-pow_mul,de,map_add,map_pow]
  change w^8+(planeMap high)^16=w^8+(planeMap low+(planeMap high)^16)+planeMap low
  rw[add_assoc,add_comm (planeMap low),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have up:=ukm (e ▸ pow_ne_zero 8 fn)
 rw[<-e,udA fn,spatialDegree_algebraMap] at up
 have lim:=ujh f (by rwa[eq])
 rw[eq] at lim
 clear*-up lim wc ls
 omega
theorem zlv (x:L) {a b:E}
 (an:a≠0) (bn:b≠0) (nz':rationalDerivative (a+b)≠0):
 min (atX x a-atX x a%2) (atX x b-atX x b%2)<=atX x (rationalDerivative (a+b)):=by
 rw[ufR] at nz' ⊢
 unfold atX
 rw[map_add]
 apply uhn x (by rw[<-map_add];exact wg3 nz')
 ·by_cases ha:rationalDerivative a=0
  ·left;rw[ha,map_zero]
  exact .inr (zls x an ha)
 ·by_cases hb:rationalDerivative b=0
  ·left;rw[hb,map_zero]
  exact .inr (zls x bn hb)
theorem zlL {a b c:E} (n:a+b+c≠0) (i j k:ℤ)
 (p:a≠0->spatialDegree a <= i) (q:b≠0->spatialDegree b <= j)
 (r:c≠0->spatialDegree c <= k):
 spatialDegree (a+b+c) <= i\/spatialDegree (a+b+c) <= j\/spatialDegree (a+b+c) <= k:=by
 have ha (u v:E) (hu:u≠0->spatialDegree u<=max (max i j) k) (hv:v≠0->spatialDegree v<=max (max i j) k)
   (hn:u+v≠0):spatialDegree (u+v)<=max (max i j) k:=by
  by_cases u0:u=0
  ·rw[u0,zero_add] at hn ⊢;exact hv hn
  by_cases v0:v=0
  ·rw[v0,add_zero] at hn ⊢;exact hu hn
  exact (ukm hn).trans (max_le (hu u0) (hv v0))
 have e:=ha (a+b) c (ha a b (fun h=>(p h).trans ((le_max_left _ j).trans (le_max_left _ k)))
   (fun h=>(q h).trans ((le_max_right i _).trans (le_max_left _ k)))) (fun h=>(r h).trans (le_max_right _ _)) n
 omega
theorem zlM (d:Data) {b hh ww:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
 (bn:b≠0) (he:hh^2=d.Q*d.o+d.o^2*ww^2) (wf:rationalDerivative ww=0) (dn:rationalDerivative hh≠0):
 4*spatialDegree (rationalDerivative hh)<=spatialDegree b+2*spatialDegree d.o\/
 4*spatialDegree (rationalDerivative hh)<=8+4*spatialDegree d.o:=by
 obtain ⟨low,high,lp,ls,_,de⟩:=uA9n
 have ln:planeMap low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let f:=hh+d.o*ww+d.o*(planeMap high)^2
 have eq:rationalDerivative f=rationalDerivative hh:=by
  unfold f;rw[ufR,ufR,ugO,ugO,d.od,wf,uhJ];simp
 have fn:f≠0:=fun e=>dn (by rw[<-eq,e,umm])
 have e:f^4=d.lam*b*d.o^2+planeMap low*d.o^4:=by
  unfold f
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,add_pow_char hh (d.o*ww) 2,he,mul_pow,mul_pow,
   add_assoc (d.Q*d.o) (d.o^2*ww^2),CharTwo.add_self_eq_zero,add_zero,
   add_pow_char _ _ 2,mul_pow,mul_pow,bg,de,map_add,map_pow]
  linear_combination (planeMap high)^8*d.o^4*CharTwo.two_eq_zero (R:=E)
 have up:=ukm (e ▸ pow_ne_zero 4 fn)
 rw[<-e,udA fn,uc8 (mul_ne_zero d.ln bn) (pow_ne_zero _ d.onz),uc8 d.ln bn,udA d.onz,
  uc8 ln (pow_ne_zero _ d.onz),udA d.onz,spatialDegree_algebraMap,d.ld] at up
 have lim:=ujh f (by rwa[eq])
 rw[eq] at lim
 clear*-up lim ls
 omega
end Data
def K5I (a o p v r t u l i b z j cost:ℤ):Prop:=
 let w:=a+v+4*l-4*j-z
 let q:= -a+o-2*p+2*v-4*i+16*l+2*j+(2*a+6*p-(o+2*r+v))+z
 let g:=a+2*v-4*i+10*l-8*j+z
 let h:=a+p+r-i+5*l-2*j-z
 (0<=4*(w+2*t-u)+cost\/0<=w+2*t-u+2)\/
 (0<=2*q+b+2*o-4*(a+r)\/0<=q+4+2*o-2*(a+r)\/
  0<=q+2*(a+3*p-o-r-v-p-a-r)\/0<=q+2*(o+2*v-a-3*p))\/
 0<=g+2*p-o-2*r-v\/
 (0<=4*h+cost-4*(r-t)\/0<=4*h+16-4*(r-t))\/
 0<=17*a+19*v+10*r-38*i+100*l-76*j-31*z
namespace Data
theorem zlE (d:Data) (D:ubN) (ad:d.a=planeMap (D.gj 2))
 (cap:∀i,D.k i<=3) {y:E} (yn:y≠0)
 (h:∀x:L,0<=atX x d.a+atX x d.V+4*ucY D x-4*uk3 D x-(atX x d.a%2)+atX x y):0<=spatialDegree d.a+spatialDegree d.V+4*((D.n0:ℤ)+D.n1)-4*(D.n3:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ)+spatialDegree y:=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.V)∪(support (ext y))))))
 have oi:=urE D q Finset.subset_union_left
 have sj:=u8w D cap q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inl hx)))
 have ol:=umP D q
 rw[Nat.cast_add] at ol
 have cover:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inl hx))))
 have odd:(∑x∈q,ord x (ext d.a)%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[ad,unq jK (D.gj 2) D.ucc q cover,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw[ucj];omega
 have sa:=ujZ _ d.an q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inl hx)))))
 have sv:=ujZ _ d.vn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inl hx))))))
 have sy:=ujZ _ yn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr hx))))))
 have ch:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,atX,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,oi,sj,odd,sa,sv,sy] at ch
 linarith only[ch,ol]
theorem zlF (d:Data) (D:ubN) (ad:d.a=planeMap (D.gj 2))
 (cap:∀i,D.k i<=3) (hn:d.aux≠0) {y:E} (yn:y≠0)
 (h:∀x:L,0<= -atX x d.a+atX x d.o-2*atX x d.P+2*atX x d.V-4*uem D x+16*ucY D x+2*uk3 D x+atX x d.aux+(atX x d.a%2)+2*atX x y):0<= -spatialDegree d.a+spatialDegree d.o-2*spatialDegree d.P+2*spatialDegree d.V-4*(D.n1:ℤ)+16*((D.n0:ℤ)+D.n1)+2*(D.n3:ℤ)+spatialDegree d.aux+((uby.denominator (D.gj 2)).natDegree:ℤ)+2*spatialDegree y:=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.o)∪(support (ext d.P)∪(support (ext d.V)∪(support (ext d.aux)∪(support (ext y)))))))))
 have oi:=urE D q Finset.subset_union_left
 have sj:=u8w D cap q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inl hx)))
 have ol:=umP D q
 rw[Nat.cast_add] at ol
 have cover:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inl hx))))
 have odd:(∑x∈q,ord x (ext d.a)%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[ad,unq jK (D.gj 2) D.ucc q cover,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw[ucj];omega
 have sa:=ujZ _ d.an q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inl hx)))))
 have so:=ujZ _ d.onz q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inl hx))))))
 have sp:=ujZ _ d.pn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
 have sv:=ujZ _ d.vn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr (.inr (.inl hx))))))))
 have sh:=ujZ _ hn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))))
 have sy:=ujZ _ yn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hx)))))))))
 have ch:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,atX,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,oi,sj,odd,sa,so,sp,sv,sh,sy] at ch
 linarith only[ch,ol]
theorem zlG (d:Data) (D:ubN) (ad:d.a=planeMap (D.gj 2))
 (cap:∀i,D.k i<=3) {y:E} (yn:y≠0)
 (h:∀x:L,0<=atX x d.a+2*atX x d.V-4*uem D x+10*ucY D x-8*uk3 D x+(atX x d.a%2)+2*atX x y):0<=spatialDegree d.a+2*spatialDegree d.V-4*(D.n1:ℤ)+10*((D.n0:ℤ)+D.n1)-8*(D.n3:ℤ)+((uby.denominator (D.gj 2)).natDegree:ℤ)+2*spatialDegree y:=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.V)∪(support (ext y))))))
 have oi:=urE D q Finset.subset_union_left
 have sj:=u8w D cap q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inl hx)))
 have ol:=umP D q
 rw[Nat.cast_add] at ol
 have cover:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inl hx))))
 have odd:(∑x∈q,ord x (ext d.a)%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[ad,unq jK (D.gj 2) D.ucc q cover,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw[ucj];omega
 have sa:=ujZ _ d.an q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inl hx)))))
 have sv:=ujZ _ d.vn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inl hx))))))
 have sy:=ujZ _ yn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr hx))))))
 have ch:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,atX,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,oi,sj,odd,sa,sv,sy] at ch
 linarith only[ch,ol]
theorem zlH (d:Data) (D:ubN) (ad:d.a=planeMap (D.gj 2))
 (cap:∀i,D.k i<=3) {y:E} (yn:y≠0)
 (h:∀x:L,0<=atX x d.a+atX x d.P+atX x d.R-uem D x+5*ucY D x-2*uk3 D x-(atX x d.a%2)+2*atX x y):0<=spatialDegree d.a+spatialDegree d.P+spatialDegree d.R-(D.n1:ℤ)+5*((D.n0:ℤ)+D.n1)-2*(D.n3:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ)+2*spatialDegree y:=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.P)∪(support (ext d.R)∪(support (ext y)))))))
 have oi:=urE D q Finset.subset_union_left
 have sj:=u8w D cap q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inl hx)))
 have ol:=umP D q
 rw[Nat.cast_add] at ol
 have cover:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inl hx))))
 have odd:(∑x∈q,ord x (ext d.a)%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[ad,unq jK (D.gj 2) D.ucc q cover,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw[ucj];omega
 have sa:=ujZ _ d.an q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inl hx)))))
 have sp:=ujZ _ d.pn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inl hx))))))
 have sr:=ujZ _ d.rn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
 have sy:=ujZ _ yn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr (.inr hx)))))))
 have ch:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,atX,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,oi,sj,odd,sa,sp,sr,sy] at ch
 linarith only[ch,ol]
theorem zlI (d:Data) (D:ubN) (ad:d.a=planeMap (D.gj 2))
 (cap:∀i,D.k i<=3)
 (h:∀x:L,0<=17*atX x d.a+19*atX x d.V+10*atX x d.R-38*uem D x+100*ucY D x-76*uk3 D x-31*(atX x d.a%2)):0<=17*spatialDegree d.a+19*spatialDegree d.V+10*spatialDegree d.R-38*(D.n1:ℤ)+100*((D.n0:ℤ)+D.n1)-76*(D.n3:ℤ)-31*((uby.denominator (D.gj 2)).natDegree:ℤ):=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.R)∪(support (ext d.V))))))
 have oi:=urE D q Finset.subset_union_left
 have sj:=u8w D cap q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inl hx)))
 have ol:=umP D q
 rw[Nat.cast_add] at ol
 have cover:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inl hx))))
 have odd:(∑x∈q,ord x (ext d.a)%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[ad,unq jK (D.gj 2) D.ucc q cover,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw[ucj];omega
 have sa:=ujZ _ d.an q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inl hx)))))
 have sr:=ujZ _ d.rn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inl hx))))))
 have sv:=ujZ _ d.vn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr hx))))))
 have ch:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,atX,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,oi,sj,odd,sa,sr,sv] at ch
 linarith only[ch,ol]
theorem zlJ (d:Data) (D:ubN) (ad:d.a=planeMap (D.gj 2))
 (cap:∀i,D.k i<=3)
 (h:∀x:L,0<=atX x d.a+atX x d.o+atX x d.P+2*atX x d.R-8*uem D x+8*ucY D x-8*uk3 D x-4*(atX x d.a%2)):0<=spatialDegree d.a+spatialDegree d.o+spatialDegree d.P+2*spatialDegree d.R-8*(D.n1:ℤ)+8*((D.n0:ℤ)+D.n1)-8*(D.n3:ℤ)-4*((uby.denominator (D.gj 2)).natDegree:ℤ):=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.o)∪(support (ext d.P)∪(support (ext d.R)))))))
 have oi:=urE D q Finset.subset_union_left
 have sj:=u8w D cap q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inl hx)))
 have ol:=umP D q
 rw[Nat.cast_add] at ol
 have cover:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inl hx))))
 have odd:(∑x∈q,ord x (ext d.a)%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[ad,unq jK (D.gj 2) D.ucc q cover,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw[ucj];omega
 have sa:=ujZ _ d.an q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inl hx)))))
 have so:=ujZ _ d.onz q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inl hx))))))
 have sp:=ujZ _ d.pn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
 have sr:=ujZ _ d.rn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr (.inr hx)))))))
 have ch:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,atX,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,oi,sj,odd,sa,so,sp,sr] at ch
 linarith only[ch,ol]
theorem Vkq (d:Data) (D:ubN) (ad:d.a=planeMap (D.gj 2))
 (sites:∀x:L,Site d x (uem D x) (ucY D x))
 (cap:∀i,D.k i<=3)
 (credits:∀x:L,uk3 D x=0\/uk3 D x=1/\
  4-3*ucY D x<=atX x d.k/\4-3*ucY D x<=atX x d.P/\
  4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
 (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam)
 {y₀:E} (z:rationalDerivative d.root=0) (yn:y₀≠0) (ys:d.root*d.o=y₀^2)
 (zh:rationalDerivative y₀=0):0<=spatialDegree d.a+spatialDegree d.o+spatialDegree d.P+2*spatialDegree d.R-8*(D.n1:ℤ)+8*((D.n0:ℤ)+D.n1)-8*(D.n3:ℤ)-4*((uby.denominator (D.gj 2)).natDegree:ℤ):=by
 apply zlJ d D ad cap
 intro x
 have s:=sites x
 have cr:=credits x
 let l:=ucY D x
 let i:=uem D x
 let j:=uk3 D x
 have f:=wkn d x
 obtain ⟨rel,rt,_⟩:=d.VJI x s dn nn gl
 have rz:=wgE x d.nzroot z
 change atX x d.root%2=0 at rz
 rw[rt] at rz
 have yv:=congrArg (atX x) ys
 rw[zln x d.nzroot d.onz,zlp x yn,rt] at yv
 have yy:=wgE x yn zh
 change atX x y₀%2=0 at yy
 have yz:((2*atX x d.a+3*atX x d.R+atX x d.P-atX x d.V+atX x d.o)/2)%2=0:=by clear*-yv yy;omega
 exact zlC (a:=atX x d.a) (q:=atX x d.Q) (o:=atX x d.o) (k:=atX x d.k) (p:=atX x d.P) (v:=atX x d.V) (r:=atX x d.R) (i:=i) (l:=l) (j:=j) s.lo s.sub s.ev s.one s.ho s.hk s.fj s.v0 s.hv s.ha s.hq s.keep71 s.ek s.ht s.reg cr (wgE x d.onz d.od) (f.uord.2.1) (f.uord.2.2) (f.keyord.2.2) rel rz yz
set_option maxHeartbeats 12000000
theorem Vpx (d:Data) (D:ubN) (ad:d.a=planeMap (D.gj 2))
 (sites:∀x:L,Site d x (uem D x) (ucY D x))
 (cap:∀i,D.k i<=3)
 (credits:∀x:L,uk3 D x=0\/uk3 D x=1/\
   4-3*ucY D x<=atX x d.k/\4-3*ucY D x<=atX x d.P/\
   4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
 {b g:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2) (bn:b≠0) (gl:g^2=d.lam)
 (kd:rationalDerivative d.k=0) (vd:rationalDerivative d.V=0) (qd:rationalDerivative d.Q=0)
 {cost:ℤ} (wn:(d.R/d.T)^4+planeMap Ndom≠0) (wc:spatialDegree ((d.R/d.T)^4+planeMap Ndom)<=cost)
 (dn:d.den≠0) (hn:d.aux≠0)
 (top:spatialDegree d.aux+(spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V)<=
  2*spatialDegree d.a+6*spatialDegree d.P):
 K5I (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.P) (spatialDegree d.V)
   (spatialDegree d.R) (spatialDegree d.T) (spatialDegree d.u) (D.n0+D.n1) D.n1
    (spatialDegree b) (uby.denominator (D.gj 2)).natDegree D.n3 cost:=by
 unfold K5I
 dsimp only
 obtain ⟨io,hi⟩:=(uh9 d.o).mp d.od
 obtain ⟨uv,hv⟩:=(uh9 d.V).mp vd
 obtain ⟨gg,hg⟩:=(uh9 (d.k*d.V)).mp (by rw[ugO,kd,vd,zero_mul,mul_zero,add_zero])
 have de:rationalDerivative d.den=0:=by
  unfold den
  rw[ufR,uhJ,ugO,ugO,d.od,uhJ,vd];ring
 have ae:rationalDerivative d.aux=0:=by
  have dl:rationalDerivative d.lam=0:=by rw[<-gl,uhJ]
  unfold aux
  simp only[ufR,ugO,uhJ,dl,kd,de,zero_mul,mul_zero,add_zero]
 obtain ⟨ss,hs⟩:=(uh9 (d.aux*d.V)).mp (by rw[ugO,ae,vd,zero_mul,mul_zero,add_zero])
 let aa:=g*d.a
 have aj:aa^2=d.lam*d.a^2:=by unfold aa;rw[mul_pow,gl]
 have ab:=hi.symm
 have ai:=hv.symm
 have al:=hg.symm
 have ak:=hs.symm
 have aan:aa≠0:=by intro h;apply (mul_ne_zero d.ln (pow_ne_zero 2 d.an));rw[<-aj,h,zero_pow (by decide)]
 have ion:io≠0:=by intro h;apply d.onz;rw[<-ab,h,zero_pow (by decide)]
 have uvn:uv≠0:=by intro h;apply d.vn;rw[<-ai,h,zero_pow (by decide)]
 have ggn:gg≠0:=by intro h;apply (mul_ne_zero d.kn d.vn);rw[<-al,h,zero_pow (by decide)]
 have ssn:ss≠0:=by intro h;apply (mul_ne_zero hn d.vn);rw[<-ak,h,zero_pow (by decide)]
 let hh:E:=((gg*io)/d.P)
 have aq:hh≠0:=(div_ne_zero (mul_ne_zero ggn ion) d.pn)
 let ww:E:=(d.R/d.T)
 have wwn:ww≠0:=(div_ne_zero d.rn d.tn)
 let zz:E:=((d.R*d.P)/d.V)
 have zzn:zz≠0:=(div_ne_zero (mul_ne_zero d.rn d.pn) d.vn)
 let dd:E:=(((io*d.V)*d.P)/ss)
 have ddn:dd≠0:=(div_ne_zero (mul_ne_zero (mul_ne_zero ion d.vn) d.pn) ssn)
 let bb:E:=((d.P^2)/(io*(uv^3)))
 have bbn:bb≠0:=(div_ne_zero (pow_ne_zero 2 d.pn) (mul_ne_zero ion (pow_ne_zero 3 uvn)))
 let xx:E:=((aa*(d.P^4))/((ss*io)*d.V))
 have xxn:xx≠0:=(div_ne_zero (mul_ne_zero aan (pow_ne_zero 4 d.pn)) (mul_ne_zero (mul_ne_zero ssn ion) d.vn))
 let mm:E:=(((aa^2)*(d.P^2))/(d.o*d.V))
 have mmn:mm≠0:=(div_ne_zero (mul_ne_zero (pow_ne_zero 2 aan) (pow_ne_zero 2 d.pn)) (mul_ne_zero d.onz d.vn))
 let rr:E:=((aa*d.V)/d.P)
 have rrn:rr≠0:=(div_ne_zero (mul_ne_zero aan d.vn) d.pn)
 have av:hh^2=d.o*d.u/d.T^2:=by
  unfold hh
  rw[div_pow,mul_pow,al,ab]
  have kn:=d.kn;have tn:=d.tn
  unfold V P
  field_simp <;>ring
 have w2:hh^2=d.Q*d.o+d.o^2*ww^2:=by
  rw[av,d.rel]
  unfold ww
  have tn:=d.tn
  field_simp <;>ring
 have zform:zz=ww*(d.T^2/d.u):=by
  unfold zz ww P V
  have kn:=d.kn;have tn:=d.tn;have un:=d.un
  field_simp
  <;>ring
 have root:(d.P+io*d.R*uv)^2=d.den:=by
  rw[add_pow_char _ _ 2,mul_pow,mul_pow,ab,ai];rfl
 have sroot:ss=gg*d.o*d.V+aa*d.P*(d.P+io*d.R*uv)*uv:=by
  apply sqeq
  rw[ak,add_pow_char _ _ 2,mul_pow,mul_pow,al,mul_pow,mul_pow,mul_pow,aj,root,ai]
  unfold aux
  linear_combination (d.k*d.o^2*d.V^3+d.lam*d.a^2*d.P^2*d.den*d.V)*CharTwo.two_eq_zero (R:=E)
 have nroot:ss*(d.P+io*d.R*uv)=uv*(d.o*d.V^2+aa*d.P^3):=by
  apply sqeq
  rw[mul_pow,ak,root,mul_pow,ai,add_pow_char _ _ 2,mul_pow,mul_pow,aj]
  rw[show d.o^2*(d.V^2)^2+d.lam*d.a^2*(d.P^3)^2=d.aux*d.den by rw[<-d.cancel];unfold num;ring]
  linear_combination d.aux*d.den*d.V*CharTwo.two_eq_zero (R:=E)
 have pn:=d.pn;have vn:=d.vn;have on:=d.onz
 have zsum:zz+bb=xx+dd:=by
  calc
   zz+bb=d.P*(d.P+io*d.R*uv)/(io*uv*d.V):=by
    unfold zz bb
    rw[<-ai]
    field_simp <;>ring
   _=d.P*(ss*(d.P+io*d.R*uv))/(ss*io*uv*d.V):=by field_simp <;>ring
   _=xx+dd:=by
    rw[nroot]
    unfold xx dd
    rw[<-ab]
    field_simp <;>ring
 have zident:zz=xx+dd+bb:=by rw[<-zsum,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have am:hh=1/dd+mm*dd+rr*dd:=by
  have he:1/dd=hh+rr*(zz+bb):=by
   calc
    1/dd=ss/(io*d.V*d.P):=by unfold dd;field_simp
    _=hh+rr*(zz+bb):=by
     rw[sroot]
     unfold hh rr zz bb
     rw[<-ab,<-ai]
     field_simp <;>ring
  have mxe:rr*xx=mm*dd:=by
   unfold rr xx mm dd
   rw[<-ab]
   field_simp <;>ring
  rw[he,zsum,mul_add,mxe]
  linear_combination (- (mm*dd+rr*dd))*CharTwo.two_eq_zero (R:=E)
 have mf:rationalDerivative mm=0:=by
  unfold mm
  rw[uv7 _ _ (mul_ne_zero d.onz d.vn),ugO,uhJ,uhJ,ugO,d.od,vd];ring
 have daa:=congrArg (spatialDegree) aj
 rw[udA aan 2,uc8 d.ln (pow_ne_zero 2 d.an),udA d.an 2,d.ld] at daa
 have dio:=congrArg (spatialDegree) ab
 rw[udA ion 2] at dio
 have duv:=congrArg (spatialDegree) ai
 rw[udA uvn 2] at duv
 have dgg:=congrArg (spatialDegree) al
 rw[udA ggn 2,uc8 d.kn d.vn] at dgg
 have dss:=congrArg (spatialDegree) ak
 rw[udA ssn 2,uc8 hn d.vn] at dss
 have dhh:=(ufz (mul_ne_zero ggn ion) d.pn)
 rw[uc8 ggn ion] at dhh
 rw[<-show hh=((gg*io)/d.P) from rfl] at dhh
 have dww:=(ufz d.rn d.tn)
 rw[<-show ww=(d.R/d.T) from rfl] at dww
 have dzz:=(ufz (mul_ne_zero d.rn d.pn) d.vn)
 rw[uc8 d.rn d.pn] at dzz
 rw[<-show zz=((d.R*d.P)/d.V) from rfl] at dzz
 have ddd:=(ufz (mul_ne_zero (mul_ne_zero ion d.vn) d.pn) ssn)
 rw[uc8 (mul_ne_zero ion d.vn) d.pn,uc8 ion d.vn] at ddd
 rw[<-show dd=(((io*d.V)*d.P)/ss) from rfl] at ddd
 have dbb:=(ufz (pow_ne_zero 2 d.pn) (mul_ne_zero ion (pow_ne_zero 3 uvn)))
 rw[uc8 ion (pow_ne_zero 3 uvn),udA uvn 3,udA d.pn 2] at dbb
 rw[<-show bb=((d.P^2)/(io*(uv^3))) from rfl] at dbb
 have dxx:=(ufz (mul_ne_zero aan (pow_ne_zero 4 d.pn)) (mul_ne_zero (mul_ne_zero ssn ion) d.vn))
 rw[uc8 aan (pow_ne_zero 4 d.pn),udA d.pn 4,uc8 (mul_ne_zero ssn ion) d.vn,uc8 ssn ion] at dxx
 rw[<-show xx=((aa*(d.P^4))/((ss*io)*d.V)) from rfl] at dxx
 have dmm:=(ufz (mul_ne_zero (pow_ne_zero 2 aan) (pow_ne_zero 2 d.pn)) (mul_ne_zero d.onz d.vn))
 rw[uc8 (pow_ne_zero 2 aan) (pow_ne_zero 2 d.pn),udA aan 2,udA d.pn 2,uc8 d.onz d.vn] at dmm
 rw[<-show mm=(((aa^2)*(d.P^2))/(d.o*d.V)) from rfl] at dmm
 have drr:=(ufz (mul_ne_zero aan d.vn) d.pn)
 rw[uc8 aan d.vn] at drr
 rw[<-show rr=((aa*d.V)/d.P) from rfl] at drr
 norm_num only[Nat.cast_ofNat,zero_add] at daa dio duv dgg dss dhh dww dzz ddd dbb dxx dmm drr
 have ud:rationalDerivative d.u=0:=by
  rw[d.rel,ufR,ugO,ugO,d.od,qd,uhJ,uhJ];ring
 have zn:d.T^2/d.u≠0:=div_ne_zero (pow_ne_zero _ d.tn) d.un
 have dz:rationalDerivative zz=rationalDerivative ww*(d.T^2/d.u):=by
  rw[zform,ugO,uv7 _ _ d.un,uhJ,ud];ring
 by_cases zf:rationalDerivative zz=0
 swap
 ·left
  have wd:rationalDerivative ww≠0:=fun e=>zf (by rw[dz,e,zero_mul])
  have capd:=zlt ww cost wn wc wd
  have ez:=congrArg spatialDegree dz
  rw[uc8 wd zn,ufz (pow_ne_zero _ d.tn) d.un,udA d.tn] at ez
  have ch:=zlE d D ad cap (y:=rationalDerivative zz) zf (by
   intro x
   have s:=sites x
   have cr:=credits x
   let l:=ucY D x
   let i:=uem D x
   let j:=uk3 D x
   have bill:=zlx (a:=atX x d.a) (k:=atX x d.k) (p:=atX x d.P) (v:=atX x d.V) (r:=atX x d.R) (l:=l) (j:=j) s.ev s.ht s.fj cr
   have oz:=zlq x (mul_ne_zero d.rn d.pn) d.vn
   rw[zln x d.rn d.pn] at oz
   change atX x zz=_ at oz
   have der:=zls x zzn zf
   clear*-bill oz der
   omega)
  clear*-ch ez capd
  omega
 right
 have wf:rationalDerivative ww=0:=(mul_eq_zero.mp (dz.symm.trans zf)).resolve_right zn
 by_cases df:rationalDerivative dd=0
 swap
 ·left
  have der:rationalDerivative (1/dd)+rationalDerivative (rr*dd)+rationalDerivative hh=mm*rationalDerivative dd:=by
   have deq:=congrArg rationalDerivative am
   rw[ufR,ufR,ugO mm,mf,zero_mul,zero_add] at deq
   rw[deq]
   linear_combination (rationalDerivative (1/dd)+rationalDerivative (rr*dd))*CharTwo.two_eq_zero (R:=E)
  have ao:spatialDegree (1/dd)= -spatialDegree dd:=by
   rw[ufz one_ne_zero ddn]
   have h:=uc8 (show (1:E)≠0 from one_ne_zero) ddn
   rw[one_mul] at h
   omega
  let m:=max (spatialDegree b+2*spatialDegree d.o) (8+4*spatialDegree d.o)
  have hx:=zlL (der.symm ▸ mul_ne_zero mmn df) (-spatialDegree dd) (spatialDegree rr+spatialDegree dd) (m/4)
    (fun z=>by have q:=ujh _ z;rw[ao] at q;omega)
    (fun z=>by have q:=ujh _ z;rw[uc8 rrn ddn] at q;omega)
    (fun z=>by have q:=zlM d bg bn w2 wf z;unfold m;omega)
  rw[der,uc8 mmn df] at hx
  unfold m at hx
  have ch:=zlF d D ad cap hn (y:=rationalDerivative dd/dd) (div_ne_zero df ddn) (by
   intro x
   have s:=sites x
   have cr:=credits x
   let l:=ucY D x
   let i:=uem D x
   let j:=uk3 D x
   have f:=wkn d x
   have oaa:=congrArg (atX x) aj
   rw[zlp x aan 2,zln x d.ln (pow_ne_zero 2 d.an),zlp x d.an 2,show atX x d.lam=0 from d.lo x] at oaa
   have oio:=congrArg (atX x) ab
   rw[zlp x ion 2] at oio
   have ouv:=congrArg (atX x) ai
   rw[zlp x uvn 2] at ouv
   have ogg:=congrArg (atX x) al
   rw[zlp x ggn 2,zln x d.kn d.vn] at ogg
   have oss:=congrArg (atX x) ak
   rw[zlp x ssn 2,zln x hn d.vn] at oss
   have ohh:=(zlq x (mul_ne_zero ggn ion) d.pn)
   rw[zln x ggn ion] at ohh
   rw[<-show hh=((gg*io)/d.P) from rfl] at ohh
   have oww:=(zlq x d.rn d.tn)
   rw[<-show ww=(d.R/d.T) from rfl] at oww
   have ozz:=(zlq x (mul_ne_zero d.rn d.pn) d.vn)
   rw[zln x d.rn d.pn] at ozz
   rw[<-show zz=((d.R*d.P)/d.V) from rfl] at ozz
   have odd:=(zlq x (mul_ne_zero (mul_ne_zero ion d.vn) d.pn) ssn)
   rw[zln x (mul_ne_zero ion d.vn) d.pn,zln x ion d.vn] at odd
   rw[<-show dd=(((io*d.V)*d.P)/ss) from rfl] at odd
   have obb:=(zlq x (pow_ne_zero 2 d.pn) (mul_ne_zero ion (pow_ne_zero 3 uvn)))
   rw[zln x ion (pow_ne_zero 3 uvn),zlp x uvn 3,zlp x d.pn 2] at obb
   rw[<-show bb=((d.P^2)/(io*(uv^3))) from rfl] at obb
   have oxx:=(zlq x (mul_ne_zero aan (pow_ne_zero 4 d.pn)) (mul_ne_zero (mul_ne_zero ssn ion) d.vn))
   rw[zln x aan (pow_ne_zero 4 d.pn),zlp x d.pn 4,zln x (mul_ne_zero ssn ion) d.vn,zln x ssn ion] at oxx
   rw[<-show xx=((aa*(d.P^4))/((ss*io)*d.V)) from rfl] at oxx
   have orr:=(zlq x (mul_ne_zero aan d.vn) d.pn)
   rw[zln x aan d.vn] at orr
   rw[<-show rr=((aa*d.V)/d.P) from rfl] at orr
   norm_num only[Nat.cast_ofNat,zero_add] at oaa oio ouv ogg oss ohh oww ozz odd obb oxx orr
   have ov:=d.atV x
   have op:=d.atP x
   have ze:(atX x d.R+atX x d.P-atX x d.V)%2=0:=by
    have e:=wgE x zzn zf
    change atX x zz%2=0 at e
    clear*-e ozz;omega
   have fe:=zlD d x dn hn
   have bill:=zly (a:=atX x d.a) (q:=atX x d.Q) (o:=atX x d.o) (k:=atX x d.k) (p:=atX x d.P) (v:=atX x d.V) (r:=atX x d.R) (i:=i) (l:=l) (j:=j) (h:=atX x d.aux) (e:=atX x d.den) s.lo s.sub s.ev s.one s.ek (wgE x d.onz d.od) s.hk s.fj s.hq (by have:=s.ev;clear*-oss this;omega) ze s.ha s.ho s.keep71 s.ht s.hv s.v0 cr (f.uord.1) (f.uord.2.1) (f.uord.2.2) (f.keyord.1) (f.keyord.2.1) (f.keyord.2.2) (fe.denord.1) (fe.denord.2.1) (fe.auxord.1) (fe.auxord.2.2) s.qord
   have hd:=zls x ddn df
   have rel:rationalDerivative (xx+bb)=rationalDerivative dd:=by
    have e:xx+bb=zz+dd:=by rw[zident,add_right_comm xx dd bb,add_assoc (xx+bb),CharTwo.add_self_eq_zero,add_zero]
    rw[e,ufR,zf,zero_add]
   have le:=zlv x xxn bbn (by rwa[rel])
   rw[rel] at le
   rw[zlq x df ddn]
   try dsimp only at bill
   have a1:atX x dd=atX x d.o/2+atX x d.V+atX x d.P-(atX x d.aux+atX x d.V)/2:=by clear*-odd oio oss;omega
   have a2:atX x xx=atX x d.a-(atX x d.aux+atX x d.V+atX x d.o)/2+4*atX x d.P-atX x d.V:=by clear*-oxx oaa oio oss;omega
   have a3:atX x bb=2*atX x d.P-atX x d.o/2-3*(atX x d.V/2):=by clear*-obb oio ouv;omega
   clear*-bill hd le a1 a2 a3
   omega)
  rw[ufz df ddn] at ch
  clear*-ch top hx dmm drr ddd daa dss dio
  omega
 right
 have xb:rationalDerivative xx=rationalDerivative bb:=by
  have e:=congrArg rationalDerivative zident
  rw[ufR,ufR,zf,df,add_zero] at e
  calc
   _=rationalDerivative xx+(rationalDerivative xx+rationalDerivative bb):=by rw[<-e,add_zero]
   _=_:=by rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 by_cases xf:rationalDerivative xx=0
 swap
 ·left
  have up:=ujh bb (by rwa[<-xb])
  rw[<-xb] at up
  have ch:=zlG d D ad cap (y:=rationalDerivative xx/xx) (div_ne_zero xf xxn) (by
   intro x
   have s:=sites x
   have cr:=credits x
   let l:=ucY D x
   let i:=uem D x
   let j:=uk3 D x
   have f:=wkn d x
   have oaa:=congrArg (atX x) aj
   rw[zlp x aan 2,zln x d.ln (pow_ne_zero 2 d.an),zlp x d.an 2,show atX x d.lam=0 from d.lo x] at oaa
   have oio:=congrArg (atX x) ab
   rw[zlp x ion 2] at oio
   have ouv:=congrArg (atX x) ai
   rw[zlp x uvn 2] at ouv
   have ogg:=congrArg (atX x) al
   rw[zlp x ggn 2,zln x d.kn d.vn] at ogg
   have oss:=congrArg (atX x) ak
   rw[zlp x ssn 2,zln x hn d.vn] at oss
   have ohh:=(zlq x (mul_ne_zero ggn ion) d.pn)
   rw[zln x ggn ion] at ohh
   rw[<-show hh=((gg*io)/d.P) from rfl] at ohh
   have oww:=(zlq x d.rn d.tn)
   rw[<-show ww=(d.R/d.T) from rfl] at oww
   have ozz:=(zlq x (mul_ne_zero d.rn d.pn) d.vn)
   rw[zln x d.rn d.pn] at ozz
   rw[<-show zz=((d.R*d.P)/d.V) from rfl] at ozz
   have odd:=(zlq x (mul_ne_zero (mul_ne_zero ion d.vn) d.pn) ssn)
   rw[zln x (mul_ne_zero ion d.vn) d.pn,zln x ion d.vn] at odd
   rw[<-show dd=(((io*d.V)*d.P)/ss) from rfl] at odd
   have obb:=(zlq x (pow_ne_zero 2 d.pn) (mul_ne_zero ion (pow_ne_zero 3 uvn)))
   rw[zln x ion (pow_ne_zero 3 uvn),zlp x uvn 3,zlp x d.pn 2] at obb
   rw[<-show bb=((d.P^2)/(io*(uv^3))) from rfl] at obb
   have oxx:=(zlq x (mul_ne_zero aan (pow_ne_zero 4 d.pn)) (mul_ne_zero (mul_ne_zero ssn ion) d.vn))
   rw[zln x aan (pow_ne_zero 4 d.pn),zlp x d.pn 4,zln x (mul_ne_zero ssn ion) d.vn,zln x ssn ion] at oxx
   rw[<-show xx=((aa*(d.P^4))/((ss*io)*d.V)) from rfl] at oxx
   have orr:=(zlq x (mul_ne_zero aan d.vn) d.pn)
   rw[zln x aan d.vn] at orr
   rw[<-show rr=((aa*d.V)/d.P) from rfl] at orr
   norm_num only[Nat.cast_ofNat,zero_add] at oaa oio ouv ogg oss ohh oww ozz odd obb oxx orr
   have ov:=d.atV x
   have op:=d.atP x
   have ze:(atX x d.R+atX x d.P-atX x d.V)%2=0:=by
    have e:=wgE x zzn zf
    change atX x zz%2=0 at e
    clear*-e ozz;omega
   have ap:(atX x d.o/2+atX x d.V+atX x d.P-(atX x d.aux+atX x d.V)/2)%2=0:=by
    have e:=wgE x ddn df
    change atX x dd%2=0 at e
    clear*-e odd oio oss;omega
   have bill:=zlz (a:=atX x d.a) (q:=atX x d.Q) (o:=atX x d.o) (k:=atX x d.k) (p:=atX x d.P) (v:=atX x d.V) (r:=atX x d.R) (i:=i) (l:=l) (j:=j) (h:=atX x d.aux) s.lo s.sub s.ev s.one s.ek s.hq s.ho s.ha s.keep71 s.hk s.ht s.hv s.fj s.v0 cr (wgE x d.onz d.od) (f.uord.1) (f.uord.2.2) (f.keyord.1) (f.keyord.2.1) (f.keyord.2.2) s.qord ze ap
   have der:=zls x xxn xf
   have ev:=s.ev
   rw[zlq x xf xxn]
   have xp:atX x xx%2=(atX x d.a+(atX x d.aux+atX x d.V+atX x d.o)/2)%2:=by
    clear*-oxx oaa oio oss ev
    omega
   rw[xp] at der
   clear*-bill der
   omega)
  rw[ufz xf xxn] at ch
  clear*-ch top up dxx dbb daa dss dio duv
  omega
 right
 have bf:rationalDerivative bb=0:=xb.symm.trans xf
 have rf:rationalDerivative rr=0:=by
  have e:rr*xx=mm*dd:=by
   unfold rr xx mm dd
   rw[<-ab]
   field_simp <;>ring
  have deq:=congrArg rationalDerivative e
  rw[ugO,ugO,xf,mf,df,mul_zero,add_zero,mul_zero,zero_mul,add_zero] at deq
  exact (mul_eq_zero.mp deq).resolve_right xxn
 have hf:rationalDerivative hh=0:=by
  rw[am,ufR,ufR,ugO,ugO,mf,df,rf]
  have f:rationalDerivative (1:E)=0:=by simpa only [one_pow] using uhJ (1:E)
  rw[uv7 _ _ ddn,f,df];ring
 obtain ⟨yy,ys⟩:=(uh9 ww).mp wf
 have yn:yy≠0:=fun e=>wwn (by rw[ys,e,zero_pow (by decide)])
 have yd:=congrArg spatialDegree ys
 rw[udA yn] at yd
 by_cases yf:rationalDerivative yy=0
 swap
 ·left
  have eq:yy^8=ww^4:=by rw[ys,<-pow_mul]
  have lim:=zlu yy cost (by rwa[eq]) (by rwa[eq]) yf
  have ch:=zlH d D ad cap (y:=rationalDerivative yy/yy) (div_ne_zero yf yn) (by
   intro x
   have s:=sites x
   have cr:=credits x
   let l:=ucY D x
   let i:=uem D x
   let j:=uk3 D x
   have f:=wkn d x
   have oaa:=congrArg (atX x) aj
   rw[zlp x aan 2,zln x d.ln (pow_ne_zero 2 d.an),zlp x d.an 2,show atX x d.lam=0 from d.lo x] at oaa
   have oio:=congrArg (atX x) ab
   rw[zlp x ion 2] at oio
   have ouv:=congrArg (atX x) ai
   rw[zlp x uvn 2] at ouv
   have ogg:=congrArg (atX x) al
   rw[zlp x ggn 2,zln x d.kn d.vn] at ogg
   have oss:=congrArg (atX x) ak
   rw[zlp x ssn 2,zln x hn d.vn] at oss
   have ohh:=(zlq x (mul_ne_zero ggn ion) d.pn)
   rw[zln x ggn ion] at ohh
   rw[<-show hh=((gg*io)/d.P) from rfl] at ohh
   have oww:=(zlq x d.rn d.tn)
   rw[<-show ww=(d.R/d.T) from rfl] at oww
   have ozz:=(zlq x (mul_ne_zero d.rn d.pn) d.vn)
   rw[zln x d.rn d.pn] at ozz
   rw[<-show zz=((d.R*d.P)/d.V) from rfl] at ozz
   have odd:=(zlq x (mul_ne_zero (mul_ne_zero ion d.vn) d.pn) ssn)
   rw[zln x (mul_ne_zero ion d.vn) d.pn,zln x ion d.vn] at odd
   rw[<-show dd=(((io*d.V)*d.P)/ss) from rfl] at odd
   have obb:=(zlq x (pow_ne_zero 2 d.pn) (mul_ne_zero ion (pow_ne_zero 3 uvn)))
   rw[zln x ion (pow_ne_zero 3 uvn),zlp x uvn 3,zlp x d.pn 2] at obb
   rw[<-show bb=((d.P^2)/(io*(uv^3))) from rfl] at obb
   have oxx:=(zlq x (mul_ne_zero aan (pow_ne_zero 4 d.pn)) (mul_ne_zero (mul_ne_zero ssn ion) d.vn))
   rw[zln x aan (pow_ne_zero 4 d.pn),zlp x d.pn 4,zln x (mul_ne_zero ssn ion) d.vn,zln x ssn ion] at oxx
   rw[<-show xx=((aa*(d.P^4))/((ss*io)*d.V)) from rfl] at oxx
   have orr:=(zlq x (mul_ne_zero aan d.vn) d.pn)
   rw[zln x aan d.vn] at orr
   rw[<-show rr=((aa*d.V)/d.P) from rfl] at orr
   norm_num only[Nat.cast_ofNat,zero_add] at oaa oio ouv ogg oss ohh oww ozz odd obb oxx orr
   have ov:=d.atV x
   have op:=d.atP x
   have ze:(atX x d.R+atX x d.P-atX x d.V)%2=0:=by
    have e:=wgE x zzn zf
    change atX x zz%2=0 at e
    clear*-e ozz;omega
   have ol:=wgE x rrn rf
   change atX x rr%2=0 at ol
   have ev:=s.ev
   have ob:=wgE x bbn bf
   have oh:=wgE x aq hf
   change atX x bb%2=0 at ob
   change atX x hh%2=0 at oh
   have kt:(atX x d.k-2*atX x d.P)%4=0:=by clear*-ob oh obb ohh oio ouv ogg ev;omega
   have bill:=zlA (a:=atX x d.a) (q:=atX x d.Q) (o:=atX x d.o) (k:=atX x d.k) (p:=atX x d.P) (v:=atX x d.V) (r:=atX x d.R) (i:=i) (l:=l) (j:=j) s.one s.sub s.lo s.ek s.hk s.v0 s.keep71 s.ha s.hq s.ho s.ev s.ht s.hv s.fj cr (f.uord.2.2) (f.keyord.2.1) (f.keyord.2.2) ze kt
   have oy:=congrArg (atX x) ys
   rw[zlp x yn] at oy
   have der:=zls x yn yf
   rw[zlq x yf yn]
   clear*-bill der oww op oy
   omega)
  rw[ufz yf yn] at ch
  clear*-ch yd dww lim
  omega
 right
 exact zlI d D ad cap (by
  intro x
  have s:=sites x
  have cr:=credits x
  let l:=ucY D x
  let i:=uem D x
  let j:=uk3 D x
  have f:=wkn d x
  have oaa:=congrArg (atX x) aj
  rw[zlp x aan 2,zln x d.ln (pow_ne_zero 2 d.an),zlp x d.an 2,show atX x d.lam=0 from d.lo x] at oaa
  have oio:=congrArg (atX x) ab
  rw[zlp x ion 2] at oio
  have ouv:=congrArg (atX x) ai
  rw[zlp x uvn 2] at ouv
  have ogg:=congrArg (atX x) al
  rw[zlp x ggn 2,zln x d.kn d.vn] at ogg
  have oss:=congrArg (atX x) ak
  rw[zlp x ssn 2,zln x hn d.vn] at oss
  have ohh:=(zlq x (mul_ne_zero ggn ion) d.pn)
  rw[zln x ggn ion] at ohh
  rw[<-show hh=((gg*io)/d.P) from rfl] at ohh
  have oww:=(zlq x d.rn d.tn)
  rw[<-show ww=(d.R/d.T) from rfl] at oww
  have ozz:=(zlq x (mul_ne_zero d.rn d.pn) d.vn)
  rw[zln x d.rn d.pn] at ozz
  rw[<-show zz=((d.R*d.P)/d.V) from rfl] at ozz
  have odd:=(zlq x (mul_ne_zero (mul_ne_zero ion d.vn) d.pn) ssn)
  rw[zln x (mul_ne_zero ion d.vn) d.pn,zln x ion d.vn] at odd
  rw[<-show dd=(((io*d.V)*d.P)/ss) from rfl] at odd
  have obb:=(zlq x (pow_ne_zero 2 d.pn) (mul_ne_zero ion (pow_ne_zero 3 uvn)))
  rw[zln x ion (pow_ne_zero 3 uvn),zlp x uvn 3,zlp x d.pn 2] at obb
  rw[<-show bb=((d.P^2)/(io*(uv^3))) from rfl] at obb
  have oxx:=(zlq x (mul_ne_zero aan (pow_ne_zero 4 d.pn)) (mul_ne_zero (mul_ne_zero ssn ion) d.vn))
  rw[zln x aan (pow_ne_zero 4 d.pn),zlp x d.pn 4,zln x (mul_ne_zero ssn ion) d.vn,zln x ssn ion] at oxx
  rw[<-show xx=((aa*(d.P^4))/((ss*io)*d.V)) from rfl] at oxx
  have orr:=(zlq x (mul_ne_zero aan d.vn) d.pn)
  rw[zln x aan d.vn] at orr
  rw[<-show rr=((aa*d.V)/d.P) from rfl] at orr
  norm_num only[Nat.cast_ofNat,zero_add] at oaa oio ouv ogg oss ohh oww ozz odd obb oxx orr
  have ov:=d.atV x
  have op:=d.atP x
  have ze:(atX x d.R+atX x d.P-atX x d.V)%2=0:=by
   have e:=wgE x zzn zf
   change atX x zz%2=0 at e
   clear*-e ozz;omega
  have ol:=wgE x rrn rf
  change atX x rr%2=0 at ol
  have ev:=s.ev
  have ap:(atX x d.a+atX x d.P)%2=0:=by clear*-ol orr oaa ev;omega
  have oy:=congrArg (atX x) ys
  rw[zlp x yn] at oy
  have ye:=wgE x yn yf
  change atX x yy%2=0 at ye
  have w4:(atX x d.k+atX x d.R-atX x d.P)%4=0:=by clear*-ye oy oww op;omega
  have bill:=zlB (a:=atX x d.a) (q:=atX x d.Q) (o:=atX x d.o) (k:=atX x d.k) (p:=atX x d.P) (v:=atX x d.V) (r:=atX x d.R) (i:=i) (l:=l) (j:=j) s.lo s.sub s.one s.hq s.hk s.hv s.keep71 s.ha s.ho s.ek s.ev s.ht s.fj s.v0 s.reg cr (f.uord.1) (f.keyord.1) (f.keyord.2.1) s.qord s.neg ap w4
  exact bill)
end Data
def Bound (a o k u r t l i b z j cost:ℤ):Prop:=
 let p:=k+t
 let v:=k+u
 let dd:=o+2*r+v
 let x:=2*o+4*v
 let y:=2*a+6*p
 dd<=2*p\/
  (dd<=x+v-2*i+16*l-16*j\/
   (dd<=y+v-2*i+16*l-16*j/\x<=y/\K5I a o p v r t u l i b z j cost))\/
  (x=y/\z+4*j<=p+4*l/\
   (((3*i-2*(a-i)-2*(p+3*l)-2*(2*v+8*l+a-i)-6*(l-i)<=r/\
      0<=a+o+p+2*r-8*i+8*l-8*j-4*z)\/
    8*(a+p-v+r-l+j)-4*o<=
       max (max (b+2*o) (15+4*o)) (2*(a+v-p)))\/
    4*(p+r+i-v-l)<=
     max (max (b+2*o) (7+4*o)) (2*(a+v-p))))
namespace Data
variable (d:Data)
theorem uCMF (D:ubN) (ad:d.a=planeMap (D.gj 2))
   (sites:∀x:L,Site d x (uem D x) (ucY D x))
   (cap:∀i,D.k i<=3)
   (credits:∀x:L,uk3 D x=0\/uk3 D x=1/\
     4-3*ucY D x<=atX x d.k/\4-3*ucY D x<=atX x d.P/\
     4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
   {b g:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
   (bn:b≠0) (gl:g^2=d.lam)
   (kd:rationalDerivative d.k=0) (vd:rationalDerivative d.V=0) (qd:rationalDerivative d.Q=0)
 {cost:ℤ} (wn:(d.R/d.T)^4+planeMap Ndom≠0) (wc:spatialDegree ((d.R/d.T)^4+planeMap Ndom)<=cost):
   Bound (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k) (spatialDegree d.u)
    (spatialDegree d.R) (spatialDegree d.T) (D.n0+D.n1) D.n1 (spatialDegree b) (uby.denominator (D.gj 2)).natDegree D.n3 cost:=by
 obtain ⟨y₀,half⟩:∃y₀:E,rationalDerivative d.root=0->d.root*d.o=y₀^2:=by
  by_cases z:rationalDerivative d.root=0
  ·obtain ⟨y₀,hy⟩:=(uh9 (d.root*d.o)).mp (by
    rw[ugO,z,d.od,zero_mul,mul_zero,add_zero])
   exact ⟨y₀,fun _=>hy⟩
  exact ⟨0,fun h=>False.elim (z h)⟩
 let s:=ui8 D∪(support (ext d.a)∪(support (ext d.P)∪(support (ext d.V)∪
   (support (ext d.R)∪(support (ext d.aux)∪(support (ext (rationalDerivative d.root))∪(((D.gj 2).map jK).roots.toFinset∪(uqV D∪support (ext (rationalDerivative y₀))))))))))
 have oi:=urE D s Finset.subset_union_left
 have ol:=umP D s
 rw[Nat.cast_add] at ol
 have sa:=ujZ _ d.an s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inl h))
 have sp:=ujZ _ d.pn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inl h)))
 have sv:=ujZ _ d.vn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inl h))))
 have dp:spatialDegree d.P=spatialDegree d.k+spatialDegree d.T:=uc8 d.kn d.tn
 have dv:spatialDegree d.V=spatialDegree d.k+spatialDegree d.u:=uc8 d.kn d.un
 unfold Bound
 dsimp only
 rw[<-dp,<-dv]
 by_cases h:spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V<=2*spatialDegree d.P
 ·exact .inl h
 right
 obtain ⟨dn,hd⟩:=d.dbig (lt_of_not_ge h)
 have sj:=u8w D cap s (by
  intro x hx
  simp only[s,Finset.mem_union]
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))))
 by_cases nn:d.num=0
 ·right
  refine ⟨d.nlim nn,?_,?_⟩
  ·have cover:((D.gj 2).map jK).roots.toFinset ⊆ s:=by
    intro x hx
    simp only [s,Finset.mem_union]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
   have odd:(∑ x∈s,ord x (ext d.a)%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
    rw[ad,unq jK (D.gj 2) D.ucc s cover,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw[ucj];omega
   have ch:=Finset.sum_le_sum (s:=s) (fun x _=>d.uD2D x (sites x) dn nn gl _ (credits x))
   simp only[atX,Finset.sum_add_distrib,<-Finset.mul_sum,sp,odd,sj] at ch
   linarith only[ch,ol]
  have sr:=ujZ _ d.rn s
   (by intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inl hx)))))
  by_cases z:rationalDerivative d.root=0
  ·left
   have ys:=half z
   have yn:y₀≠0:=fun e=>mul_ne_zero d.nzroot d.onz (by rw[ys,e,zero_pow (by decide)])
   by_cases zh:rationalDerivative y₀=0
   ·left
    refine ⟨?_,d.Vkq D ad sites cap credits dn nn gl z yn ys zh⟩
    have ch:=Finset.sum_le_sum (s:=s) (fun x _=>(d.uDIJ x (sites x) dn nn gl z yn ys).1 (wgE x yn zh))
    simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,sp,sa,oi,sr,sv] at ch
    linarith only[ch,ol]
   right
   have sd:=ujZ _ zh s (by
    intro x hx
    simp only[s,Finset.mem_union]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hx)))))))))
   have ch:=Finset.sum_le_sum (s:=s) (fun x _=>((d.uCNN x (sites x) dn nn gl _ (credits x) z yn ys).trans
     (show atX x y₀-atX x y₀%2<=atX x (rationalDerivative y₀) from by
       unfold atX
       rw[<-uh8]
       apply ugV x (wg3 yn)
       rw[uh8]
       exact wg3 zh)))
   simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,sp,sa,oi,sv,sd,sr,sj] at ch
   apply le_trans _ (d.uCNR bg bn dn nn gl ys zh)
   linarith only[ch,ol]
  right
  have sd:=ujZ _ z s
   (by intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
  have ch:=Finset.sum_le_sum (s:=s) (fun x _=>d.uBlB x (sites x) dn nn gl z)
  simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,sp,sa,oi,sv,sd,sr,sj] at ch
  apply le_trans _ (d.uBlL bg bn dn nn gl z)
  linarith only[ch,ol]
 left
 have hn:d.aux≠0:=fun e=>nn (by rw[d.cancel,e,zero_mul])
 have sh:=ujZ _ hn s
  (by intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inl hx))))))
 have ch:=Finset.sum_le_sum (s:=s) (fun x _=>d.bound x (sites x) dn hn _ (credits x))
 simp only[atX,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,sa,oi,sv,sh,sj] at ch
 have top:=d.nup nn
 rw[d.cancel,uc8 hn dn,hd] at top
 rcases le_total (2*spatialDegree d.a+6*spatialDegree d.P) (2*spatialDegree d.o+4*spatialDegree d.V) with cmp|cmp
 ·rw[max_eq_left cmp] at top
  left
  linarith only[ch,ol,top]
 rw[max_eq_right cmp] at top
 right
 refine ⟨?_,cmp,d.Vpx D ad sites cap credits bg bn gl kd vd qd wn wc dn hn top⟩
 linarith only[ch,ol,top]
end Data
def zWP (a o p v r l i j t:ℤ):Prop:=
 let zz75:=2*a+4*p-2*r+8*l+4*(p+3*l)+4*(l-i)-24*j+(v+4*l-4*j)
 let gg75:=o+2*r+v-2*p
 0<gg75/\o+2*v<a+3*p/\zz75<2*r+2*a-t/\zz75<gg75/\2*(a+p)+5*v+28*l-4*i-20*j<gg75
set_option maxHeartbeats 4500000
open Data
private theorem jCg (i l p h a v k r o c j:ℤ)
 (il:i<=l) (lo:l=0\/l=1) (ii:i=0\/i=1) (jj:j=0\/j=1)
 (hp:4*j-3*l<=p) (kv:v%2=0) (ev:o%2=0) (rp:(r+p)%2=0)
 (hh:2*h=2*c+o-2*p) (co:i-8*l+8*j<=c)
 (ov:0<=o) (keep:a<=2*o+2) (hv:i+8*j<=2*v+8*l+a)
 (fv:4*j-4*l<=v+max 0 (-(a+2*r)))
 (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
 (kr:2*max 0 (-(a+2*r))<=k+4)
 (q:ℤ) (qn:0<=q) (ke:k%2=0) (kl:-2*l<=k)
 (key:min k (q+v-k)<=2*a+4*r) (rel:min (v-k) (o+2*r)<=q+2*(p-k))
 (rk:min (v-k) (2*(p-k))<=o+2*r)
 (det:min (k+2*o+3*v) (min (2*a+4*p+v) (2*a+2*p+o+2*r+2*v))<=2*c):
 -8*l-4*(p+3*l)-4*(l-i)+24*j-(v+4*l-4*j)<=2*(h-h%2):=by
 by_cases e:v+4*l-4*j>=0
 ·clear*-hh co ov hp il e;omega
 have fa:4*j-4*l-v<=-(a+2*r):=by clear*-e fv;omega
 have om:4*j-4*l-v<=o:=by clear*-hv ii ev kv keep;omega
 by_contra neg
 have cuts:p=4*j-3*l/\i=l/\c=i-8*l+8*j/\o=4*j-4*l-v/\o%4=2:=by
  clear*-neg om ev kv hh co hp il;omega
 obtain ⟨pe,ie,ce,oe,oe2⟩:=cuts
 have aa:2*o+i<=a:=by omega
 have rf:a+2*r+o<=0:=by omega
 have r2:2*(-(a+2*r))<=a+2*l:=by clear*-fj;omega
 have hk:2*o<=k+4:=by clear*-kr rf;omega
 have rn:2*a+4*r<k:=by clear*-kl rf oe2 ov lo;omega
 have hq:q+v-k<=2*a+4*r:=by clear*-key rn;omega
 have de:o=2\/6<=o:=by clear*-oe2 ov;omega
 clear neg ev kv hp hh co fv fj
 rcases lo with ll|ll
 ·have eq:a=2*o+2:=by clear*-aa keep rp ll pe oe2 ie rf r2;omega
  have loK:4*j+o+2<=k:=by clear*-rk eq ll ie pe oe oe2 rf r2 hk de ke;omega
  clear*-det eq ll ie ce pe oe rf r2 loK de jj
  omega
 have eq:a=2*o+2:=by clear*-aa keep rp ll pe oe2 ie rf r2;omega
 clear*-ll pe oe eq rel hq rf r2 rp oe2 hk de qn jj kr
 omega
private theorem xo1 (d:Data) (x:L) {i l j:ℤ} (s:Site d x i l)
  (credit:j=0\/j=1/\4-3*l<=atX x d.k/\4-3*l<=atX x d.P/\
    4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
  (high:2*max 0 (-(atX x d.a+2*atX x d.R))<=atX x d.k+4)
  (fr:rationalDerivative (d.R*d.P)=0)
  (dn:d.den≠0) (hn:d.aux≠0)
  {C O H:E} (cn:C≠0) (on:O≠0) (wn:H≠0)
  (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O):
  -8*l-4*(atX x d.P+3*l)-4*(l-i)+24*j-(atX x d.V+4*l-4*j)<=2*(atX x H-atX x H%2):=by
 have h:=d.bound x s dn hn _ credit
 have j0:j=0\/j=1:=credit.imp_right And.left
 have hp:4*j-3*l<=atX x d.P:=by
  rcases credit with z|⟨z,_,hp,_⟩
  ·rw[z,mul_zero,zero_sub,<-neg_mul];exact s.ht
  rw[z,mul_one];exact hp
 have fv:4*j-4*l<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)):=by
  rcases credit with z|⟨z,_,_,hv⟩
  ·rw[z,mul_zero,zero_sub,<-neg_mul];exact s.v0
  have ll:=s.lo
  clear*-z hv ll
  omega
 have fj:=s.fj
 have ha:=s.ha
 have hv:i+8*j<=2*atX x d.V+8*l+atX x d.a:=by
  rcases credit with z|⟨z,_,_,hc⟩
  ·rw[z,mul_zero,add_zero];exact s.hv
  have sub:=s.sub
  have ll:=s.lo
  clear*-hc ll sub fj z
  omega
 have rp:=wgE x (mul_ne_zero d.rn d.pn) fr
 rw[map_mul,ord_mul x (wg3 d.rn) (wg3 d.pn)] at rp
 have hx:=congrArg (fun y:E=>ord x (ext y)) eq
 have hc:=congrArg (fun y:E=>ord x (ext y)) cc
 have he:=congrArg (fun y:E=>ord x (ext y)) oo
 rw[map_mul,map_mul,ord_mul x (wg3 wn) (wg3 d.pn),ord_mul x (wg3 cn) (wg3 on)] at hx
 rw[map_pow,map_mul,ord_pow x (wg3 cn),ord_mul x (wg3 d.vn) (wg3 hn)] at hc
 rw[map_pow,ord_pow x (wg3 on)] at he
 norm_num at he hc
 have an:=wg3 d.an;have kn:=wg3 d.kn;have un:=wg3 d.un
 have qn:=wg3 d.qn;have rn:=wg3 d.rn;have tn:=wg3 d.tn
 have ln:=wg3 d.ln;have onz:=wg3 d.onz;have pn:=wg3 d.pn;have vn:=wg3 d.vn
 have dr:=wg3 dn
 have o1:=oa x (mul_ne_zero onz (pow_ne_zero 2 rn)) (a:=ext d.u) (b:=ext d.Q*(ext d.T)^2) (by
  rw[d.rel,map_add,map_mul,map_mul,map_pow,map_pow,add_assoc,CharTwo.add_self_eq_zero,add_zero])
 have o2:=oa x (mul_ne_zero (mul_ne_zero ln (pow_ne_zero 2 an)) (pow_ne_zero 4 rn)) (a:=ext d.k) (b:=ext d.Q*ext d.u) (by
  rw[<-map_mul,d.key,map_add,map_mul,map_mul,map_pow,map_pow,<-add_assoc,CharTwo.add_self_eq_zero,zero_add])
 have o3:=oa x (mul_ne_zero qn (pow_ne_zero 2 tn)) (a:=ext d.u) (b:=ext d.o*(ext d.R)^2) (by
  rw[d.rel,map_add,map_mul,map_mul,map_pow,map_pow,add_comm (ext d.o*_) (ext d.Q*_),add_assoc,CharTwo.add_self_eq_zero,add_zero])
 rw[ord_mul x onz (pow_ne_zero _ rn),ord_pow x rn,ord_mul x qn (pow_ne_zero _ tn),ord_pow x tn] at o1 o3
 rw[ord_mul x qn un,ord_mul x (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ rn),
    ord_pow x rn,ord_mul x ln (pow_ne_zero _ an),ord_pow x an,d.lo] at o2
 have hD:=oa x dr (a:=(ext d.P)^2) (b:=ext d.o*(ext d.R)^2*ext d.V)
  (by unfold den;rw[map_add,map_pow,map_mul,map_mul,map_pow])
 rw[ord_pow x pn,ord_mul x (mul_ne_zero onz (pow_ne_zero _ rn)) vn,
    ord_mul x onz (pow_ne_zero _ rn),ord_pow x rn] at hD
 have hA:=oa x (wg3 hn) (a:=ext d.k*(ext d.o)^2*(ext d.V)^2)
   (b:=ext d.lam*(ext d.a)^2*(ext d.P)^2*ext d.den)
   (by unfold aux;simp only[map_add,map_pow,map_mul])
 rw[ord_mul x (mul_ne_zero kn (pow_ne_zero _ onz)) (pow_ne_zero _ vn),
    ord_mul x kn (pow_ne_zero _ onz),ord_pow x onz,ord_pow x vn,
    ord_mul x (mul_ne_zero (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ pn)) dr,
    ord_mul x (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ pn),
    ord_mul x ln (pow_ne_zero _ an),ord_pow x an,ord_pow x pn,d.lo] at hA
 have pp:=d.atP x
 have vv:=d.atV x
 have qq:=s.hq
 norm_num at hD hA o1 o2 o3
 apply jCg i l _ _ _ _ _ _ _ (atX x C) _ s.sub s.lo s.one j0 hp s.ev (wgE x d.onz d.od)
   rp _ _ s.ho s.keep71 hv fv fj high _ s.hq s.ek s.hk
 ·unfold atX at pp vv ⊢;clear*-o2 vv;omega
 ·unfold atX at pp vv ⊢;clear*-o3 pp vv;omega
 ·unfold atX at pp vv qq ⊢;clear*-o1 pp vv qq;omega
 ·unfold atX;clear*-hD hA hc;omega
 ·unfold atX;clear*-hx he;omega
 ·unfold atX at h ⊢;clear*-hc h;omega
private theorem Vnv (d:Data) (D:ubN) (sites:∀x:L,Site d x (uem D x) (ucY D x))
   (cap:∀i,D.k i<=3)
   (credits:∀x:L,uk3 D x=0\/uk3 D x=1/\
     4-3*ucY D x<=atX x d.k/\4-3*ucY D x<=atX x d.P/\
     4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
   (high:∀x:L,2*max 0 (-(atX x d.a+2*atX x d.R))<=atX x d.k+4)
   (fr:rationalDerivative (d.R*d.P)=0)
   (dn:d.den≠0) (hn:d.aux≠0)
   {C O H:E} (cn:C≠0) (on:O≠0) (wn:H≠0)
   (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
   (dnH:rationalDerivative H≠0):
   let l:ℤ:=D.n0+D.n1
   let i:ℤ:=D.n1
   let j:ℤ:=D.n3;
   -8*l-4*(spatialDegree d.P+3*l)-4*(l-i)+24*j-(spatialDegree d.V+4*l-4*j)<=2*spatialDegree (rationalDerivative H):=by
 let S:=ui8 D ∪ (support (ext d.V) ∪ (support (ext d.P) ∪
    (uqV D ∪ support (ext (rationalDerivative H)))))
 have oi:=urE D S Finset.subset_union_left
 have ol:=umP D S
 rw[Nat.cast_add] at ol
 have sv:=ujZ _ d.vn S (by intro x h;simp only[S,Finset.mem_union];exact .inr (.inl h))
 have sp:=ujZ _ d.pn S (by intro x h;simp only[S,Finset.mem_union];exact .inr (.inr (.inl h)))
 have sj:=u8w D cap S (by intro x h;simp only[S,Finset.mem_union];exact .inr (.inr (.inr (.inl h))))
 have sh:=ujZ _ dnH S (by intro x h;simp only[S,Finset.mem_union];exact .inr (.inr (.inr (.inr h))))
 have row (x:L) (_:x∈S):
   -8*ucY D x-4*(atX x d.P+3*ucY D x)-4*(ucY D x-uem D x)+24*uk3 D x-(atX x d.V+4*ucY D x-4*uk3 D x)<=2*atX x (rationalDerivative H):=by
  apply (xo1 d x (sites x) (credits x) (high x) fr dn hn cn on wn cc oo eq).trans
  apply mul_le_mul_of_nonneg_left _ (by decide:(0:ℤ)<=2)
  unfold atX
  rw[<-uh8]
  apply ugV x (wg3 wn)
  rw[uh8];exact wg3 dnH
 have sl:=Finset.sum_le_sum row
 simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,sv,sp,sh,oi,sj] at sl
 clear*-sl ol
 omega
private theorem xDa (d:Data) (kd:rationalDerivative d.k=0)
   (qd:rationalDerivative d.Q=0) {g:E} (gl:g^2=d.lam):
   ∃ (F O C:E),F^2=d.V/\O^2=d.o/\C^2=d.V*d.aux/\
    C*O*d.R+g*d.a*d.P^3=C*d.P/F+d.o*d.V^2:=by
 obtain ⟨O,oo⟩:=(uh9 _).mp d.od
 have vd:rationalDerivative d.V=0:=by
  rw[Data.V,d.rel,ugO,kd,ufR,ugO,ugO d.Q,d.od,qd,uhJ,uhJ]
  ring
 obtain ⟨F,ff⟩:=(uh9 _).mp vd
 have fn:F≠0:=fun z=>d.vn (by rw[ff,z];ring)
 have ld:rationalDerivative d.lam=0:=by rw[<-gl,uhJ]
 have dd:rationalDerivative d.den=0:=by
  rw[Data.den,ufR,uhJ,ugO,ugO d.o,d.od,uhJ,vd]
  ring
 have ad:rationalDerivative (d.V*d.aux)=0:=by
  rw[ugO,vd,Data.aux,ufR,ugO,ugO d.k,kd,uhJ,uhJ,ugO _ d.den,dd,ugO _ (d.P^2),uhJ,
    ugO d.lam,ld,uhJ]
  ring
 obtain ⟨C,cc⟩:=(uh9 _).mp ad
 refine ⟨F,O,C,ff.symm,oo.symm,cc.symm,?_⟩
 have eq:(C*O*d.R+g*d.a*d.P^3)^2=(C*d.P/F+d.o*d.V^2)^2:=by
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2,div_pow,<-ff]
  simp only [mul_pow,<-cc,<-oo,gl]
  field_simp [d.vn]
  have cn:=d.cancel
  unfold Data.num Data.den at cn
  linear_combination cn + (d.V*d.aux*d.o*d.R^2-d.o^2*d.V^4)*CharTwo.two_eq_zero (R:=E)
 rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
 ·exact h
 ·rw[h];exact neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero _)
private theorem xFD (d:Data) {g:E} (gl:g^2=d.lam) (gn:g≠0):
    spatialDegree g=0/\rationalDerivative g=0:=by
 have h:=d.ld
 rw[<-gl,udA gn] at h
 norm_num at h
 refine ⟨by omega,?_⟩
 by_contra nz
 have hi:=ujh _ nz
 let S:=support (ext (rationalDerivative g))
 have q:=ujZ _ nz S (by exact le_refl _)
 have row (x:L) (_:x∈S):0<=ord x (ext (rationalDerivative g)):=by
  have gg:=d.lo x
  rw[<-gl,map_pow,ord_pow x (wg3 gn)] at gg
  norm_num at gg
  have up:=ugV x (wg3 gn) (by rw[uh8];exact wg3 nz)
  rw[uh8] at up
  omega
 have sl:=Finset.sum_le_sum row
 rw[Finset.sum_const_zero,q] at sl
 omega
theorem jaf (d:Data) (D:ubN) (sites:∀x:L,Site d x (uem D x) (ucY D x))
   (cap:∀i,D.k i<=3)
   (credits:∀x:L,uk3 D x=0\/uk3 D x=1/\
     4-3*ucY D x<=atX x d.k/\4-3*ucY D x<=atX x d.P/\
     4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
   (high:∀x:L,2*max 0 (-(atX x d.a+2*atX x d.R))<=atX x d.k+4)
   (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
   (fl:rationalDerivative (d.R*d.T)=0)
   {g:E} (gl:g^2=d.lam) (t:ℤ)
   (gt:zWP (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.P)
     (spatialDegree d.V) (spatialDegree d.R) (D.n0+D.n1) D.n1 D.n3 t)
   (up:∀h:rationalDerivative (d.a*d.P)≠0,2*spatialDegree (rationalDerivative (d.a*d.P))+2*spatialDegree d.R<=2*spatialDegree d.P+t)
   (lo:∀h:rationalDerivative (d.a*d.P)≠0,-5*spatialDegree d.V-28*((D.n0+D.n1:ℕ):ℤ)+4*(D.n1:ℤ)+20*(D.n3:ℤ)<=2*spatialDegree (rationalDerivative (d.a*d.P))):
   rationalDerivative (d.a*d.P)=0:=by
 by_contra an
 unfold zWP at gt
 dsimp only at gt
 obtain ⟨g1,g2,g3,g4,g5⟩:=gt
 have gn:g≠0:=fun z=>d.ln (by rw[<-gl,z];ring)
 obtain ⟨dg,gd⟩:=xFD d gl gn
 obtain ⟨dn,hd⟩:=d.dbig (by omega)
 have nn:d.num≠0:=by intro z;have a:=d.nlim z;omega
 have hn:d.aux≠0:=fun e=>nn (by rw[d.cancel,e,zero_mul])
 obtain ⟨F,O,C,ff,oo,cc,h⟩:=xDa d kd qd gl
 have fn:F≠0:=fun e=>d.vn (by rw[<-ff,e];ring)
 have on:O≠0:=fun e=>d.onz (by rw[<-oo,e];ring)
 have cn:C≠0:=fun e=>mul_ne_zero d.vn hn (by rw[<-cc,e];ring)
 let H:=C*O/d.P
 have wn:H≠0:=div_ne_zero (mul_ne_zero cn on) d.pn
 have eq:H*d.P=C*O:=div_mul_cancel₀ _ d.pn
 have fr:rationalDerivative (d.R*d.P)=0:=by
  rw[Data.P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kd,fl]
  ring
 have al:=lo an
 rw[Nat.cast_add] at al
 have co:=congrArg spatialDegree oo
 have cf:=congrArg spatialDegree ff
 have cdeg:=congrArg spatialDegree cc
 rw[udA on] at co
 rw[udA fn] at cf
 rw[udA cn,uc8 d.vn hn] at cdeg
 norm_num only[Nat.cast_ofNat] at co cf cdeg
 have n:=d.nup nn
 rw[d.cancel,uc8 hn dn,hd] at n
 have nc:2*spatialDegree C<=2*spatialDegree d.a+6*spatialDegree d.P-spatialDegree d.o-2*spatialDegree d.R:=by
  clear*-cdeg g2 n
  omega
 let J:=C*d.P/F
 have jn:J≠0:=div_ne_zero (mul_ne_zero cn d.pn) fn
 have jd:spatialDegree J=spatialDegree C+spatialDegree d.P-spatialDegree F:=by
  unfold J;rw[ufz (mul_ne_zero cn d.pn) fn,uc8 cn d.pn]
 let B:=C*O*d.R
 have ds:rationalDerivative B+g*d.P^2*rationalDerivative (d.a*d.P)=rationalDerivative J:=by
  have hs:=congrArg rationalDerivative h
  rw[ufR,show g*d.a*d.P^3=g*d.P^2*(d.a*d.P) by ring,ugO (g*d.P^2),ugO g,gd,uhJ,
     ufR,ugO d.o,d.od,uhJ] at hs
  simpa only[zero_mul,mul_zero,add_zero,zero_add,B,J] using hs
 let X₀:=g*d.P^2*rationalDerivative (d.a*d.P)
 have xn:X₀≠0:=mul_ne_zero (mul_ne_zero gn (pow_ne_zero _ d.pn)) an
 have xd:spatialDegree X₀=2*spatialDegree d.P+spatialDegree (rationalDerivative (d.a*d.P)):=by
  unfold X₀
  rw[uc8 (mul_ne_zero gn (pow_ne_zero _ d.pn)) an,uc8 gn (pow_ne_zero _ d.pn),udA d.pn,dg]
  norm_num
 have bn:rationalDerivative B≠0:=by
  intro z
  rw[z,zero_add] at ds
  have m:=ujh J (by rw[<-ds];exact xn)
  change X₀=rationalDerivative J at ds
  rw[<-ds] at m
  clear*-m al xd nc cf jd g5
  omega
 have hi:spatialDegree (rationalDerivative B)<=max (spatialDegree X₀) (spatialDegree J):=by
  change rationalDerivative B+X₀=rationalDerivative J at ds
  by_cases q:rationalDerivative J=0
  ·rw[q] at ds
   have u:rationalDerivative B=X₀:=add_right_cancel (ds.trans (CharTwo.add_self_eq_zero X₀).symm)
   rw[u];exact le_max_left _ _
  have u:X₀+rationalDerivative J=rationalDerivative B:=by
   rw[<-ds,add_comm X₀,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have w:=ukm (show X₀+rationalDerivative J≠0 by rw[u];exact bn)
  rw[u] at w
  have z:=ujh J q
  clear*-z w
  omega
 have hs:rationalDerivative H*(d.R*d.P)=rationalDerivative B:=by
  have y:H*(d.R*d.P)=B:=by
   rw[mul_left_comm,eq]
   unfold B;ring
  rw[<-y,ugO,fr]
  ring
 have nz:rationalDerivative H≠0:=fun z=>bn (by rw[<-hs,z,zero_mul])
 have deg:=congrArg spatialDegree hs
 rw[uc8 nz (mul_ne_zero d.rn d.pn),uc8 d.rn d.pn] at deg
 have wl:=Vnv d D sites cap credits high fr dn hn cn on wn cc oo eq nz
 have top:=up an
 clear*-deg wl top hi nc cf jd xd g3 g4
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
open ucP
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
attribute [local irreducible] Ndom
set_option maxRecDepth 4900
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "G" =>FractionRing L[X]
local notation "I" =>BinaryIRSProfile.Index
local notation "jK" =>(algebraMap K L)
local notation "ext" =>(extend jK)
set_option maxHeartbeats 650000
open uACv
private theorem uyd (z:K[X]) (h:z≠0):ext (planeMap z)≠0:=wg3 (nz _ h)
theorem uCEF {D:ubN} (S:ubh D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap: ∀ i,D.k i<=3)
  (gate:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<333107001+1053*(D.n3:ℤ)):
  R≠0/\4*spatialDegree R=2097152+4*spatialDegree T/\
  524288+4*(D.n3:ℤ)<= spatialDegree R+spatialDegree (udG p q r)+
   3*((D.n0+D.n1:ℕ):ℤ):=by
 let a:=planeMap (D.gj 2)
 let M:=planeMap Ndom
 let H:=(D.f1.map planeMap).eval (planeValue S)
 let k:=udG p q r
 let U:=M*T^4
 let w:=R^4+U
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let ε:=max 0 (spatialDegree (planeValue S)-wY)
 have aN:=nz _ D.ucc
 have mn:M≠0:=Mn
 have Md:=ue4.2.1
 have md:rationalDerivative M=planeMap (C (Ndom.coeff 1)):=by
  dsimp only[M]
  rw[ufU,ue4.1]
 have mDn:rationalDerivative M≠0:=md.symm ▸ nz _ (C_ne_zero.mpr Md)
 have mU:ord (0:K) (rationalDerivative M)=0:=by rw[md,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 have HN:H≠0:=(u4a (0:K) aN mn Tn mDn mU norm).1
 have UN:U≠0:=mul_ne_zero mn (pow_ne_zero _ Tn)
 have form:H/a=M^3*w:=by
  unfold w U
  rw[norm]
  ring
 have wn:w≠0:=fun z=>div_ne_zero HN aN (by rw[form,z,mul_zero])
 have h:=uA9p S HN
 change spatialDegree H<= t+4194300+4*ε at h
 have hT:=uA9Z S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
 have hT3:=uA9a S p0 bn p q r qn p2 q2 r2 R T Tn norm cap
 change -spatialDegree T+4*(D.n3:ℤ)<= spatialDegree k+3*l at hT3
 have kN:k≠0:=ukF S p q r p2 q2 r2
 have kcap':=u4z S kN p2 q2 r2
 change spatialDegree k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at kcap'
 have kcap:spatialDegree k+ε+5<=2*t:=by unfold t;omega
 have A:=D.uh3 2
 have wf:=D.hWF_lo
 change (D.gj 2).natDegree<= D.W_F+1-5242875 at A
 change 5242875<= D.W_F+1 at wf
 have acap:((D.gj 2).natDegree:ℤ)<= t:=by unfold t;omega
 have dw:=congrArg spatialDegree form
 rw[ufz HN aN,uc8 (pow_ne_zero _ mn) wn,udA mn] at dw
 dsimp only[a,M] at dw
 rw[spatialDegree_algebraMap,spatialDegree_algebraMap,udu] at dw
 have dU:spatialDegree U=2097152+4*spatialDegree T:=by
  unfold U
  rw[uc8 mn (pow_ne_zero _ Tn),udA Tn]
  dsimp only[M]
  rw[spatialDegree_algebraMap,udu]
  rfl
 have dominant (b:spatialDegree U<= spatialDegree w):False:=by
  have hLower:((D.gj 2).natDegree:ℤ)+8388608+4*spatialDegree T<= spatialDegree H:=by omega
  change 1000*t+1360*l<333107001+1053*(D.n3:ℤ) at gate
  have v0:0<=(D.n3:ℤ):=by positivity
  have l0:0<= l:=by unfold l;positivity
  clear*-hT3 kcap h hLower acap gate v0 l0
  omega
 have Rn:R≠0:=by
  intro z
  apply dominant
  unfold w
  rw[z,zero_pow (by decide:(4:ℕ)≠0),zero_add]
 have same:4*spatialDegree R=2097152+4*spatialDegree T:=by
  by_contra h
  have p:spatialDegree (R^4)≠spatialDegree U:=by
   rw[udA Rn,dU]
   exact h
  rcases lt_or_gt_of_ne p with left|right
  ·have d:=(usV (pow_ne_zero _ Rn) UN left).2
   apply dominant
   change spatialDegree U<= spatialDegree (R^4+U)
   rw[d]
  ·have d:=(usV UN (pow_ne_zero _ Rn) right).2
   apply dominant
   change spatialDegree U<= spatialDegree (R^4+U)
   rw[add_comm,d]
   exact right.le
 refine ⟨Rn,same,?_⟩
 change 524288+4*(D.n3:ℤ)<= spatialDegree R+spatialDegree k+3*l
 omega
private theorem uAS8 (x:L) {p q r M k:FractionRing L[X]}
  (qn:q≠0) (Mn:M≠0) (kn:k≠0)
  (det:M^2*k=p^2+q*r) (s:ℤ)
  (pB:p=0\/s<=2*ord x p) (rB:r=0\/s<= ord x q+ord x r):
  s-2*ord x M<= ord x k:=by
 have pb:p^2=0\/s<= ord x (p^2):=by
  by_cases z:p=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[ord_pow x z]
  exact Or.inr (by simpa only [Nat.cast_ofNat] using pB.resolve_left z)
 have qb:q*r=0\/s<= ord x (q*r):=by
  by_cases z:r=0
  ·exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x qn z]
  exact Or.inr (rB.resolve_left z)
 have m:=uhn x (det ▸ mul_ne_zero (pow_ne_zero _ Mn) kn) pb qb
 rw[min_self,<-det,ord_mul x (pow_ne_zero _ Mn) kn,ord_pow x Mn] at m
 omega
theorem uDG4 {D:ubN} {s:ubh D} {p q:K[X]} {R:E}
  (γ0:K) (gn0:γ0≠0)
  (lin:planeMap q*planeValue s+planeMap p=planeMap Ndom*planeMap (D.gj 2)*(planeMap (C γ0)*R)^2) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (x:L) (b:uem D x=1)
  (a:ord x (ext (planeMap (D.gj 2)))=1)
  (k:ord x (ext (udG p q r))= -2):
  0<=ord x (ext R):=by
 have mem:x∈ui8 D:=by
  by_contra h
  rw[uem,if_neg h] at b;omega
 obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp mem
 have ix:x=jK (BinaryIRSProfile.domain j):=hx.symm
 have one:D.k j=1:=(Finset.mem_filter.mp hj).2
 have cc:udQ D x=0:=(upg D j x ix).trans (if_neg (by omega))
 have loc:ord x (ext (planeMap Ndom))=1:=ulo x ⟨j,ix⟩
 have mn:ext (planeMap Ndom)≠0:=uyd _ (fun h=>by
  have hd:=udu
  rw[h,natDegree_zero] at hd;omega)
 have kn:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
 let z:=C (D.y j)
 let P:=ext (planeMap (p+q*z))
 let V:=ext (planeValue s+planeMap z)
 let Q:=ext (planeMap q)
 have q0:0<=ord x Q:=by unfold Q;rw[ucj];positivity
 have qn':=uyd _ qn
 have fit:Q*V=0\/1<= ord x (Q*V):=by
  by_cases zero:V=0
  ·left;rw[zero,mul_zero]
  right
  rw[ord_mul x qn' zero]
  change 1<=ord x Q+ord x V
  by_contra! low
  obtain ⟨hp,hr⟩:=uAVf s j one p q r p2 q2 r2 x ix zero
  change P=0\/1<=2*ord x P+ord x V at hp
  change _=0\/1<=2*ord x (ext (planeMap (r+q*z^2)))+ord x V at hr
  have h:=uAS8 x qn' mn kn (uAGq p q r z)
   1 (hp.imp_right (by intro w;change 1<=2*ord x P;omega))
   (hr.imp_right (by intro w;change 1<= ord x Q+ord x (ext (planeMap (r+q*z^2)));omega))
  clear*-h k cc loc
  omega
 have ph:P=0\/1<= ord x P:=by
  by_cases zero:p+q*z=0
  ·left;unfold P;rw[zero,map_zero,map_zero]
  right
  have va:(D.gj 2).eval (BinaryIRSProfile.domain j)=0:=by
   rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective] at a
   exact (rootMultiplicity_pos D.ucc).mp (by omega)
  have vc:(D.f1.eval z).eval (BinaryIRSProfile.domain j)=0:=by
   have dv:(Polynomial.X-C (BinaryIRSProfile.domain j))^(2*D.k j-1)∣D.f1.eval z:=uqS j
   rw[one,show 2*(1:ℕ)-1=1 by decide,pow_one] at dv
   exact dvd_iff_isRoot.mp dv
  have vanish:(p+q*z).eval (BinaryIRSProfile.domain j)=0:=by
   have h:=congrArg (Polynomial.eval (BinaryIRSProfile.domain j))
    (urZ p q r z p2 q2 r2).1
   rw[eval_pow,derivative_mul] at h
   simpa [eval_add,eval_mul,va,vc] using h
  have h:=(rootMultiplicity_pos zero).mpr vanish
  unfold P
  rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
  omega
 let γ:=ext (planeMap (C γ0))
 have gn:γ≠0:=uyd _ (C_ne_zero.mpr gn0)
 have go:ord x γ=0:=uiZ x _
 have rn:=(_root_.map_ne_zero ext).mpr Rn
 have an:=uyd _ D.ucc
 have eq:Q*V+P=ext (planeMap Ndom)*ext (planeMap (D.gj 2))*(γ*ext R)^2:=by
  have lin1:planeMap q*(planeValue s+planeMap z)+planeMap (p+q*z)=
     planeMap Ndom*planeMap (D.gj 2)*(planeMap (C γ0)*R)^2:=by
   rw[map_add,map_mul,mul_add,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,lin]
  simpa only [Q,V,P,z,γ,map_add,map_mul,map_pow] using congrArg ext lin1
 have w:=uhn x (eq.symm ▸ mul_ne_zero (mul_ne_zero mn an) (pow_ne_zero 2 (mul_ne_zero gn rn))) fit ph
 rw[eq,ord_mul x (mul_ne_zero mn an) (pow_ne_zero 2 (mul_ne_zero gn rn)),ord_mul x mn an,
  ord_pow x (mul_ne_zero gn rn),ord_mul x gn rn] at w
 clear*-w a go loc
 omega
theorem uAvF {D:ubN} (S:ubh D)
  (p0:S.P0≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (x:L)
  (low1:ucY D x=1)
  (one:uem D x=1)
  (R T:E) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap:∀i,D.k i<=3)
  (al:2*max 0 (-ord x (ext (ukS S p q)))<=ord x (ext (planeMap (D.gj 2)))+2):
  1<=2*ord x (ext (udG p q r))+2*ord x (ext (ud5 S q r))+
   8+ord x (ext (planeMap (D.gj 2)))/\
   (ord x (ext (planeMap (D.gj 2)))=1->
    ord x (ext (udG p q r))+ord x (ext (ud5 S q r))= -4->
    ord x (ext (udG p q r))= -2):=by
 let v:=ext (planeValue S)
 let P:=ext (planeMap p)
 let Q:=ext (planeMap q)
 let B:=ext (planeMap r)
 let M:=ext (planeMap Ndom)
 let k:=ext (udG p q r)
 let J:=ext (ukS S p q)
 let U:=ext (ud5 S q r)
 have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 q2 r2)
 have uN:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r q2 r2)
 have hxLow:x∈uxJ D:=by
  by_contra h
  unfold ucY at low1
  rw[if_neg h] at low1
  omega
 obtain ⟨i,_,ix'⟩:=Finset.mem_map.mp hxLow
 have me:ord x M=1:=ulo x ⟨i,ix'.symm⟩
 have line:M*J=Q*v+P:=by
  have h:planeMap Ndom*ukS S p q=planeMap q*planeValue S+planeMap p:=by
   unfold ukS
   rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
  simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have det:M^2*k=P^2+Q*B:=by
  have h:(planeMap Ndom)^2*udG p q r=(planeMap p)^2+planeMap q*planeMap r:=by
   unfold udG
   rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have quot:M^2*U=B+Q*v^2:=by
  have h:(planeMap Ndom)^2*ud5 S q r=planeMap r+planeMap q*(planeValue S)^2:=by
   unfold ud5
   rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 have P0:0<= ord x P:=by dsimp only[P];rw[ucj];positivity
 have Q0:0<= ord x Q:=by dsimp only[Q];rw[ucj];positivity
 have B0:0<= ord x B:=by dsimp only[B];rw[ucj];positivity
 have Pv:0<= ord x (P^2*v):=umt S 2 0 p p2 x
 have Qv:0<= ord x (Q^2*v):=umt S 2 1 q q2 x
 have Bv:0<= ord x (B^2*v):=umt S 1 0 r r2 x
 have kBound:max 0 (-ord x v)-2<= ord x k:=by
  have h:=uAFf (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x qN mN kN det P0 Q0 B0 Pv Qv Bv
  rw[me] at h
  omega
 let m:=max 0 (-ord x v)
 let a:=ord x (ext (planeMap (D.gj 2)))
 have an:0<=a:=by unfold a;rw[ucj];positivity
 change 2*max 0 (-ord x J)<=a+2 at al
 change 1<=2*ord x k+2*ord x U+8+a/\(a=1-> ord x k+ord x U= -4-> ord x k= -2)
 have ma:0<=m:=le_max_left _ _
 have mq:m<=2*ord x Q:=by
  by_cases z:v=0
  ·unfold m
   rw[z,uli]
   omega
  rw[ord_mul x (pow_ne_zero _ qN) z,ord_pow x qN] at Qv
  unfold m
  omega
 have uq:Q*v^2=0\/max (-2*m) (min 0 (1+ord x J)-m)<=ord x (Q*v^2):=by
  by_cases z:v=0
  ·left;rw[z,zero_pow (by decide:2≠0),mul_zero]
  have t:Q*v=M*J+P:=by rw[line,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have qv:=mul_ne_zero qN z
  have lj:M*J=0\/1+ord x J<=ord x (M*J):=by
   by_cases b:J=0
   ·left;rw[b,mul_zero]
   right;rw[ord_mul x mN b,me]
  have b:=uhn x (show M*J+P≠0 by rw[<-t];exact qv) lj (.inr P0)
  rw[<-t,ord_mul x qN z] at b
  right
  rw[ord_mul x qN (pow_ne_zero _ z),ord_pow x z]
  clear*-b Q0
  unfold m
  omega
 have u:=uhn x (show B+Q*v^2≠0 by rw[<-quot];exact mul_ne_zero (pow_ne_zero _ mN) uN)
  (.inr B0) uq
 rw[<-quot,ord_mul x (pow_ne_zero _ mN) uN,ord_pow x mN,me] at u
 change m-2<= ord x k at kBound
 by_cases c:a=0\/0<m
 ·have pos:0<m->ext (planeValue S+planeMap (C 0))≠0/\
    ord x (ext (planeValue S+planeMap (C 0)))=1-ucY D x-m:=by
   intro hm
   rw[map_zero,map_zero,add_zero,low1]
   change v≠0/\ord x v=_
   unfold m at hm ⊢
   constructor
   ·intro z;rw[z,uli] at hm;omega
   omega
  have d:=uAjD S p q r qn p2 q2 r2 R T norm x 0 1 m me ma mq pos one c
  have vn:0<=udQ D x:=by unfold udQ;split<;>omega
  change m+1<=ord x k-4*udQ D x+2*ucY D x at d
  clear*-al an ma low1 u d vn
  omega
 clear*-ma c u an kBound
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
open ucP
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
attribute [local irreducible] Ndom
set_option maxRecDepth 4900
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "G" =>FractionRing L[X]
local notation "I" =>BinaryIRSProfile.Index
local notation "jK" =>(algebraMap K L)
local notation "ext" =>(extend jK)
theorem uBAL {D:ubN} (bn:D.gj 1≠0)
   (On:rationalOdd (udN D)≠0)
   (od:rationalDerivative (rationalOdd (udN D))=0)
   (x:L):0<=ord x (ext (rationalOdd (udN D)))/\
    ord x (ext (planeMap (D.gj 2)))<=2*ord x (ext (rationalOdd (udN D)))+2:=by
 have cn:=nz _ (mul_ne_zero D.ucc bn)
 have bn':udN D≠0:=div_ne_zero cn Mn
 have ha:=ucj x (D.gj 2)
 have low:ord x (ext (planeMap (D.gj 2)))-1<=ord x (ext (udN D)):=by
  rw[udN,map_div₀,ord_div x (wg3 cn) (wg3 Mn),
   map_mul,map_mul,ord_mul x (wg3 (nz _ D.ucc)) (wg3 (nz _ bn)),
   ucj,ucj]
  by_cases loc:∃ i,x=jK (BinaryIRSProfile.domain i)
  ·rw[ulo x loc];omega
  rw[usX x loc];omega
 have e:rationalDerivative (ext (udN D))=(ext (rationalOdd (udN D)))^2:=by
  rw[uh8,<-map_pow];rfl
 have up:=ugV x (wg3 bn') (e.symm ▸ pow_ne_zero 2 (wg3 On))
 rw[e,ord_pow x (wg3 On)] at up
 have ev:=wgE x On od
 omega
set_option maxHeartbeats 830000
set_option maxRecDepth 650
private theorem qIN (a p r l:ℤ) (ha:0<=a) (ho:l=0\/l=1) (hp:-3*l<=p)
   (hf:2*max 0 (-(a+2*r))<=a-a%2+2*l):0<= r+p-(r+p)%2+4*l+a:=by omega
theorem VbM (d:Data) (D:ubN) (sites:∀x:L,Data.Site d x (uem D x) (ucY D x))
    (kd:rationalDerivative d.k=0)
    {H:E} (norm:H/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (hn:H≠0)
    (low:4*(spatialDegree d.P+4*((D.n0+D.n1:ℕ):ℤ)+spatialDegree d.a) +
        max (spatialDegree H-spatialDegree d.a-6291456) (7+4*spatialDegree d.T) < 0):
    rationalDerivative (d.R*d.T)=0:=by
 by_contra nt
 have n:rationalDerivative (d.R*d.P)≠0:=by
  rw[Data.P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kd,zero_mul,zero_add]
  exact mul_ne_zero d.kn nt
 let S:=support (ext (rationalDerivative (d.R*d.P))) ∪ support (ext d.a)
 have sd:=ujZ _ n S Finset.subset_union_left
 have sa:=ujZ _ d.an S Finset.subset_union_right
 have ol:=umP D S
 have row (x:L) (_:x∈S):
    0<=ord x (ext (rationalDerivative (d.R*d.P))) +4*ucY D x + ord x (ext d.a):=by
  have up:=ugV x (wg3 (mul_ne_zero d.rn d.pn)) (by rw[uh8];exact wg3 n)
  rw[uh8,map_mul,ord_mul x (wg3 d.rn) (wg3 d.pn)] at up
  have h:=(sites x).fj
  have p:=(sites x).ht
  have ha:=(sites x).ha
  have u:=(sites x).lo
  exact (qIN _ _ _ _ ha u p h).trans (add_le_add_left (add_le_add_left up _) _)
 have sl:=Finset.sum_le_sum row
 simp only[Finset.sum_const_zero,Finset.sum_add_distrib,<-Finset.mul_sum,sd,sa] at sl
 obtain ⟨l,g,lp,ls,_,de⟩:=uA9n
 have ln:planeMap l≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at lp;omega)
 let Q:=planeMap g
 let zeta75:=d.R+Q^2*d.T
 have dz:rationalDerivative (zeta75*d.P)=rationalDerivative (d.R*d.P):=by
  unfold zeta75
  rw[add_mul,show Q^2*d.T*d.P=d.k*(Q*d.T)^2 by unfold Data.P;ring,ufR,ugO d.k,kd,uhJ]
  ring
 have zn:zeta75≠0:=by intro h;rw[h,zero_mul,umm] at dz;exact n dz.symm
 have dg:=ujh (zeta75*d.P) (by rw[dz];exact n)
 rw[dz,uc8 zn d.pn] at dg
 let M:=planeMap Ndom
 have ds:spatialDegree M=2097152:=by unfold M;rw[spatialDegree_algebraMap,udu];rfl
 have form:H/d.a=M^3*(d.R^4+M*d.T^4):=by rw[norm];unfold M;ring
 have wn:d.R^4+M*d.T^4≠0:=by intro e;exact div_ne_zero hn d.an (by rw[form,e,mul_zero])
 have dw:=congrArg spatialDegree form
 have mn:M≠0:=Mn
 rw[ufz hn d.an,uc8 (pow_ne_zero 3 mn) wn,udA mn,ds] at dw
 have e:zeta75^4=(d.R^4+M*d.T^4)+planeMap l*d.T^4:=by
  have eq:M=planeMap l+Q^8:=by unfold M Q;rw[de,map_add,map_pow]
  unfold zeta75
  rw[show 4=(2:ℕ)^2 by decide,add_pow_char_pow _ _ 2,mul_pow,<-pow_mul,eq]
  norm_num
  linear_combination -(planeMap l*d.T^4)*CharTwo.two_eq_zero (R:=E)
 have eq:=ukm (show (d.R^4+M*d.T^4)+planeMap l*d.T^4≠0 by rw[<-e];exact pow_ne_zero _ zn)
 rw[<-e,udA zn,uc8 ln (pow_ne_zero _ d.tn),udA d.tn,spatialDegree_algebraMap] at eq
 clear*-dw dg sl ol low eq ls
 omega
set_option maxHeartbeats 2700000
set_option maxRecDepth 4500
open uACv
def zhi (t a k T l ε:ℤ):=
 4*(k+T+4*l+a)+max (t+4*ε-a-2097156) (7+4*T)<0
namespace Data
variable (d:Data)
private theorem eo75 {b D:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
    (bn:b≠0) (eq:D^2=d.Q*d.o)
    (nd:rationalDerivative D≠0):
    4*spatialDegree (rationalDerivative D)<=
    max (spatialDegree b+2*spatialDegree d.o) (7+4*spatialDegree d.o):=by
 obtain ⟨low,high,lp,ls,_,de⟩:=uA9n
 have ln:planeMap low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let m:=planeMap high
 let h:=D+m^2*d.o
 have hd:rationalDerivative h=rationalDerivative D:=by
  unfold h
  rw[ufR,ugO,uhJ,d.od,zero_mul,mul_zero,zero_add,add_zero]
 have hn:h≠0:=fun e=>nd (by rw[<-hd,e,umm])
 have he:h^4=d.lam*b*d.o^2+planeMap low*d.o^4:=by
  unfold h
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,eq,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,
    bg,de,map_add,map_pow]
  unfold m
  linear_combination ((planeMap high)^8*d.o^4)*CharTwo.two_eq_zero (R:=E)
 have hh:=ukm (he ▸ pow_ne_zero 4 hn:d.lam*b*d.o^2+planeMap low*d.o^4≠0)
 rw[<-he,udA hn,uc8 (mul_ne_zero d.ln bn) (pow_ne_zero _ d.onz),
    uc8 d.ln bn,udA d.onz,uc8 ln (pow_ne_zero _ d.onz),
    udA d.onz,d.ld,spatialDegree_algebraMap] at hh
 have db:=ujh h (by rwa[hd])
 rw[hd] at db
 clear*-db hh ls
 omega
theorem zVC {g D c:E} (gl:g^2=d.lam)
    (qd:rationalDerivative d.Q=0) (gd:rationalDerivative g=0)
    (kd:rationalDerivative d.k=0) (fl:rationalDerivative (d.R*d.T)=0)
    (eq:D^2=d.Q*d.o) (cs:c^2=d.k):
    rationalDerivative (c*d.R)=rationalDerivative D*d.R^2+
      g*d.R^2*rationalDerivative (d.a*d.R)/\
    rationalDerivative (d.a*d.P)*d.R=rationalDerivative (d.a*d.R)*d.P:=by
 have ck:c=D*d.R+d.Q*d.T+g*d.a*d.R^2:=by
  apply sqeq
  rw[cs,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,mul_pow,gl,eq]
  have key:=d.key
  rw[d.rel] at key
  linear_combination key + (d.k+d.lam*d.a^2*d.R^4)*CharTwo.two_eq_zero (R:=E)
 constructor
 ·rw[ck,show (D*d.R+d.Q*d.T+g*d.a*d.R^2)*d.R=
    D*d.R^2+d.Q*(d.R*d.T)+g*d.R^2*(d.a*d.R) by ring,
    ufR,ufR,ugO D,ugO d.Q,ugO (g*d.R^2),ugO g,uhJ,qd,gd,fl]
  ring
 have fr:rationalDerivative (d.R*d.P)=0:=by
  rw[P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kd,fl];ring
 rw[ugO] at fr
 rw[ugO,ugO d.a d.R]
 linear_combination d.a*fr-(d.a*d.P*rationalDerivative d.R)*CharTwo.two_eq_zero (R:=E)
theorem xaF {b g:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
    (bn:b≠0) (gl:g^2=d.lam)
    (qd:rationalDerivative d.Q=0) (gd:rationalDerivative g=0)
    (kd:rationalDerivative d.k=0) (fl:rationalDerivative (d.R*d.T)=0)
    (np:rationalDerivative (d.a*d.P)≠0):
    4*(spatialDegree (rationalDerivative (d.a*d.P))+spatialDegree d.R-spatialDegree d.P)<=
    max (max (spatialDegree b+2*spatialDegree d.o) (7+4*spatialDegree d.o))
        (2*spatialDegree d.k-4*spatialDegree d.R):=by
 obtain ⟨D,hD⟩:=(uh9 (d.Q*d.o)).mp (by rw[ugO,qd,d.od];ring)
 obtain ⟨c,hc⟩:=(uh9 d.k).mp kd
 obtain ⟨first,second⟩:=d.zVC gl qd gd kd fl hD.symm hc.symm
 have nr:rationalDerivative (d.a*d.R)≠0:=by
  intro z;apply mul_ne_zero np d.rn;rw[second,z,zero_mul]
 have dg:=congrArg spatialDegree second
 rw[uc8 np d.rn,uc8 nr d.pn] at dg
 have gn:g≠0:=by intro z;apply d.ln;rw[<-gl,z,zero_pow (by decide)]
 have cn:c≠0:=by intro z;apply d.kn;rw[hc,z,zero_pow (by decide)]
 have sg:=congrArg spatialDegree gl
 rw[udA gn,d.ld] at sg
 have sc:=congrArg spatialDegree hc
 rw[udA cn] at sc
 have ex:g*d.R^2*rationalDerivative (d.a*d.R)=rationalDerivative (c*d.R)+rationalDerivative D*d.R^2:=by
  rw[first,add_comm (rationalDerivative D*d.R^2),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have ff:=mul_ne_zero (mul_ne_zero gn (pow_ne_zero 2 d.rn)) nr
 have sd:=congrArg spatialDegree ex
 rw[uc8 (mul_ne_zero gn (pow_ne_zero _ d.rn)) nr,uc8 gn (pow_ne_zero _ d.rn),udA d.rn] at sd
 by_cases z:rationalDerivative D=0
 ·rw[z,zero_mul,add_zero] at sd ex
  have g1:=ujh _ (show rationalDerivative (c*d.R)≠0 by rw[<-ex];exact ff)
  rw[uc8 cn d.rn] at g1
  clear*-g1 dg sg sc sd
  omega
 have g2:=d.eo75 bg bn hD.symm z
 by_cases y:rationalDerivative (c*d.R)=0
 ·rw[y,zero_add,uc8 z (pow_ne_zero _ d.rn),udA d.rn] at sd
  clear*-g2 dg sg sc sd
  omega
 have g1:=ujh _ y
 rw[uc8 cn d.rn] at g1
 have bnd:=ukm (show rationalDerivative (c*d.R)+rationalDerivative D*d.R^2≠0 by rw[<-ex];exact ff)
 rw[uc8 z (pow_ne_zero _ d.rn),udA d.rn] at bnd
 clear*-g2 dg sg sc sd g1 bnd
 omega
end Data
set_option maxRecDepth 4900
set_option maxHeartbeats 3200000
set_option maxHeartbeats 3000000
namespace Data
def zc3 (a k p v r i l j:ℤ):Prop:=
 let f:=max 0 (-(a+2*r))
 0<=a∧-3*l<=p∧-2*l<=k/\k%2=0/\v%2=0/\
 (l=0\/l=1)/\(i=0\/i=1)/\i<=l/\
 (j=0\/j=1)/\(l=0\/j=0)/\4*j-3*l<=p/\
 i+8*j<=2*v+8*l+a/\2*f<=a-a%2+2*l/\4*j-4*l<=v+f/\
 (i=1->a=1->v= -4->0<=r)/\
 (i=1->v< -4-> -2<=v+f)/\2*f<=k+4/\(a+p)%2=0/\(p+r)%2=0
theorem FZj {a k p v r i l j w g c:ℤ}
    (h:zc3 a k p v r i l j) (ck:2*c=k) (cs:(c+r)%2=0)
    (eq:2*w=r+k-p) (de:w-w%2<=g):
    0<=a-a%2-k+2*p+4*l-2*j+2*g:=by
 unfold zc3 at h
 dsimp only at h
 obtain ⟨a0,pl,kl,ek,ev,ll,ii,il,jj,lj,pj,ch,fj,v0,reg,fr,kr,ap,rp⟩:=h
 have ur:a-a%2+r+l>=0:=by clear*-a0 ll fj;omega
 have uu:a-a%2+p+r+4*l-2*j>=0:=by omega
 have ueven:(a-a%2+p+r+4*l-2*j)%2=0:=by omega
 by_cases pos:a-a%2+p+r+4*l-2*j>=2
 ·clear*-pos ck eq de;omega
 have zero:a-a%2+p+r+4*l-2*j=0:=by omega
 have bb:(l=0/\p=0/\r=0)\/(l=1/\p= -3/\r= -1):=by
  clear*-a0 ll fj pj jj zero ap rp ur
  omega
 rcases bb with ⟨h,hp,hr⟩|⟨h,hp,hr⟩<;>clear*-hp hr eq de ck cs zero<;>omega
end Data
set_option maxRecDepth 4900
set_option maxHeartbeats 3200000
open uACv
set_option maxHeartbeats 750000
set_option maxRecDepth 560
theorem qzo {D:ubN} (S:ubh D)
  (p0:S.P0≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (x:L):
  let f:=max 0 (-ord x (ext (ukS S p q)))
  let k:=ord x (ext (udG p q r))
  let u:=ord x (ext (ud5 S q r))
  (2*f<=k+4/\f<=1+ord x (ext (planeMap q)))/\(uem D x=1->k+u< -4-> -2<=k+u+f):=by
 dsimp only
 let v:=ext (planeValue S)
 let P:=ext (planeMap p)
 let Q:=ext (planeMap q)
 let B:=ext (planeMap r)
 let M:=ext (planeMap Ndom)
 let k:=ext (udG p q r)
 let J:=ext (ukS S p q)
 let U:=ext (ud5 S q r)
 have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 q2 r2)
 have uN:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r q2 r2)
 have line:M*J=Q*v+P:=by
  have h:planeMap Ndom*ukS S p q=planeMap q*planeValue S+planeMap p:=by
   unfold ukS
   rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
  simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have det:M^2*k=P^2+Q*B:=by
  have h:(planeMap Ndom)^2*udG p q r=(planeMap p)^2+planeMap q*planeMap r:=by
   unfold udG
   rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have quot:M^2*U=B+Q*v^2:=by
  have h:(planeMap Ndom)^2*ud5 S q r=planeMap r+planeMap q*(planeValue S)^2:=by
   unfold ud5
   rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 have P0:0<= ord x P:=by dsimp only[P];rw[ucj];positivity
 have Q0:0<= ord x Q:=by dsimp only[Q];rw[ucj];positivity
 have B0:0<= ord x B:=by dsimp only[B];rw[ucj];positivity
 have Pv:0<= ord x (P^2*v):=umt S 2 0 p p2 x
 have Qv:0<= ord x (Q^2*v):=umt S 2 1 q q2 x
 have Bv:0<= ord x (B^2*v):=umt S 1 0 r r2 x
 have Lder:rationalDerivative M=ext (planeMap (C (Ndom.coeff 1))):=by
  dsimp only[M]
  rw[uh8,ufU,ue4.1]
 have md:rationalDerivative M≠0:=Lder.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have unit:ord x (rationalDerivative M)=0:=by rw[Lder,uiZ]
 have me1:ord x M<=1:=by have h:=ugV x mN md;clear*-h unit;omega
 let m:=max 0 (-ord x v)
 have kBound:m-2<=ord x k:=by
  have h:=uAFf (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x qN mN kN det P0 Q0 B0 Pv Qv Bv
  unfold m
  clear*-h me1
  omega
 have ma:0<=m:=le_max_left _ _
 have mq:m<=2*ord x Q:=by
  by_cases z:v=0
  ·unfold m
   rw[z,uli]
   clear*-Q0
   omega
  rw[ord_mul x (pow_ne_zero _ qN) z,ord_pow x qN] at Qv
  clear*-Q0 Qv
  unfold m
  omega
 constructor
 ·change 2*max 0 (-ord x J)<=ord x k+4/\max 0 (-ord x J)<=1+ord x Q
  by_cases jn:J=0
  ·rw[jn,uli];clear*-ma kBound Q0;omega
  have lo2: -m<=2*ord x (M*J):=by
   have qv:Q*v=0∨-(m/2)<=ord x (Q*v):=by
    by_cases z:v=0
    ·left;rw[z,mul_zero]
    right
    rw[ord_mul x qN z]
    clear*-mq
    unfold m at *
    omega
   have ll:=uhn x (show Q*v+P≠0 by rw[<-line];exact mul_ne_zero mN jn) qv
     (.inr (show -(m/2)<=ord x P by clear*-P0 ma;omega))
   rw[<-line] at ll
   clear*-ll
   omega
  rw[ord_mul x mN jn] at lo2
  clear*-ma mq kBound lo2 me1
  omega
 intro one small
 have low1:ucY D x=1:=by
  have h:=(u0v D x).2
  have l:ucY D x=0\/ucY D x=1:=by unfold ucY;split<;>simp
  clear*-h l one
  omega
 have hxLow:x∈uxJ D:=by
  by_contra h
  unfold ucY at low1
  rw[if_neg h] at low1
  omega
 obtain ⟨i,_,ix'⟩:=Finset.mem_map.mp hxLow
 have me:ord x M=1:=ulo x ⟨i,ix'.symm⟩
 have uq:Q*v^2=0\/max (-2*m) (min 0 (1+ord x J)-m)<=ord x (Q*v^2):=by
  by_cases z:v=0
  ·left;rw[z,zero_pow (by decide:2≠0),mul_zero]
  have t:Q*v=M*J+P:=by rw[line,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have qv:=mul_ne_zero qN z
  have lj:M*J=0\/1+ord x J<=ord x (M*J):=by
   by_cases b:J=0
   ·left;rw[b,mul_zero]
   right;rw[ord_mul x mN b,me]
  have b:=uhn x (show M*J+P≠0 by rw[<-t];exact qv) lj (.inr P0)
  rw[<-t,ord_mul x qN z] at b
  right
  rw[ord_mul x qN (pow_ne_zero _ z),ord_pow x z]
  clear*-b Q0
  unfold m
  omega
 have u:=uhn x (show B+Q*v^2≠0 by rw[<-quot];exact mul_ne_zero (pow_ne_zero _ mN) uN)
  (.inr B0) uq
 rw[<-quot,ord_mul x (pow_ne_zero _ mN) uN,ord_pow x mN,me] at u
 change ord x k+ord x U< -4 at small
 change -2<=ord x k+ord x U+max 0 (-ord x J)
 have mp:0<m:=by clear*-ma kBound small u;omega
 have pos:0<m->ext (planeValue S+planeMap (C 0))≠0/\
   ord x (ext (planeValue S+planeMap (C 0)))=1-ucY D x-m:=by
  intro hm
  rw[map_zero,map_zero,add_zero,low1]
  change v≠0/\ord x v=_
  unfold m at hm ⊢
  constructor
  ·intro z;rw[z,uli] at hm;omega
  omega
 have d:=uAjD S p q r qn p2 q2 r2 R T norm x 0 1 m me ma mq pos one (.inr mp)
 have vn:0<=udQ D x:=by unfold udQ;split<;>omega
 change m+1<=ord x k-4*udQ D x+2*ucY D x at d
 clear*-d vn u low1 mp small
 omega
set_option maxRecDepth 4900
set_option maxHeartbeats 3200000
namespace Data
variable (d:Data)
theorem xCj {H w:E} (norm:H/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (hn:H≠0) (ws:w^2=d.R/d.T) (wd:rationalDerivative w≠0):
    8*spatialDegree (rationalDerivative w) <=
    max (spatialDegree H-spatialDegree d.a-6291456-4*spatialDegree d.T) 15:=by
 obtain ⟨l,g,lp,ls,_,de⟩:=usP 4 (by decide)
 change l.natDegree<16 at ls
 change Ndom=l+g^16 at de
 have ln:planeMap l≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at lp;omega)
 let M:=planeMap Ndom
 have mn:M≠0:=Mn
 have ds:spatialDegree M=2097152:=by unfold M;rw[spatialDegree_algebraMap,udu];rfl
 have form:H/d.a=M^3*((w^8+M)*d.T^4):=by
  rw[norm,show 8=2*4 by rfl,pow_mul,ws,div_pow,add_mul,div_mul_cancel₀ _ (pow_ne_zero 4 d.tn)]
  unfold M;ring
 have wn:w^8+M≠0:=by intro z;exact div_ne_zero hn d.an (by rw[form,z,zero_mul,mul_zero])
 have dw:=congrArg spatialDegree form
 rw[ufz hn d.an,uc8 (pow_ne_zero _ mn) (mul_ne_zero wn (pow_ne_zero _ d.tn)),udA mn,ds,
   uc8 wn (pow_ne_zero _ d.tn),udA d.tn] at dw
 let h:=w+(planeMap g)^2
 have hd:rationalDerivative h=rationalDerivative w:=by unfold h;rw[ufR,uhJ,add_zero]
 have hz:h≠0:=by intro z;exact wd (by rw[<-hd,z,umm])
 have eq:h^8=w^8+M+planeMap l:=by
  have eq1:M=planeMap l+(planeMap g)^16:=by unfold M;rw[de,map_add,map_pow]
  unfold h
  rw[show 8=(2:ℕ)^3 by decide,add_pow_char_pow _ _ 2,<-pow_mul,eq1]
  linear_combination -planeMap l*CharTwo.two_eq_zero (R:=E)
 have lt:=ujh h (by rwa[hd])
 have lg:=ukm (show w^8+M+planeMap l≠0 by rw[<-eq];exact pow_ne_zero _ hz)
 rw[<-eq,udA hz,spatialDegree_algebraMap] at lg
 rw[hd] at lt
 clear*-dw lg lt ls
 omega
theorem jmG {D c:E} (cs:c^2=d.k)
   (link:rationalDerivative (c*d.R)=rationalDerivative D*d.R^2)
   (dn:rationalDerivative D≠0):
   2*spatialDegree (rationalDerivative D)<=spatialDegree d.k-2*spatialDegree d.R:=by
 have cn:c≠0:=by intro z;apply d.kn;rw[<-cs,z,zero_pow (by decide)]
 have h:=ujh (c*d.R) (by rw[link];exact mul_ne_zero dn (pow_ne_zero _ d.rn))
 rw[link,uc8 dn (pow_ne_zero _ d.rn),udA d.rn,uc8 cn d.rn] at h
 have eq:=congrArg spatialDegree cs
 rw[udA cn] at eq
 omega
theorem eAt75 {D c:E} (cs:c^2=d.k) (ds:D^2=d.Q*d.o)
   (link:rationalDerivative (c*d.R)=rationalDerivative D*d.R^2)
   (dn:rationalDerivative D≠0)
   {x:L} {i l:ℤ} (s:d.Site x i l):
   let e:=atX x (rationalDerivative D)
   let b:=atX x c+atX x d.R
   0<=e/\b-b%2<=2*atX x d.R+e/\
    (atX x d.Q+atX x d.o)/2-(atX x d.Q+atX x d.o)/2%2<=e:=by
 have cn:c≠0:=by intro z;apply d.kn;rw[<-cs,z,zero_pow (by decide)]
 have nn:D≠0:=by intro z;apply dn;rw[z,umm]
 have da:=congrArg (fun v=>ord x (ext v)) ds
 rw[map_pow,map_mul,ord_pow x (wg3 nn),ord_mul x (wg3 d.qn) (wg3 d.onz)] at da
 have dr:=ugV x (wg3 nn) (by rw[uh8];exact wg3 dn)
 rw[uh8] at dr
 have mr:=mul_ne_zero dn (pow_ne_zero 2 d.rn)
 have tr:=ugV x (wg3 (mul_ne_zero cn d.rn)) (by rw[uh8,link];exact wg3 mr)
 rw[uh8,link,map_mul (ext) c,map_mul (ext) (rationalDerivative D),map_pow,
   ord_mul x (wg3 cn) (wg3 d.rn),ord_mul x (wg3 dn) (pow_ne_zero _ (wg3 d.rn)),ord_pow x (wg3 d.rn)] at tr
 have hq:=s.hq
 have ho:=s.ho
 norm_num only[Nat.cast_ofNat] at tr da
 dsimp only[atX] at hq ho ⊢
 exact ⟨by omega,by omega,by omega⟩
end Data
set_option maxRecDepth 4900
set_option maxHeartbeats 3200000
namespace Data
variable (d:Data)
def wz4 (a k v r q i l:ℤ):Prop:=
 let f:=max 0 (-(a+2*r))
 (2*f<=k+4/\f<=1+q)/\
 (i=1->v< -4-> -2<=v+f)/\(l=1->0<f-> -3<=v+f)
namespace SquareE
set_option maxHeartbeats 16000000
open ugQ
private def tbl:Lean.RArray Formula:=(.branch 98 (.branch 49 (.branch 24 (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.branch 2 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 1))))))) (.branch 4 (.leaf (.le (.num 0) (.var 2))) (.branch 5 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3)))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 1))) (.neg (.var 3))))) (.branch 8 (.leaf (.le (.num 0) (.add (.var 4) (.mulL (3) (.var 1))))) (.leaf (.le (.num 0) (.add (.var 5) (.mulL (2) (.var 1))))))) (.branch 10 (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (3) (.var 1))) (.mulL (-4) (.var 3))))) (.branch 11 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.add (.neg (.num 4)) (.var 5)) (.mulL (3) (.var 1)))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 0) (.mulL (2) (.var 6))) (.neg (.var 2))) (.mulL (8) (.var 1))) (.mulL (-8) (.var 3))))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (2) (.var 1))) (.neg (.var 7))) (.mulL (-2) (.var 8))))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.add (.var 6) (.mulL (4) (.var 1))) (.mulL (-4) (.var 3))) (.var 8)))) (.leaf (.le (.num 0) (.add (.add (.num 4) (.var 5)) (.mulL (-2) (.var 8))))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 9)) (.neg (.var 8))))) (.branch 17 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL (2) (.var 10))) (.var 8))))))) (.branch 21 (.branch 19 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.add (.add (.neg (.var 0)) (.mulL (-2) (.var 10))) (.neg (.var 8)))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.add (.add (.num 3) (.var 6)) (.var 8)))))) (.leaf (.le (.num 0) (.var 9))))) (.branch 22 (.leaf (.le (.num 0) (.var 11))) (.branch 23 (.leaf (.le (.num 0) (.add (.add (.num 2) (.neg (.var 0))) (.mulL (2) (.var 11))))) (.leaf (.le (.num 0) (.var 7)))))))) (.branch 36 (.branch 30 (.branch 27 (.branch 25 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 7))))) (.branch 26 (.leaf (.le (.num 0) (.add (.add (.var 0) (.neg (.var 7))) (.mulL (-2) (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.neg (.var 0)) (.var 7)) (.mulL (2) (.var 12))))))) (.branch 28 (.leaf (.le (.num 0) (.add (.var 5) (.mulL (-2) (.var 13))))) (.branch 29 (.leaf (.le (.num 0) (.add (.neg (.var 5)) (.mulL (2) (.var 13))))) (.leaf (.le (.num 0) (.add (.var 9) (.mulL (-2) (.var 14)))))))) (.branch 33 (.branch 31 (.leaf (.le (.num 0) (.add (.neg (.var 9)) (.mulL (2) (.var 14))))) (.branch 32 (.leaf (.le (.num 0) (.add (.var 11) (.mulL (-2) (.var 15))))) (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.mulL (2) (.var 15))))))) (.branch 34 (.leaf (.le (.num 0) (.add (.var 6) (.mulL (-2) (.var 16))))) (.branch 35 (.leaf (.le (.num 0) (.add (.neg (.var 6)) (.mulL (2) (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.var 4) (.neg (.var 7))) (.mulL (-2) (.var 17))))))))) (.branch 42 (.branch 39 (.branch 37 (.leaf (.le (.num 0) (.add (.add (.neg (.var 4)) (.var 7)) (.mulL (2) (.var 17))))) (.branch 38 (.leaf (.le (.num 0) (.add (.add (.var 10) (.neg (.var 7))) (.mulL (-2) (.var 18))))) (.leaf (.le (.num 0) (.add (.add (.neg (.var 10)) (.var 7)) (.mulL (2) (.var 18))))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.neg (.var 11)) (.neg (.var 5))) (.var 6)) (.mulL (-2) (.var 10)))) (.le (.num 0) (.add (.add (.add (.neg (.var 9)) (.var 5)) (.mulL (-2) (.var 4))) (.var 6))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 11) (.var 5)) (.neg (.var 6))) (.mulL (2) (.var 10)))) (.le (.num 0) (.add (.add (.add (.add (.neg (.var 9)) (.var 11)) (.mulL (2) (.var 5))) (.mulL (-2) (.var 4))) (.mulL (2) (.var 10)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 9) (.neg (.var 5))) (.mulL (2) (.var 4))) (.neg (.var 6)))) (.le (.num 0) (.add (.add (.add (.add (.var 9) (.neg (.var 11))) (.mulL (-2) (.var 5))) (.mulL (2) (.var 4))) (.mulL (-2) (.var 10))))))))) (.branch 45 (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.add (.var 9) (.mulL (-2) (.var 5))) (.var 6))) (.le (.num 0) (.add (.add (.add (.add (.mulL (-2) (.var 0)) (.var 9)) (.neg (.var 5))) (.var 6)) (.mulL (-4) (.var 10)))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 9)) (.mulL (2) (.var 5))) (.neg (.var 6)))) (.le (.num 0) (.add (.add (.mulL (-2) (.var 0)) (.var 5)) (.mulL (-4) (.var 10)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 0)) (.neg (.var 9))) (.var 5)) (.neg (.var 6))) (.mulL (4) (.var 10)))) (.le (.num 0) (.add (.add (.mulL (2) (.var 0)) (.neg (.var 5))) (.mulL (4) (.var 10)))))))) (.branch 47 (.branch 46 (.leaf (.le (.num 0) (.var 19))) (.leaf (.le (.num 0) (.add (.add (.var 10) (.var 13)) (.mulL (-2) (.var 20)))))) (.branch 48 (.leaf (.le (.num 0) (.add (.add (.add (.num 1) (.neg (.var 10))) (.neg (.var 13))) (.mulL (2) (.var 20))))) (.leaf (.le (.num 0) (.add (.add (.mulL (2) (.var 10)) (.var 19)) (.mulL (-2) (.var 20))))))))))) (.branch 73 (.branch 61 (.branch 55 (.branch 52 (.branch 50 (.leaf (.le (.num 0) (.add (.add (.var 9) (.var 11)) (.mulL (-4) (.var 21))))) (.branch 51 (.leaf (.le (.num 0) (.add (.add (.add (.num 3) (.neg (.var 9))) (.neg (.var 11))) (.mulL (4) (.var 21))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-294) (.var 0))) (.mulL (-2) (.var 11))) (.mulL (-2) (.var 5))) (.mulL (-2) (.var 4))) (.mulL (-2360) (.var 6))) (.mulL (-2) (.var 10))) (.mulL (-10032) (.var 1))) (.mulL (9014) (.var 3))) (.mulL (-718) (.var 19))) (.mulL (851) (.var 7))))))) (.branch 53 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.branch 54 (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 17)))) (.le (.num 0) (.var 17))))))) (.branch 58 (.branch 56 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 18)))) (.le (.num 0) (.var 18)))) (.branch 57 (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 0)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 0))))) (.leaf (.alt (.le (.num 0) (.neg (.var 12))) (.le (.num 0) (.add (.neg (.num 1)) (.var 12))))))) (.branch 59 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 10)))) (.le (.num 0) (.var 10)))) (.branch 60 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 12)))) (.le (.num 0) (.var 12)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 20)))) (.le (.num 0) (.var 20)))))))) (.branch 67 (.branch 64 (.branch 62 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 19)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 19))))) (.branch 63 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.add (.neg (.num 1)) (.var 15))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 16)))) (.le (.num 0) (.var 16)))))) (.branch 65 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 4)) (.neg (.var 10)))) (.le (.num 0) (.add (.num 3) (.var 10))))) (.branch 66 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 20)))) (.le (.num 0) (.add (.num 1) (.var 20))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 13)))))))) (.branch 70 (.branch 68 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 1) (.var 18))))) (.branch 69 (.leaf (.alt (.le (.num 0) (.add (.num 8) (.neg (.var 0)))) (.le (.num 0) (.add (.neg (.num 9)) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 11))))))) (.branch 71 (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 12))))) (.branch 72 (.leaf (.alt (.le (.num 0) (.add (.num 7) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 8)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 4)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 3) (.var 18)))))))))) (.branch 85 (.branch 79 (.branch 76 (.branch 74 (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 11))))) (.branch 75 (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 15))))) (.leaf (.alt (.le (.num 0) (.add (.num 5) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 6)) (.var 12))))))) (.branch 77 (.leaf (.alt (.le (.num 0) (.add (.num 9) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 10)) (.var 5))))) (.branch 78 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 6)) (.neg (.var 6)))) (.le (.num 0) (.add (.num 5) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 5) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 6)) (.var 13)))))))) (.branch 82 (.branch 80 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 5)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 4) (.var 18))))) (.branch 81 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 3)) (.neg (.var 20)))) (.le (.num 0) (.add (.num 2) (.var 20))))) (.leaf (.alt (.le (.num 0) (.add (.num 16) (.neg (.var 0)))) (.le (.num 0) (.add (.neg (.num 17)) (.var 0))))))) (.branch 83 (.leaf (.alt (.le (.num 0) (.add (.num 7) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 8)) (.var 11))))) (.branch 84 (.leaf (.alt (.le (.num 0) (.add (.num 8) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 9)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 7)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 6) (.var 18))))))))) (.branch 91 (.branch 88 (.branch 86 (.leaf (.alt (.le (.num 0) (.add (.num 8) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 9)) (.var 11))))) (.branch 87 (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 15))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 5)) (.neg (.var 16)))) (.le (.num 0) (.add (.num 4) (.var 16))))))) (.branch 89 (.leaf (.alt (.le (.num 0) (.add (.num 9) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 10)) (.var 13))))) (.branch 90 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 8)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 7) (.var 18))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 11)) (.neg (.var 6)))) (.le (.num 0) (.add (.num 10) (.var 6)))))))) (.branch 94 (.branch 92 (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 13))))) (.branch 93 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 17)) (.neg (.var 10)))) (.le (.num 0) (.add (.num 16) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 9)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 8) (.var 18))))))) (.branch 96 (.branch 95 (.leaf (.alt (.le (.num 0) (.add (.num 5) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 6)) (.var 15))))) (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 9)))))) (.branch 97 (.leaf (.alt (.le (.num 0) (.add (.num 5) (.neg (.var 14)))) (.le (.num 0) (.add (.neg (.num 6)) (.var 14))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 4)) (.neg (.var 20)))) (.le (.num 0) (.add (.num 3) (.var 20)))))))))))) (.branch 147 (.branch 122 (.branch 110 (.branch 104 (.branch 101 (.branch 99 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 20)) (.neg (.var 10)))) (.le (.num 0) (.add (.num 19) (.var 10))))) (.branch 100 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 7)) (.neg (.var 16)))) (.le (.num 0) (.add (.num 6) (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.num 13) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 14)) (.var 13))))))) (.branch 102 (.leaf (.alt (.le (.num 0) (.add (.num 6) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 7)) (.var 15))))) (.branch 103 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 11)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 10) (.var 18))))) (.leaf (.alt (.le (.num 0) (.add (.num 13) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 14)) (.var 9)))))))) (.branch 107 (.branch 105 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 5)) (.neg (.var 20)))) (.le (.num 0) (.add (.num 4) (.var 20))))) (.branch 106 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 26)) (.neg (.var 10)))) (.le (.num 0) (.add (.num 25) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 16) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 17)) (.var 11))))))) (.branch 108 (.leaf (.alt (.le (.num 0) (.add (.num 8) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 9)) (.var 15))))) (.branch 109 (.leaf (.alt (.le (.num 0) (.add (.num 17) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 18)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 16) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 17)) (.var 9))))))))) (.branch 116 (.branch 113 (.branch 111 (.leaf (.alt (.le (.num 0) (.add (.num 8) (.neg (.var 14)))) (.le (.num 0) (.add (.neg (.num 9)) (.var 14))))) (.branch 112 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 14)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 13) (.var 18))))) (.leaf (.alt (.le (.num 0) (.add (.num 36) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 37)) (.var 5))))))) (.branch 114 (.leaf (.alt (.le (.num 0) (.add (.num 18) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 19)) (.var 13))))) (.branch 115 (.leaf (.alt (.le (.num 0) (.add (.num 8) (.neg (.var 21)))) (.le (.num 0) (.add (.neg (.num 9)) (.var 21))))) (.leaf (.alt (.le (.num 0) (.add (.num 37) (.neg (.var 0)))) (.le (.num 0) (.add (.neg (.num 38)) (.var 0)))))))) (.branch 119 (.branch 117 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 29)) (.neg (.var 10)))) (.le (.num 0) (.add (.num 28) (.var 10))))) (.branch 118 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 15)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 14) (.var 18))))) (.leaf (.alt (.le (.num 0) (.add (.num 19) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 20)) (.var 13))))))) (.branch 120 (.leaf (.alt (.le (.num 0) (.add (.num 19) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 20)) (.var 9))))) (.branch 121 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.leaf (.alt (.le (.num 0) (.add (.num 9) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 10)) (.var 15)))))))))) (.branch 134 (.branch 128 (.branch 125 (.branch 123 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 6)) (.neg (.var 20)))) (.le (.num 0) (.add (.num 5) (.var 20))))) (.branch 124 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 32)) (.neg (.var 10)))) (.le (.num 0) (.add (.num 31) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 11)) (.neg (.var 16)))) (.le (.num 0) (.add (.num 10) (.var 16))))))) (.branch 126 (.leaf (.alt (.le (.num 0) (.add (.num 21) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 22)) (.var 13))))) (.branch 127 (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 15))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 17)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 16) (.var 18)))))))) (.branch 131 (.branch 129 (.leaf (.alt (.le (.num 0) (.add (.num 45) (.neg (.var 0)))) (.le (.num 0) (.add (.neg (.num 46)) (.var 0))))) (.branch 130 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 35)) (.neg (.var 10)))) (.le (.num 0) (.add (.num 34) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 18)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 17) (.var 18))))))) (.branch 132 (.leaf (.alt (.le (.num 0) (.add (.num 23) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 24)) (.var 13))))) (.branch 133 (.leaf (.alt (.le (.num 0) (.add (.num 23) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 24)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 11) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 12)) (.var 15))))))))) (.branch 140 (.branch 137 (.branch 135 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 7)) (.neg (.var 20)))) (.le (.num 0) (.add (.num 6) (.var 20))))) (.branch 136 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 13)) (.neg (.var 16)))) (.le (.num 0) (.add (.num 12) (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.num 25) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 26)) (.var 13))))))) (.branch 138 (.leaf (.alt (.le (.num 0) (.add (.num 25) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 26)) (.var 9))))) (.branch 139 (.leaf (.alt (.le (.num 0) (.add (.num 12) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 13)) (.var 15))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 20)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 19) (.var 18)))))))) (.branch 143 (.branch 141 (.leaf (.alt (.le (.num 0) (.add (.num 53) (.neg (.var 0)))) (.le (.num 0) (.add (.neg (.num 54)) (.var 0))))) (.branch 142 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 8)) (.neg (.var 20)))) (.le (.num 0) (.add (.num 7) (.var 20))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 22)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 21) (.var 18))))))) (.branch 145 (.branch 144 (.leaf (.alt (.le (.num 0) (.add (.num 28) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 29)) (.var 11))))) (.leaf (.alt (.le (.num 0) (.add (.num 14) (.neg (.var 15)))) (.le (.num 0) (.add (.neg (.num 15)) (.var 15)))))) (.branch 146 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 15)) (.neg (.var 16)))) (.le (.num 0) (.add (.num 14) (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.num 29) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 30)) (.var 13))))))))))) (.branch 172 (.branch 159 (.branch 153 (.branch 150 (.branch 148 (.leaf (.alt (.le (.num 0) (.add (.num 29) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 30)) (.var 9))))) (.branch 149 (.leaf (.alt (.le (.num 0) (.add (.num 74) (.neg (.var 19)))) (.le (.num 0) (.add (.neg (.num 75)) (.var 19))))) (.leaf (.alt (.le (.num 0) (.add (.num 60) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 61)) (.var 5))))))) (.branch 151 (.leaf (.alt (.le (.num 0) (.add (.num 30) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 31)) (.var 13))))) (.branch 152 (.leaf (.alt (.le (.num 0) (.add (.num 30) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 31)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 15) (.neg (.var 14)))) (.le (.num 0) (.add (.neg (.num 16)) (.var 14)))))))) (.branch 156 (.branch 154 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 49)) (.neg (.var 10)))) (.le (.num 0) (.add (.num 48) (.var 10))))) (.branch 155 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 25)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 24) (.var 18))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 17)) (.neg (.var 16)))) (.le (.num 0) (.add (.num 16) (.var 16))))))) (.branch 157 (.leaf (.alt (.le (.num 0) (.add (.num 33) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 34)) (.var 13))))) (.branch 158 (.leaf (.alt (.le (.num 0) (.add (.num 33) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 34)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 33) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 34)) (.var 11))))))))) (.branch 165 (.branch 162 (.branch 160 (.leaf (.alt (.le (.num 0) (.add (.num 68) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 69)) (.var 5))))) (.branch 161 (.leaf (.alt (.le (.num 0) (.add (.num 34) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 35)) (.var 13))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 27)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 26) (.var 18))))))) (.branch 163 (.leaf (.alt (.le (.num 0) (.add (.num 17) (.neg (.var 14)))) (.le (.num 0) (.add (.neg (.num 18)) (.var 14))))) (.branch 164 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 28)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 27) (.var 18))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 19)) (.neg (.var 16)))) (.le (.num 0) (.add (.num 18) (.var 16)))))))) (.branch 168 (.branch 166 (.leaf (.alt (.le (.num 0) (.add (.num 37) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 38)) (.var 13))))) (.branch 167 (.leaf (.alt (.le (.num 0) (.add (.num 37) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 38)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 38) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 39)) (.var 13))))))) (.branch 170 (.branch 169 (.leaf (.alt (.le (.num 0) (.add (.num 38) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 39)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 19) (.neg (.var 14)))) (.le (.num 0) (.add (.neg (.num 20)) (.var 14)))))) (.branch 171 (.leaf (.alt (.le (.num 0) (.add (.num 40) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 41)) (.var 13))))) (.leaf (.alt (.le (.num 0) (.add (.num 40) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 41)) (.var 9)))))))))) (.branch 184 (.branch 178 (.branch 175 (.branch 173 (.leaf (.alt (.le (.num 0) (.add (.num 16) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 17)) (.var 12))))) (.branch 174 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 8)) (.neg (.var 16)))) (.le (.num 0) (.add (.num 7) (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.num 13) (.neg (.var 0)))) (.le (.num 0) (.add (.neg (.num 14)) (.var 0))))))) (.branch 176 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 4)) (.neg (.var 16)))) (.le (.num 0) (.add (.num 3) (.var 16))))) (.branch 177 (.leaf (.alt (.le (.num 0) (.add (.num 6) (.neg (.var 19)))) (.le (.num 0) (.add (.neg (.num 7)) (.var 19))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 3)) (.neg (.var 6)))) (.le (.num 0) (.add (.num 2) (.var 6)))))))) (.branch 181 (.branch 179 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 16)))) (.le (.num 0) (.add (.num 1) (.var 16))))) (.branch 180 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 10)))) (.le (.num 0) (.add (.num 1) (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14))))))) (.branch 182 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 12))))) (.branch 183 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 10)) (.neg (.var 16)))) (.le (.num 0) (.add (.num 9) (.var 16))))) (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 14)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 14))))))))) (.branch 190 (.branch 187 (.branch 185 (.leaf (.alt (.le (.num 0) (.add (.num 6) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 7)) (.var 11))))) (.branch 186 (.leaf (.alt (.le (.num 0) (.add (.num 7) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 8)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 17)))) (.le (.num 0) (.add (.num 1) (.var 17))))))) (.branch 188 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.add (.neg (.num 1)) (.var 9))))) (.branch 189 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 12)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 11) (.var 18))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 21)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 20) (.var 18)))))))) (.branch 193 (.branch 191 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 6)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 5) (.var 18))))) (.branch 192 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 3)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 2) (.var 18))))) (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 14)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 14))))))) (.branch 195 (.branch 194 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 10)) (.neg (.var 10)))) (.le (.num 0) (.add (.num 9) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 6)) (.neg (.var 16)))) (.le (.num 0) (.add (.num 5) (.var 16)))))) (.branch 196 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 13)))) (.le (.num 0) (.var 13))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 18 (.step 52 (.sum 23 13 0x1180680018cc59d16800a1537782400184526906848e0c0014160028200050386aa04001406) (.step 39 (.step 10 (.step 43 (.step 53 (.step 54 (.sum 13 5 0x106cc353121860c0e) (.step 55 (.step 40 (.step 56 (.step 57 (.sum 14 7 0x107281b944c30d1c302090c22) (.sum 13 4 0x83921c10d0c32)) (.sum 23 13 0x930700040dc0081b00063316745a0020a000513000a231a9c3093a0492750686ca04124402)) (.sum 23 17 0x51c06e5a00d8003198b3a3016745e1670a02ca13947226168446167870b3f0c059e1447c824126844fa7068fa80a3f2402)) (.sum 26 14 0x93981b915c868000319816745a127415893904e49cd12893a42a12750a0126420024d061197014000504926f402))) (.sum 24 13 0x49006a0014662ce45a09385612504e35343012742a093c289cc8241264228a6c1a094014002412)) (.step 42 (.step 40 (.step 58 (.step 57 (.sum 13 6 0x20e907261a30c1048c22) (.sum 23 15 0xa381c8006331674602ce8bc168158008280b3c3828e86418b0c24e81249d41a0b38200050386ca0406e402)) (.sum 25 12 0xdd403a20841a00018cc16745a24e82b127013893a854002c229c9610272b06232e028001412)) (.step 58 (.step 54 (.sum 24 14 0x24e0747a806c0014662ce45a49d05649d05449d05049b04e3d4448727430a60024a604228cdc12442c0e) (.sum 26 14 0xdd41d24ee06c35ea1a0001c6610d516849d05424e814093704e49dd11849d42806e40901b9422d344053ac8402)) (.sum 25 12 0xdd403a20841a00018cc16745a24e82b127013893a854002c229c9610272b06232e028001412))) (.step 40 (.step 55 (.step 57 (.sum 14 7 0x107281b944c30d1c302090c22) (.sum 23 15 0xa381c8006331674602ce8bc168158008280b3c3828e86418b0c24e81249d41a0b38200050386ca0406e402)) (.sum 26 13 0x375a06e8f381a0000c66059d16849d0561270139bad44a12750a9395420272b0611970140005048002c00)) (.step 58 (.step 54 (.sum 24 13 0x24e0747a806c0014662ce45a49d05449d05049b04e3d4448727430a60024a604228cdc12442c0e) (.sum 26 16 0x14701d154606c1d401a00014660b391802ce45e0fa6150550850153a138aa3446059d0e016742823e40908f94228cd8052730402)) (.sum 25 12 0xdd403a20841a00018cc16745a24e82b127013893a854002c229c9610272b06232e028001412))))) (.sum 22 14 0x31996746059d178b304e2cf0e116c302d10aac3024fa50689341859e050014125af03087c0a)) (.step 40 (.step 54 (.step 53 (.sum 13 5 0x106cc353121860c0e) (.step 59 (.sum 13 4 0x83b30d1860c00) (.sum 23 14 0x9283b12306a0018cc59d16800827092c3222e8600050a800a1449b82400184526d06801a070d1408))) (.step 42 (.sum 25 14 0x2a0e0d83fc868001a3321a91692700a80030509398272a0f11800685493b4283722100dc90634d1825f72c02) (.step 10 (.sum 25 13 0x93c06c1c403400031982ce8b424e854000828093a13893c88c37582424e611024f062336029271402) (.sum 24 16 0x1b206c00246659c46059c45e5c38545c384e0d94462ce4380b543000442a5740248bb4226e941a5184182d2014ab2412)))) (.step 54 (.step 53 (.sum 13 5 0x106cc353121860c0e) (.step 59 (.sum 13 4 0x83b30d1860c00) (.sum 23 14 0x9283b12306a0018cc59d16800827092c3222e8600050a800a1449b82400184526d06801a070d1408))) (.step 42 (.sum 25 14 0x2a0e0d83fc868001a3321a91692700a80030509380272a0f11800685493b4283722100dc90634d1825f72c02) (.step 10 (.sum 25 13 0x93c06c1c403400031982ce8b424e854000828093613893c88c37582424e611024f062336029271402) (.sum 24 16 0x1b206c00246659c46059c45e5c38545c384e0d94462ce4380b543000442a5740248bb4226e941a5184182d2014ab2412))))))) (.step 40 (.step 44 (.step 60 (.step 53 (.step 55 (.step 52 (.step 61 (.sum 25 16 0x47c83d5c381ba73e0d4d3086800063329811814c08bc5300580008282e1d130a608705304284e6812273506800281d599408) (.step 56 (.sum 15 7 0x61c2037106a30d09130a110c18) (.step 62 (.sum 14 4 0x81f08705100c2c) (.step 63 (.step 39 (.step 64 (.step 65 (.sum 23 15 0xde020a928351a98680018cc59d18191a2f2638581a209c6470e034a163cb0244c783d8bb06800a0771f408) (.sum 25 16 0xaf50410f5c202ce40f89f9068001a3321a91805168b89f38585998272ce50f828b86d0750244f9e0f69a306800c81cbdc402)) (.sum 15 12 0x2100c1f883e606a10b02138e220c3e20483078e0d6408)) (.step 41 (.step 66 (.sum 15 10 0x842207ea0d42138a220c38183c3068a072408) (.step 42 (.sum 24 15 0xd130847ac07e00407c2ce07a12507035306800146600085868785468704e3d644400243e689c368cdc12442c0e) (.step 67 (.step 65 (.step 68 (.sum 25 15 0x9cc222800104e2206a1a9834000519859c8c0cce45e0e682c1270138cce87000142c334a0f19a50684c98246d5c0e) (.step 69 (.sum 13 3 0x4229110c2c) (.step 70 (.sum 13 4 0x84622210d0c34) (.step 71 (.sum 23 16 0x50011d4602300104542206a18e0d0005199672302ce45e1660a9270138b3a1c28c4327d283cfa506a72609455c0e) (.step 72 (.step 73 (.sum 15 8 0x612502408351868489870b0a110c18) (.step 74 (.sum 13 3 0x4251124c40) (.step 75 (.sum 15 8 0x612d02408353068489870d0a110c18) (.step 76 (.sum 23 17 0x280098a3012c010252110350c70680028ccb391816722f0b305493809c0090f8b3a1c28c4327d283cfa506a72609455c0e) (.step 77 (.step 78 (.sum 16 9 0x209c209a906a0854184e14381422141e340e) (.step 79 (.step 80 (.step 81 (.sum 25 15 0x9cc28a800140e2206a1a9834000519859c8c0cce45e0e682c1270138cce87000142c334a0f19a50684c98246d5c0e) (.step 82 (.sum 13 3 0x4291144c2c) (.step 83 (.sum 13 4 0x85322890d0c34) (.step 84 (.step 85 (.sum 15 8 0x615502a08351868489870b0a110c18) (.step 86 (.sum 13 3 0x42b1154c40) (.step 87 (.step 88 (.sum 16 10 0x20b040ae906a0854184e244414381422141e340e) (.step 89 (.step 90 (.step 91 (.sum 16 9 0x20b620b4906a0854184e14381422141e340e) (.step 92 (.step 93 (.step 94 (.sum 15 9 0x60bc817441a8c34244c688070b0a110c18) (.step 95 (.sum 24 17 0xb370be0040bca300ba3ab0b686b0680014662ce4602ce45e06b85400105251844c00243e06ec361fd422acac1e8cdc1a3fa402) (.step 96 (.sum 13 3 0x430117cc3c) (.step 97 (.step 98 (.step 99 (.step 100 (.sum 16 10 0x20c840c6906a0854184e244414381422141e340e) (.step 101 (.sum 15 10 0x306520c8818441a922f3440185c70b0a110c18) (.step 102 (.step 103 (.sum 13 8 0xc67432218c85462230da84541e) (.step 104 (.step 105 (.step 106 (.sum 14 7 0x30d4834906a30b9c2c5088c18) (.step 107 (.sum 13 3 0x43591a8c40) (.step 108 (.sum 14 7 0x30d8834906a41a1c345088c18) (.step 109 (.sum 23 17 0x5000daa301b00103586383400146659c8c0b391782202a1ad04e00487c59d0e1462190de024cd283dd1d068c36091d5c0e) (.step 110 (.sum 13 3 0x43711b4c3c) (.step 111 (.step 112 (.sum 25 17 0x8f50e051806f52f03700081ad39806a435834000519859c8c02ce45e04982c272c138a3089800243e52f21d059d0e119b824acac0e) (.step 113 (.sum 13 3 0x43891c0c38) (.step 115 (.sum 15 7 0x639a06f106a30d09130a110c18) (.step 116 (.step 117 (.step 118 (.sum 24 16 0x78d0eca340ea93c06a86d0680014662ce4602ce45e09385849c04e51a44c52dc3800142c52fc1e52fc1a39e41259c40e) (.step 119 (.step 120 (.sum 25 15 0x466c3c152c1dcaa30ec03183400031982ce8c016745e24e42a000214893c86c000c2c44321117e507828d83110b402) (.sum 24 17 0xb010f00340ea476868001c6643546043545e10605432384e01a44c21ac38001c2c21dc1e35dc1a0a0418326c1664a412326c06)) (.step 121 (.sum 15 9 0x60f281d441a8c34244c688070b0a110c18) (.step 122 (.step 123 (.step 124 (.step 125 (.sum 16 10 0x20fa40f8906a0854184e244414381422141e340e) (.step 127 (.step 128 (.sum 15 7 0x640207f106a30d09130a110c18) (.step 129 (.step 130 (.step 131 (.sum 24 16 0x78d106a3410493c06a86d0680014662ce4602ce45e09385849c04e51a44c52dc3800142c52fc1e52fc1a39e41259c40e) (.step 132 (.sum 23 16 0x722210eac418aa83400146659c8c0b391783642a06ec360028582340919260f7adc1a3fc83023d0580120908f406) (.step 133 (.sum 15 9 0x610a820841a8c34244c688070b0a110c18) (.step 134 (.step 135 (.step 136 (.sum 16 10 0x2110410e906a0854184e244414381422141e340e) (.step 120 (.step 137 (.sum 13 8 0xc89444221c85462230da84541e) (.step 139 (.step 140 (.sum 15 7 0x646208b106a30d09130a110c18) (.step 141 (.step 142 (.step 143 (.sum 15 8 0x623d04708351868489870b0a110c18) (.step 144 (.sum 13 3 0x448123cc40) (.step 145 (.step 146 (.sum 16 10 0x21244122906a0854184e244414381422141e340e) (.step 147 (.sum 13 8 0xc93449224485462230da84541e) (.step 148 (.sum 23 17 0x1511286f524c02048353034002466dda8c1bb51789842a4ab04e00887cddb0e089c12113c1ab8182d41b04a29e075c0c06) (.step 149 (.sum 24 14 0x6ed12a2ce1286ef126004120b9506a3530680014660008586ee84e00243e125416683c1275bc0e125406) (.step 150 (.sum 13 3 0x44b1254c38) (.step 151 (.sum 25 15 0x2a584b954625919b0f003183400031982ce8c016745e24e42a000214893c86c000c2c44321117e507828d83110b402) (.step 152 (.sum 13 3 0x44c125cc3c) (.step 153 (.step 154 (.step 155 (.step 156 (.sum 16 10 0x21384136906a0854184e244414381422141e340e) (.step 157 (.sum 13 8 0xc9d44e226c85462230da84541e) (.step 158 (.sum 23 16 0xad82780104eace09c3f78680048cd671182ce22f0688540d909cae10b0fd81275841a55d8314870586ea07521c06) (.step 159 (.sum 22 15 0x15113e0084f2ba13a7101ab5306800519ace460b39178b3054db413967438a3105bb5c12c9b03a8c406) (.step 160 (.sum 13 3 0x450127cc38) (.step 161 (.step 162 (.sum 25 17 0x131414451a0a107f45010da0d00014661672300b391780d509c51a44c4c521e01a30e00028581274224fa60f23370681ae81c175402) (.step 163 (.step 164 (.step 165 (.sum 16 10 0x214a4148906a0854184e244414381422141e340e) (.step 166 (.sum 13 8 0xca6452a29085462230da84541e) (.step 167 (.sum 22 15 0x29e14eae0531c006ad4c1a001466b39182ce45e2cc1536b04ead90e00142ca3505bb3c12c9303a8d406) (.step 168 (.sum 25 15 0x2a5854154629d19b0f003183400031982ce8c016745e24e42a000214893c86c000c2c44321117e507828d83110b402) (.step 169 (.sum 13 3 0x45492a0c3c) (.step 170 (.sum 23 16 0x53c2a95c0548e00353530680028ccb391816722f0b30546d609cae10e95b21c00142c51a82cecf0499260728d406) (.step 171 (.sum 24 15 0x42115643b1541200f00c60680014662ce4602ce45e0b38540010520b6c3600142c00142236cc1e885c1a28d418) (.sum 22 16 0x6855b5306800519ace460b39178440546b4139674380050b0de02453d07a2d41aa3505986c1275703a8d406)))))))) (.sum 24 17 0x78d14851a146b6f0f0436868000c6616746016745e0b485828d44c3c6c420b3c38000c2c0d58240b4c1e18a41a001412d6d402)) (.sum 24 18 0x53c14687614475b06800346686a46086a45e0cc05450704e29e44a43b43a43543800342c3e90243e941a8f6416493c12580c0e8f6406))) (.sum 25 17 0x15d01428760a000304f01d90d000646686a230435117827f0a813f84e57422500310d96b2049b9441a40ee0c327b05851681cc9ec06))))))) (.sum 24 17 0x78d13651a134b6f0f0436868000c6616746016745e0b485828d44c3c6c420b3c38000c2c0d58240b4c1e18a41a001412d6d402)) (.sum 13 4 0x89a24c9894c2e)) (.sum 24 17 0x29e1328761309f906800346686a46086a45e0cc05450704e43b43a43543800342c3e90243e941a8f6416493c12580c0e8f6406))))))))) (.sum 24 18 0x78c12200212051811cb6d0f0435868000c6616746016745e04985806b04e28c44c3c644200143e0b3c380b4c1e0b4c1a0d7412e41402)))) (.sum 24 16 0x4e611cf1a11a93c06a0e00680014662ce460a5b45e09385849c04e27344a52dc3800142c52fc1e52fc1a39e41259c40e)) (.sum 24 15 0xb3811a17f1180041123f786800246659c46006885406c84e00242c4c9024a2641a2aec183bac160dd40e3bac06))) (.sum 13 6 0x222c9108863179894c2e))) (.sum 22 17 0x1a10ef7c3c1a98680031996746059d1783c0543c21380d4442cf0e000c2c0ec090b4c1e3bf06946c1678904946c06))) (.sum 24 16 0x8c510ea3410c1ef9083530680014662ce4607e845e3f6058462c423f443800142c6c5024206c1e8cbc1a0024123fc402)) (.sum 26 18 0x86a043001810a0060418bd810447021a0006466435118013f85404fe1385ec44c00310f800c4362d64091b9441a2077060c9ec160a2d038c9ec06))))) (.sum 13 4 0x8822409894c2e)) (.sum 25 15 0x7d2040a97c2005a40fa3530340009198b388c059c45e03542a01aa13800886c00242c8cd812466d0681b281c569402))) (.sum 13 6 0x21fc8fa87a3179894c2e))) (.sum 25 16 0xb3807c0f7c3dadbc1e89f9068001a3321a91827b28bc9f285859c22127b30e00068590700244f960f698b06800c824bf4402)) (.sum 26 15 0xcd20f68f503d00040f229783b939806a0d4c1a00014660b391814b845e024c1609cb04e00090f8a5c4382337048acac0e)) (.sum 25 18 0x21a81e800c0f200607617b03a8c140d00034664352300dd81506ec09c2f644c00321f00190d9b948346e54181bca0b16b304828b81c379406))))) (.sum 13 4 0x87523a1894c2e)) (.sum 25 15 0x7d203a297c1cc5a40e23530340009198b388c059c45e03542a01aa13800886c00242c8cd812466d0681b281c569402))))) (.sum 25 19 0x66903785a41b91ea0d800206b000519859c8c02ce45e02202a06b41399a489400243e0b4a1d059d0e11ea86527442e3a38121d1d06830d8241d5c0e))))))) (.step 172 (.sum 25 16 0x2730ac5000341c440d45c6068000a330b3918199c8bc1cd05824e027199d0e04e686800142c334a0f19a50684c98246d5c0e) (.sum 24 16 0xf1a158a000d20014662ce4602ce45e0440541ad04e16743878d43243a42e00142c5de02416941e74741a186c121d5c0e))) (.step 173 (.sum 23 16 0x60c2b5690340798353530680028ccb391800222e1678542cf09c60d1100121b00142c7ec82c387048f7e073f6406) (.step 120 (.sum 25 17 0x93c15a8cd8780b3834000219c7260cc00106514321a00018cc167460000c2c000214872689849e442000a1f0181088060831338402) (.sum 23 16 0xf7c1e1670341810630f106a6a60d0005199672301668542d109c60511000a1600241e004834fd105969a093f4406))))) (.sum 13 6 0x21988c88613179894c2e)))) (.sum 25 16 0xb380630f7c312dbc1849f9068001a3321a91827b28bc1ba85841c0272ce11093d987000342c4f960f27cb06a0ec825c64402)) (.sum 26 16 0x33483123d40c252f03000040bc4e601a835306800051982ce46052e1178093058272c13800243e29790e8a5c4382337048acac0e)) (.sum 24 18 0xb380c20080c00080bc3f80ba5f386800246659c46006885406c84e1fc44c00443e00443a3cb02492841a2aec18439c160dd40e439c06))))) (.sum 13 4 0x85d22e1894c2e)) (.sum 16 9 0x20b830b4b06a1854184e142e24221418340e))) (.step 120 (.sum 26 17 0x34d10f039a42d0f480b20c5c2c00060ac32821a0001c6610d518043545e024e1600018521e9113000343e023d0e0092422024907bac8402) (.sum 22 17 0x3df0f00682b98c0680031996746059d178598544381380d4442cf0e000c2c2d3078efc1a0770612941687504929406))) (.sum 13 6 0x21648b08503179894c2e))) (.sum 24 18 0x77a0ae0040ac2920a879e0a049c0680014662ce46069d45e0930582bd84e14944c3bd44200243e34ec38350c1e350c1a57d412977402)))) (.sum 25 17 0x14000a878c05300082900028cc2ce46016722f011015035a09ca0044a0b3a1c1e310c9c7285c5de0240b4a0f1d1d06830d8241d5c0e))))) (.step 174 (.sum 15 7 0x657204f106a30d09130a110c18) (.step 175 (.sum 23 16 0x60c2bd690280798353530680028ccb391800222e1678542cf09c60d1100121b00142c7ec82c387048f7e073f6406) (.step 120 (.sum 24 15 0x66715e1fa15cbf10f02ce0a01a9868000c6616746000104e333c42000c2c16682400141e167c1a003412df1402) (.sum 23 15 0x1ef83c2ce05018109a1e20d4d4c1a000a332ce4602cd0a85a213800a1600241e004834fd105969a093f4406))))) (.sum 13 6 0x213c89c8413179894c2e))) (.step 120 (.sum 25 16 0x7658780fa426816913028c09600104a018e1a00018cc1674600b3a2f00050f816787014643205981202cd0680028250c9402) (.sum 22 16 0xf7c3c0340826161a000c6659d1818145e14c1511484e3030e000c2c30707909c1a09106115c168a904915c06))))))) (.sum 26 17 0x3e900900b4823a97808c0010228002466167118059c45e01aa15006a84e7d211282ce43852f10cad5e42e466c09119b41a0365038569402)))))) (.step 176 (.step 177 (.sum 16 11 0x316211602082b06a14601854184e142e24221418340e) (.step 120 (.sum 26 16 0x376858b4d10f055d821886a08200181f0f28868000719843546000121600018522aed13000343e048508800341e023d0639aa402) (.sum 16 12 0x1160c0f02082607eb06a14600854084e3444141614121406))) (.step 178 (.sum 23 16 0x60c2c9690208798353530680028ccb391800222e1678542cf09c60d1100121b00142c7ec82c387048f7e073f6406) (.step 120 (.sum 25 15 0x375859059c2c19f20f000203e08b81a00028cc000858000c271bad10800487c00241e12620d049506000a825ba7402) (.sum 23 16 0xf7c1e16702098103f0f106a6a60d0005199672301668542d109c60511000a1600241e004834fd105969a093f4406))))) (.sum 13 6 0x210c88483c3179894c2e)))) (.step 66 (.sum 15 10 0x842207ea0d42138a220c38183c3068a072408) (.step 65 (.sum 23 15 0x1bc02095a0353530680028ccb391832322f0fc0583440a55b413991a1c0d242c98e83d31d06a03609391c0e) (.sum 24 17 0x14908459c08206c07e7ea07c3530680014662ce4600930583f30526b084e0364443f543e0a4c36350c1e350c1a57d412977402))))) (.sum 25 17 0xdab07e00403e32a81e03db0e06a606800123316711817e28bc5fc85836ae2100110f8bf1870b9a8242fe60f465d0680088247f8402))))) (.step 41 (.step 57 (.sum 15 8 0x60e501b8835244c3868d0c0a110c18) (.step 54 (.sum 13 5 0x106cc353121860c0e) (.step 179 (.step 61 (.sum 25 16 0x5c38b323e41e80040d939c06a00063329811814c08bc5300580008280005118a608701a8c30298214273409139a835599408) (.step 62 (.sum 15 8 0x42cd81f08350868688070b0a110c18) (.step 42 (.sum 23 14 0x938b316707a0040d90301a8006332980585300a800414000a231a8c3093a0492750694c2080d9408) (.step 63 (.step 64 (.step 65 (.step 66 (.sum 15 10 0x842207ec0d42160a220c3820483078e0d6408) (.step 69 (.step 72 (.sum 15 8 0x8120c228835244c386070b0a110c18) (.sum 15 14 0x1048108ac10581a8834345e10b04140a251c3820483078e0d6408)) (.step 39 (.sum 23 16 0x28e1140302100103619206a0018cc59d180b3a2f1f485828c09c00511856e1c1a8c306ac0487d307aa560d38f408) (.step 73 (.step 70 (.sum 25 17 0x4e808c0010455000209b560d810e868000a330b3918199c8bc1cd05824e0271b57118cce870274434334a0f19a50684c982465ec02) (.sum 13 5 0x109284621a1864c2c)) (.step 74 (.sum 13 3 0x4251124c40) (.step 79 (.step 75 (.sum 15 8 0x813cc258835244c3868d0c0a110c18) (.step 80 (.step 85 (.sum 25 16 0x2730555000281b560d8382868000a330b3918199c8bc1cd05824e0271b57118cce87027442c334a0f19a50684c982465ec02) (.step 86 (.sum 13 3 0x42b1154c40) (.step 89 (.step 87 (.step 94 (.sum 14 13 0x20bc82ba06c41a9868215084e51194445100c2c5088c18) (.step 97 (.step 96 (.sum 24 18 0xa300c24e80c00040bc8c306c10e8680014662ce4607e645e09305836204e461c4600243e27443c3f343866941e66941a264c1265ec02) (.step 101 (.sum 15 13 0x40ca81848301036106848bc21604271446488050e8a1c142c) (.step 102 (.step 99 (.step 104 (.step 105 (.step 106 (.sum 14 7 0x30d4834906a21a1c2c5088c18) (.step 107 (.sum 13 3 0x43591a8c40) (.step 111 (.step 108 (.sum 15 8 0x81bcc360835244c3868d0c0a110c18) (.step 110 (.sum 24 19 0xa000dc5180d80040d63ab06c10e8680014662ce4602ce45e16904e1d5c4600243e50043c16743828c43216602466941e7cf41a0fec124f8c02) (.step 113 (.sum 25 19 0x3348389f481b85180d800206b41f41b0eef0d00014661672300b39178fa409c83ec4600121f1f490e8fa087028c4320b30120599068ecf824b61c02) (.step 120 (.sum 25 16 0x8cd878003438952c0d84e8068000633059d1802ce8bc1f7054152827152d11815a870000c2c19da1102b907828d83110b402) (.sum 22 16 0xeac3c01a0dc8781a800c6659d1816745e1661510e04e0350e8b3c3818d0c000c2c29f07b34c1a51b0621d412))))) (.sum 13 4 0x86f23490d0c4a)))) (.sum 24 16 0x2730d2f1a0d0b3806c2490680014662ce460a5b45e09385849c04e59c44652dc3800142c52fc1e52fc1a39e412798402)) (.sum 23 16 0xb381a0c08319ef83630a86a5210d0005199672301668542d109c7bf118c0a2200142c00483dfa9069fa20c0e3c12)) (.step 100 (.sum 24 18 0xa300cc0040ca3cf0c877a0c60014662ce4602ce45e35085851844c3bd44200243e34ec3886b43057b024350c1e8cbc1a0024123fc402) (.step 120 (.sum 26 18 0xd3443c0d000cc001832843b0c86eb8318001c6610d518043545e00061600018521a01130dd7442000d0f80034362bab0c012442202490639a4402) (.sum 22 15 0x3df0f00d030a2b06a0031996746060517853054452138c0c381c10c000c2c30707b34c1a4e70622a412)))) (.sum 26 18 0x66903300040ca8f503094bc0c056541b144986800051982ce46052e1178093058272c138cd244a2b2b11800243e29790e8a5c4382337048cc7c02)))) (.sum 23 17 0x59c0c2008178bf82b9ed83630686a51b0d0005199672301668542d109c7b7118bfa2200243e00483dfa1069f9a0c0e5c12))) (.step 88 (.sum 24 18 0xa300b23cf0b077a0ae0040ac0014662ce4602ce45e0930582bd84e51844c3bd44200243e34ec3886b430350c1e350c1a57d412977402) (.step 120 (.sum 26 18 0xd3443c0d000b210ec2c1bae0ae00182b0001c6610d518043545e00061600018521a01130dd7442000d0f80034362bab0c012442202490639a4402) (.sum 22 15 0x3df0f00d02822b06a0031996746060517853054452138c0c381c10c000c2c30707b34c1a4e70622a412)))) (.sum 24 18 0x4e80b20040acf180a0b3706c4bc8680014662ce460a5a45e09305849c04e27444a59bc4600243e52d43852f41e52f41a39ec12798c02)))) (.step 120 (.sum 26 17 0x23360f0167028017f096001025127806c27701a00014660b3918049b054127413893c44600090f80bfc3219a508800241e0ccf0620c9402) (.sum 22 15 0x3df0f00d020a2b06a0031996746060517853054452138c0c381c10c000c2c30707b34c1a4e70622a412)))) (.step 70 (.sum 25 18 0x81284e808ca0004136ac1b021d0d0001466167230333917839a0b049c04e36ae2300090f8cce870274434334a0f19a50684c982465ec02) (.sum 25 19 0x5000278008128f1808c1d5836403a1a00028cc2ce46016722f05a41394008941d5c4600121f059d0e0f188646660240b4a0f1f3d0681fd8244f8c02)))))))) (.step 39 (.step 120 (.sum 25 16 0x8cd878550820872610093a07c00103600031982ce8c093a45c24e027000511893a87c49d4360bbe180189088062831336402) (.sum 25 15 0x4ebc3c059c10496907e8d883500031982ce8c03f50581fa02712d31103538601fac2c2ae4120fd50792a3834001412)) (.step 120 (.sum 26 16 0x8cd83c059c0820c081f957a06c2d781a00014660b3918055b8541576138abd446060511000142c1fa908800241e0fd1061f48402) (.sum 24 15 0x7be0f059c08230207e8d906a0a10680014662ce46016685416884e18144400142c00241e7ea41a3f44182d3412)))) (.sum 15 9 0x108060fdc1a84341c441048706860c6408)) (.step 10 (.sum 25 13 0xc516649d03f059c1e80040d8000c66000828000511893a884177c3003121100c5062336029336402) (.step 120 (.sum 26 17 0x34d10f06eb81f800607c34001e0001c6610d5180ab545e0006160001852375d10800343e156b0e046ac300491088092418157605298bc02) (.sum 23 15 0xf7c3c01a03c45406a0018cc59d180c0a2f0c18581818701c10c00061622902418383d5770689ce0c001412))))))) (.sum 13 6 0x22cd07243430c9048c20)))) (.step 57 (.sum 15 8 0x60e501b8835244c3868d0c0a110c18) (.step 54 (.sum 13 5 0x106cc353121860c0e) (.step 179 (.step 61 (.sum 25 16 0x5c38b323e41e80040d939c06a00063329811814c08bc5300580008280005118a608701a8c30298214273409139a835599408) (.step 63 (.step 39 (.step 62 (.sum 15 8 0x42cd81f08350868688070b0a110c18) (.step 65 (.step 66 (.sum 15 10 0x842207ec0d42160a220c3820483078e0d6408) (.step 69 (.step 72 (.sum 15 9 0x409051142160427244c486070b06110c1e) (.sum 15 14 0x1048108ac10581a8834345e10b04140a251c3820483078e0d6408)) (.sum 23 16 0x28e1140302100103619206a0018cc59d180b3a2f1f485828c09c00511856e1c1a8c306ac0487d307aa560d38f408))) (.step 64 (.step 120 (.sum 25 16 0x8cd878550820872610093a07c00103600031982ce8c093a45c24e027000511893a87c49d4360bbe180189088062831336402) (.sum 25 15 0x4ebc3c059c10496907e8d883500031982ce8c03f50581fa02712d31103538601fac2c2ae4120fd50792a3834001412)) (.sum 15 9 0x108060fdc1a84341c441048706860c6408)))) (.step 65 (.sum 24 16 0x6f008272306c03e8680014662ce46064645e0fc0581a205256d04e391c463234380d242c4c741e4c741a406c12800c02) (.sum 26 17 0x1254082c1381fae7a06c425c1a0002466167118038e45c17fa16135e0527bea13973d446609d1101c743626c50b119b41e466d0687f4402))) (.step 10 (.sum 25 13 0xc516649d03f059c1e80040d8000c66000828000511893a884177c3003121100c5062336029336402) (.step 120 (.sum 27 16 0xd3441e0dd581f8d0003c000346610d48c055a917800182c000305237568842ad50e0469e180004c2c0496844049706055f00a530b402) (.sum 23 15 0xf7c3c01a03c45406a0018cc59d180c0a2f0c18581818701c10c00061622902418383d5770689ce0c001412))))) (.sum 13 6 0x22cd07243430c9048c20)))))) (.sum 14 8 0x81e206e41a945e5128c3850b8c10)) (.step 19 (.sum 12 2 0x86a826) (.step 19 (.step 55 (.sum 23 13 0x24a06e2460d4003198b3a2d12544c59d8600050aa9781309342293883400504000a070d5408) (.sum 23 14 0x35303724606a0028ccb39169a9a2500242a3e504c6a2091cda0d2cec16004820009038d52042cec06)) (.step 41 (.step 55 (.step 52 (.step 56 (.step 180 (.sum 14 8 0x45a087081b90685130c3c3088c1e) (.step 61 (.sum 15 13 0x116820f421c2037206828c0517842c244c187430e04130824) (.sum 24 15 0x816859c07a6eb07071506a63c86800246600405800443a00242c0d9026006024069c188cdc1600440e8cdc06))) (.step 181 (.sum 13 4 0x8b521c10d0c34) (.step 64 (.step 65 (.step 66 (.sum 27 15 0x1e3421028d0404a5806a06a60d0000519816723002ce45e01270b014b70e0000a1609cb826012783c1271070001209232e40c) (.step 80 (.step 78 (.sum 27 15 0x28d028013984e4a5806a06a60d0000519816723007e845e01270b014b70e0000a1609cb826012783c1271070001209232e40c) (.step 97 (.step 88 (.sum 27 15 0x28d03081398584a5806a06a60d0000519816723007e845e01270b014b70e0000a1609cb826012783c1271070001209232e40c) (.step 93 (.step 91 (.sum 27 16 0x14681741e342da52c035086d06800028cc0b3918016722f00938580a3489814b70e0000a1609cb826012783c1271070001209232e40c) (.step 94 (.sum 28 17 0xca740bc85280ba01690b631a40680000c660167460016745e00008580000852429444c653a4400001436329dc2c049d02620964221299c18119b40c) (.step 104 (.step 182 (.step 122 (.step 107 (.sum 26 16 0x28003d04e60d694b01a81a98680003198167460199d1780e685809cd100333c3804e90b0582826039b07824e41c000504919740c) (.step 114 (.sum 26 17 0x5180f413a03902760d694b01a81a9868000319813a464059d1803f345e012616013b43e07e70e04e5826060f0781b141c000504919740c) (.step 115 (.sum 26 16 0x28003d013a0e6000835a52c06a06a61a0000c66059d18066745e039a16000143e0ccf0e0582826039b07824e41c000504919740c) (.step 116 (.step 117 (.sum 26 16 0xd03ab31c06a145a1a0001c6610d518043545e006913021ac3800070b0647026083009021dc1c0f1b0580034125a450303c6c06) (.sum 13 4 0x87523a1894c2e)) (.sum 26 16 0x14083a03c70e6001039252c06a06a61a0000c660005188167460059d17800105802cf0e049d0260cd80900b3c1c000504919740c))))) (.sum 23 15 0x6045b16707a58c06a3530d0003198b3a300c0c440018585a2098b341200141c3f482c005048e3a061fa406)) (.sum 27 16 0x9cc2d828d034252c035035306800028cc0b391803f422f009385804e68840fd10e0000a160758826012783c0d8b070001209232e40c)) (.sum 25 16 0x2ba06800182f030216dc9406a27e434000719886a8c017b45e001a1f000d0d86ec04c376024297a0b000d04969a81852f406)))) (.sum 13 6 0x21850ba4583179894c2e))) (.step 90 (.step 183 (.sum 13 5 0x116e45a30f104cc1e) (.step 184 (.sum 14 10 0x45c116e828145e2160c3a30e0c2c2098824) (.step 185 (.sum 14 11 0x117245ba0a021a145e2160c3a30e0c342098824) (.sum 25 17 0x17d1720010b800105b8b3818571006a14a434000519859c8c000205800121d02fb0c85a204c2d102419a60b0009049314818334c06)))) (.sum 27 15 0x39a62d07a70500abd09cdf320d413f21a0000e33043546017b88bc0250160000c29008fc380003858024b08804960f34d140c)))) (.step 175 (.step 72 (.sum 24 16 0x2d20a010209098406a22a868000c6616746000245c08144c001436000c2c1270261270241bac160014123c340c1bac06) (.sum 14 9 0x315e824144a7111c2e60988243061404)) (.sum 27 16 0x39a62bc2af42107a70416f9906a09f90d0000719821aa300bdc45e01280b00006148734e21008fc380003858024b08804960f34d140c)))) (.sum 24 15 0x2d208208108098406a1a9868000c6616746000245c001436000c2c1270261270241bac160014123c340c1bac06)) (.sum 26 15 0x78d16a140020252c06a0003198167460059d1780b3c380f1b0c821d42e00030b049c0260ccc0900b4c1c000504919740c)))) (.step 57 (.sum 27 12 0xdd60e5047c1a8000a3302ce45a00040a00dd70d0116218093a02600020481273060001209232e40c) (.step 187 (.sum 26 13 0x49c976049c1ca52c06a000319816745a0004140093c3204590c049d026000209049cc1e000504919740c) (.step 61 (.sum 27 16 0x93b2ec19a41e85c18394a5806a04dd0d0000519849ba30093745e093b0b0126f0e02e0e19000142c1bab04c3756090001209232e40c) (.step 42 (.sum 26 14 0x6265d816707a049c1ca52c06a00031983130580626150001050024f0c8116430189a098626824000504919740c) (.step 62 (.sum 14 6 0x81f107221a144030c8c2c) (.step 65 (.step 80 (.step 75 (.sum 26 16 0x280028027309694b01a8000c66059d18066745e039a160333c3804e70d02e343000030b0582826039b07824e41c000504919740c) (.step 74 (.sum 14 6 0x425a09421a144030c8c2c) (.step 76 (.sum 26 16 0x50026028c096000825252c06a0003198167460059d17800143e02cf0e0146432018f0c049c02602cc0901f4c1c000504919740c) (.step 97 (.step 93 (.step 88 (.sum 27 16 0x14681741e342c252c0350001466059c8c00b39178049c2c051a44c0a5b87021b50c0000a1609cb826012783c1271070001209232e40c) (.step 94 (.sum 15 9 0x60bc81749131a201c303858508860c1404) (.step 95 (.sum 26 17 0xe690be00082f05180ba2a8c2c253306a0003198167460059d17849c854000214828c44c00050f849e43610d70c09cc422273107919b40c) (.step 96 (.sum 13 3 0x430117cc3c) (.step 91 (.sum 26 17 0x5180c229783000020bc19a42da52c06a00031981674600fcd17852f05800050f852f43a14b90e01a9c30272c0989cb024000504919740c) (.step 104 (.step 100 (.step 122 (.sum 27 15 0x28d03d01398644a5806a00028cc0b391803f422f00938580a5b8700d4d0c0000a1609cb826012783c1271070001209232e40c) (.step 103 (.sum 27 15 0x28d03401398674a5806a00028cc0b391803f422f009385807e88700d4d0c0000a1609cb826060d83c0d8b070001209232e40c) (.step 186 (.step 188 (.sum 25 17 0xfd01788cb8ba16703d14b6190cc786a000a330b391801270b07e844c465e2414b70e280d86000142c4e5c13024f0789388388cdc12) (.sum 26 17 0x19a41784bf85d23d80d0297c338aad06a00051982ce46052e9178a5f058334912897f44829750e000142c4e5c09939702423370480b3c0e)) (.step 39 (.sum 24 15 0x42e0f46c68ce1900b63f406a0014662ce4600b745e6c685873104e06cc36353430399c2c8cd8248cdc1a00240e) (.sum 25 15 0x565c5d14681a0a5f0ce669064331e1a8ef10d00014661672301fa11781270b09cb84e565e2329750e00028588cdc12))))) (.step 122 (.step 115 (.step 110 (.sum 27 16 0x14681e8139837252c0350001466059c8c01fa1178049c2c027343c07e88700d4d0c0000a1609cb826060d83c0d8b070001209232e40c) (.step 117 (.sum 28 16 0x8acc0ea34060e60000c660167460016745e00b50580000852456644c00b3c3834764300000c2c0551826209642200b4c1e1299c18119b40c) (.sum 26 17 0x11ec0f433483a8a5f0dc94b01a84bf8680003198167460297517852f85819a512852fc3a14bb0e0000c2c272e0989cb824000504919740c))) (.step 116 (.step 134 (.step 130 (.step 125 (.sum 27 15 0x28d04103c687d4a5806a00028cc0b3918016722f051a44c0a5b87021b50c0000a160938026024e84414bf070001209232e40c) (.step 133 (.sum 28 16 0xca4a10a850c10401690fa0000c660167460016745e428644c652544000014363199c30329342c049c026209042212964180001412119740c) (.step 141 (.step 137 (.sum 27 15 0x28d04681398894a5806a00028cc0b391803f422f009385807e88700d4d0c0000a1609cb826060d83c0d8b070001209232e40c) (.step 145 (.step 189 (.step 136 (.sum 27 16 0x14682f41e3444252c0350001466059c8c00b39178049c2c051a44c0a5b87021b50c0000a1609cb826012783c1271070001209232e40c) (.sum 26 14 0x3444229f06a0003198167460059d1780ad438018d0c0000c2c12700980b302402b9070146c18000504919740c)) (.sum 14 10 0x85ea1228469068517944a5110c384098c1c)) (.sum 26 16 0x19a448851a11a07ec44a52c06a00031981674600fd11781fb0580cd31081fa43806a70c0000c2c0d8a098362824000504919740c))) (.sum 27 15 0x15d046800308501810faca4c0d400ca1a0000e33043546002f68bc000d0f8001a1b0dd402606ec04814bd060001a0934c540c)))) (.sum 27 16 0x1e34218139841252c0350001466059c8c0296d178049c2c027344a0a5b87003810c0000a1609cb826012783c1271070001209232e40c)) (.sum 27 13 0x86a10c03021d194a41a80188340001c66086a8c000070b06ea0130373024000683814b7060001a0934c540c)) (.sum 26 14 0x14003a03c68e694b01a8000c66059d18016745e02cf0e01a9c3000030b049c0260ccc0900b4c1c000504919740c))) (.step 182 (.sum 26 14 0x6045b02ce0f484e01a805086800031981674600303110000c2c157209816682400050701fa418000504919740c) (.sum 27 16 0x375c2d8341034055e8646e7406a00038cc10d518055ba2f000185800030a4375d108001a1b046a4300003858049508804960c34d140c)))) (.sum 27 15 0x15d034000305e01810b6ca4c0d400ca1a0000e33043546002f68bc000d0f8001a1b0dd402606ec04814bd060001a0934c540c))))))) (.sum 27 16 0x1e3418413982ea52c0350001466059c8c0296d178049c2c027344a0a5b87003810c0000a1609cb826012783c1271070001209232e40c)) (.step 190 (.step 90 (.step 84 (.sum 27 14 0x43506103020a8ca520d4000719821aa30018144c02a086000070b06ea0130373024000683814b7060001a0934c540c) (.sum 14 8 0x62d20a861a144a60988243061404)) (.sum 27 15 0x55e85f04350610dda0b4dcf40d4000719821aa30000485800030a42af51307952180001c2c0244844000d078047e0c34d140c)) (.sum 14 7 0x217c828089841a145e5128c38)))))) (.step 180 (.sum 13 3 0x25da2d0c3c) (.step 64 (.step 191 (.step 175 (.sum 26 14 0x6045782ce0a084e01a805086800031981674600303110000c2c157209816682400050701fa418000504919740c) (.sum 27 16 0x2af42fc6ed05784350506e7a06a00038cc10d518000242c0001852157a89837691087952180001c2c0244844000d078047e0c34d140c)) (.sum 13 4 0x8bf22010d0c4a)) (.sum 26 17 0xa5e16847a820866908000081f252c06a0003198167460297117852f05800050f852f43a14b90e01a9c30272c0989cb024000504919740c)))) (.sum 27 16 0xb4810400101f00c083943ef06a01440d00005198167230000445c000487c00090d80606190938026059e0480cd3060001209232e40c)))))))) (.sum 25 14 0x1bbc0ddc8e06a000e3310d5168dde8941f2c2e001a150dd80986ec04852f416001a09000d04169a81852f406)) (.step 39 (.step 52 (.sum 28 15 0xb9dc06a084f8680002c6606eb46006eb45e001845a016f858065204e0375c38065742a1229826016fc1e085d41c000541257f340c) (.step 57 (.sum 27 12 0xdd60e5047c1a8000a3302ce45a00040a00dd70d0116218093a02600020481273060001209232e40c) (.step 187 (.sum 26 13 0x49c976049c1ca52c06a000319816745a0004140093c3204590c049d026000209049cc1e000504919740c) (.step 62 (.sum 14 6 0x81f107221a144030c8c2c) (.sum 26 16 0x305d828e07c94b01a8000c66059d18016745e012616014604e051d0f80b3c3806a70c039f82600f70781b141c000504919740c))))) (.step 52 (.sum 26 15 0x30ad06a213e1a0002c661bad1806eb45e0061168652052407a138375c38195d0a86ed8260b7d0889ccc1e4e7904898f40c) (.step 57 (.sum 25 14 0x1bac0e58b406a001233167116918f0a519304e375a1a348f0c11978540dd026464e11232f0780db83119b412) (.step 187 (.sum 25 16 0x1410bb0a381cb6b60d4000c660b3a30059d1780020a00b384e059e1c051d0c80c58603e982605a0120cd70782d0824bfb40c) (.step 62 (.sum 14 6 0x81f107221a144030c8c2c) (.sum 24 16 0xc17628e07c97906a000c6616746016745e14605234084e14743e0b3c381a9c3015b8260934221eec1e3f64121c340c)))))))))) (.step 42 (.step 39 (.step 10 (.sum 23 14 0x22f03c000c6622c8c046517028a2d08b84e11986c2330a88b4120594208218346a7060aa80a001412) (.sum 25 14 0x10d40f0001c6621aa3028a21614510a85ec84e27e61817bf0aa530048ab0c203f3e0d406005000682552740c)) (.sum 24 15 0x8c007800146646045c2ce45a22e05422e04e23043600242a22f0243f94204dc41a3534183f1c1206cc0e002400)) (.step 39 (.step 10 (.sum 23 14 0x22f03c000c6622c8c046517028a2d08b84e11986c2330a88b4120594208218346a7060aa80a001412) (.sum 26 13 0x1c0c0780015198e064601764138093c3008970b019842a20a009283f41a402f0605e30140029048eea40c)) (.sum 24 15 0xdde0780034666ef46017b45a69005469004e00642a634422dbe41a9f9418065416be0c12006410145c0e065406)))) (.step 52 (.step 53 (.sum 23 13 0x4a906a6a60d00051996722d377858004855bb80937720d1254166f3820009038d5204125406) (.step 19 (.sum 12 2 0x86a826) (.step 19 (.sum 22 13 0x12306a6a61a000c6659d1680142adde09800c22ddd06892c160050400140e35502092c06) (.sum 27 13 0x701006a0d4c0d000091982ce22d0375858000885437700983748120379c1c049482c0011049a06206024a406)))) (.step 39 (.step 10 (.step 43 (.step 53 (.step 54 (.sum 13 5 0x106cc353121860c0e) (.step 55 (.step 56 (.step 57 (.sum 15 8 0x40e501b88350858489850d1a180c10) (.sum 13 4 0x83921c10d0c32)) (.sum 23 15 0x51c1c00103642c06a0018cc59d180b3a2f1f48580020a000511859e1c1a8c3093a049275069542080d9408)) (.sum 14 7 0x206e41a986851288247080c18))) (.step 19 (.sum 12 2 0x86a826) (.step 19 (.sum 24 13 0x49006a0014662ce45a09385612504e35343012742a093c289cc8261264228a6c1a094014002412) (.sum 27 12 0x93700d400091982ce22d037585800080a011610c093a01306ed02406eb838093906232e00a0004412)))) (.step 55 (.step 53 (.step 54 (.sum 13 5 0x106cc353121860c0e) (.step 57 (.sum 15 8 0x40e501b88350858489850d1a180c10) (.sum 23 16 0x51c0e40081b216035000c662ce8c059d178fa42c00105000288c2cf0e0a3a19061c3093a049275069542080d9408))) (.step 19 (.sum 12 2 0x86a826) (.step 19 (.sum 24 14 0xb5906a000c6616746016745e34185628d04e0b3c381a9c3014742ca6c02685d42220f41a95b014001412) (.sum 27 12 0x93700d400091982ce22d037585800080a011610c093a01306ed02406eb838093906232e00a0004412)))) (.sum 26 13 0x375a06e8f381a0000c66059d16849d0561270139bad44a12750a9395420272b0611970140005048002c00))) (.sum 25 14 0x38cc43546021aa2f2bbe160f4e09c21ac3827e6180f550b20a2048a24420316a0d52d0050006825c1140c)) (.step 54 (.step 53 (.sum 13 5 0x106cc353121860c0e) (.step 55 (.step 19 (.sum 12 2 0x86a826) (.step 19 (.sum 23 14 0x12503712306a0018cc59d1680082712544c59d8600050a800a1452e02612684526d06801a070d1408) (.sum 24 14 0x24a06ecf206a000c6616745a1ba0581bb04e12544c2cec3000142a1bb4282e10262e10243774123bf40c))) (.sum 14 6 0x81b906851288243080c00))) (.sum 25 14 0x26a20d877c868000a330b391692740b000205049d02726a3119274851275024a61a10049d06119b824a79c02))))) (.step 42 (.step 39 (.step 52 (.sum 23 14 0x11903400146659c8b4dd6151bac2837384e00204890d06890a0c006416cfd824dd704037607006406) (.step 53 (.step 58 (.step 44 (.step 54 (.sum 13 5 0x106cc353121860c0e) (.sum 14 10 0x81b10686161054214084e5119428c093420)) (.step 54 (.sum 13 5 0x106cc353121860c0e) (.sum 25 14 0x49c0e935106c32ac34000519859c8b493a05849d02824e013935188c93a4288a7012453908119b824cc7c02))) (.sum 13 6 0x20e906a4342093840c18)) (.sum 25 13 0x61006a001233167116903d0a88cb850528c2717890c03148540ad4280c421103110623368248fbc10))) (.step 52 (.sum 23 14 0x11903400146659c8b4dd61500102837384e00204890d06890a0c006416cfd824dd704037607006406) (.step 53 (.step 58 (.step 44 (.step 54 (.sum 13 5 0x106cc353121860c0e) (.sum 14 9 0x206c41a1858415084e5119428c093420)) (.step 54 (.sum 13 5 0x106cc353121860c0e) (.sum 25 14 0x49c0e935106c32ac34000519859c8b493a05800102824e013935188c93a4288a7012453908119b824cc7c02))) (.sum 13 6 0x20e906a4342093840c18)) (.step 59 (.sum 13 4 0x83b30d1860c00) (.sum 24 14 0x24907624506a0014662ce45a49c05449c04e124c3222e43000242a001422000c188cdc1249e41006cc0e))))) (.step 60 (.step 39 (.step 44 (.step 55 (.step 52 (.step 53 (.step 56 (.sum 15 7 0x61c2037106a30d09130a110c18) (.step 63 (.step 180 (.sum 14 11 0x216881fb06a2150850213944450f1422507940e) (.sum 24 16 0xa681683530680014662ce4602ce45e4d60581ad0506c704e53443a16743828e42c5f802414f41e74741a186c121d5c0e)) (.sum 25 16 0x6d983f32e81e03db0e06a606800123316711817f28bc5f88580020281b67108bf9870b928242fe60f463d068018824800402))) (.sum 26 16 0x53401ba46306a6c1c1a00054663819180e0645e11ae151a92850a6b2138a6844c1c0d0e079242c589d08962741eb00f04892bc0e)) (.step 54 (.step 53 (.sum 13 5 0x106cc353121860c0e) (.step 57 (.sum 24 13 0x6eb07224306a0014662ce45a49d05449d05049b04e375c3422c43093942249cc188cdc1206ec0e) (.step 187 (.sum 24 16 0x50417651c07274706a0014662ce4602ce45e3e985455085054e84e16743828e4320c543066b42266b41e8cdc121d5c0e) (.step 62 (.sum 14 6 0x81f107221a144030c8c2c) (.sum 24 16 0x1817651c07c74706a0014662ce4602ce45e15b8545508507dc84e28e43e1674383534303dd4223dd41e8cdc121d5c0e))))) (.step 10 (.sum 26 16 0x55181b09de06800051982ce4600b391783e9854154214054e84e2a8d11816743800610a066b422053d07828e4188cd8052214402) (.step 120 (.sum 26 16 0x8cd83c152e06c27481a00014660b391802ce45e0fbe15054a8501522138a97446059d0e0677422056d07828e41800300521f0402) (.sum 23 15 0x1e043c1bc03c000c662ce8c0c8d17931c2833484e3238706a70c034a160fc4224c783c59f06a6420905e40c))))) (.sum 27 15 0xbea81e28d603700024662faa8bc167116809302c08cb850272c09ca3591285f561c223042e159d85427c70a08cda090cc7c10)) (.step 52 (.sum 25 14 0xda80f06a60680012330da9178b388b4a13858476c2a23b614130509c1b543804ca15466d0498c382004440e) (.step 53 (.step 54 (.sum 13 5 0x106cc353121860c0e) (.sum 25 16 0x51c03c4d441b0cab0d00014661672301fa9178a8a0b093a05049c02726a31187ea87093a4284b2012259108119b824cc7c02)) (.sum 24 13 0x24306a0014662ce45a37585849d05449d05049b04e22c43024e4221274188cdc12375c1006ec0e)))) (.step 44 (.step 55 (.step 52 (.step 63 (.step 62 (.step 61 (.step 180 (.sum 26 18 0xb2385a0d0a07c13681eae0006e694c1a00014661ea11807a845e24e01506870505c01130685440591d0f03d44384e5908939641e2337048442c0e) (.sum 26 16 0x52f05a11ea07ab8101b9a5506800051994b846052e1178093058272c13970244c29790e8a5c43800090a83e7c123ec303939840c)) (.sum 26 16 0xdbe01f059c07a48e01b8d13868000919806885401b213891c44c6df1100dc042c158508800441e0abb0608cdc1603750388cdc06)) (.step 66 (.step 53 (.sum 16 10 0x2084407e906a0854184e244414381422141e340e) (.step 56 (.step 61 (.step 65 (.sum 26 16 0x935020800407c20401c0353068000519926a45e0b391682b10541a1c13800243e24d50e0e984220f5907856141c2337048442c0e) (.sum 14 6 0x420887a81b9068318144c)) (.sum 24 15 0x807c59c07a6eb07048e06a63e86800246606885406c84e00443e0d342200441e067c188cdc160dd40e8cdc06)) (.step 65 (.sum 24 16 0x274084a3008200407c3530680014662ce4607e645e2b105468704e00243e52d4386884223d641e15941c8cdc12442c0e) (.sum 23 16 0xb481040101f06043851906a6a60d00051996723000445c2cf0a859e1380121f00243666982c99304836607334c06)))) (.step 41 (.step 64 (.step 65 (.step 68 (.step 53 (.sum 25 15 0x9cc222800104e2206a1a9834000519859c8c0cce45e0e682c1270138cce87000142c334a0f19a50684c98246d5c0e) (.step 186 (.sum 13 5 0x1174434312181dc04) (.sum 27 16 0x2af42e801a020a2c00350001466059c8c00c091781ed42a055d84e157a88c06050e04eea17000142c0cd2844060d078139a0c233640c))) (.step 69 (.sum 13 3 0x4229110c2c) (.step 70 (.sum 13 4 0x84622210d0c34) (.step 71 (.sum 24 16 0x28008e51808c00208a0c70680014662ce4602ce45e2b105468704e16743828c4323fc4223d641e01341c8cdc12442c0e) (.step 72 (.step 73 (.step 192 (.sum 14 9 0x1180424a09041a144c30f0c2c3088c1e) (.step 76 (.step 80 (.sum 15 11 0x8602050209248bc2160427143a287050b0a073404) (.sum 24 16 0xa2e180b380a051309880d08c00408a29f86800246659c4602cd0547e404e51743a406c323dfc169dc4125f040e3dfc06)) (.sum 25 17 0x2d2098dc804976002425630d00024662ce23016711780d50a806a84e7602260b390e1b9485856942215a60c23370581b281c8cdc06))) (.step 74 (.sum 13 3 0x4251124c40) (.step 75 (.step 192 (.sum 14 9 0x1180425a09061a144c30f0c343088c1e) (.step 80 (.sum 15 12 0x4301028104b106848bc2160427143a287050d0a073404) (.sum 26 19 0x81802ce0281b78096002025289809097fe1a0002466167118006885401b213944c44c00110f800443a36f10d055d4220abb0608cdc1603750388cdc06))) (.step 76 (.sum 24 17 0x2800985180960040940c70680014662ce4602ce45e2b105468704e00243e16743828c4323fc4223d641e01341c8cdc12442c0e) (.step 77 (.step 78 (.step 53 (.sum 16 9 0x209c209a906a0854184e14381422141e340e) (.step 193 (.sum 24 16 0x51818278c09c0040943530680014662ce4602ce45e2b105468704e00243e52d4386884223d641e15941c8cdc12442c0e) (.sum 25 16 0x7d20c105a426297812c0040945c1035000519859c8c02ce45e24e02a127013800487c16743852f2191c2d0b919b82406cc0e))) (.step 79 (.step 175 (.step 80 (.step 82 (.step 53 (.sum 14 12 0x45790a4828306a517884e3110c3830b0c22307940e) (.step 194 (.step 84 (.sum 15 8 0x8150c290c34244c3858508860c1404) (.sum 16 11 0x618440a81854184e244a3444342e24221418340eb404)) (.sum 27 16 0x39a63083d3828055e84e6f9906a09f90d0000719821aa300bdc45e01280b00006148734e21008fc380003858024b08804960f34d140c))) (.step 83 (.step 53 (.sum 14 13 0x115e429a0a0c1a8868517884e3110c3830d0c22307940e) (.step 84 (.sum 15 8 0x8150c299834244c3868508860c1404) (.step 97 (.sum 15 10 0x306120a8414c8271a2f144a187050d0a110c1c) (.step 183 (.sum 26 16 0x73485b80010a41460280d2f09c94cc1a81a986800031981674600fcd17849c8540002148e6943c12790d89cc422273107919b40c) (.step 185 (.sum 15 12 0x42e485ba050106848bc2160427143a287050d0a073404) (.sum 25 16 0xa5c0b900105b8b381859a40a80010522df01a80028cc2ce46024d82a12741399a489400243a52e2194f6d0b919b82406ec0e)))))) (.step 84 (.step 85 (.step 97 (.sum 25 15 0x50003089cc154353068000a330b3918199c8bc2b1054343827199d0e04e88588fc4221eb20f0a4d07119b824442c0e) (.sum 26 16 0x2ce0309b7c0aaa2a02a184b868000919859c46001a215006c84e5151130dc042c158508800441e0abb0608cdc1603750388cdc06)) (.step 86 (.sum 13 3 0x42b1154c40) (.step 87 (.step 88 (.step 53 (.sum 16 10 0x20b040ae906a0854184e244414381422141e340e) (.step 97 (.sum 24 16 0xa300c22740b00040ac3530680014662ce4607e645e2b105468704e00243e52d4386884223d641e15941c8cdc12442c0e) (.sum 23 17 0x59c0c20081585fc29a8a8352938680028ccb39180b3c2a16984e00487c2ff0c80121100241e66782c99b04837607333c06))) (.step 89 (.step 91 (.step 90 (.step 53 (.sum 16 9 0x20b620b4906a0854184e14381422141e340e) (.step 92 (.step 93 (.sum 24 16 0xa340ba78d0b686d0680014662ce4602ce45e2b105468704e51a44c52dc3800142c6894223d641e159c1c8cdc12442c0e) (.sum 13 4 0x85d22e1894c2e)) (.sum 24 16 0x5740b88760b000c0acdca06a9f906800346686a46086a45e37605437604e00643e006436a5e4165acc12145c0ea5e406))) (.step 92 (.sum 25 15 0x3d382e16de16cb380b44fc834000d1990d48c086a45e0dd42c20e01393d987000342c4f960f27cb06a0ec825c64402) (.step 97 (.sum 13 4 0x86122e1160c5e) (.sum 24 17 0x59c0c269d0b63bd0b4fcc0b20040acb390680014662ce4600930582bd84e7e644c00243e34ec38350c1e350c1a57d412977402)))) (.step 93 (.step 94 (.sum 15 9 0x60bc817461a122634403858508860c1404) (.step 96 (.sum 25 18 0x2cdc1800040bc51805d0eac2d90d60d00014661672300b391780d70a800105228c22600090f966e87806ec360fea112b2b07919b8343fa402) (.step 97 (.step 98 (.step 99 (.step 100 (.step 53 (.sum 16 10 0x20c840c6906a0854184e244414381422141e340e) (.step 104 (.sum 24 15 0xa340d02730c83530680014662ce4607e845e2b105468704e52dc3800142c6894223d641e159c1c8cdc12442c0e) (.sum 25 15 0x4350340604188dbe06a4fc834000d1990d48c03760541be027000d0b000c84400641e52da0b16cb04829781ca5b406))) (.step 101 (.sum 26 17 0x37200ca5190321d800c20fc61a0002466167118145c45e01aa15006a84e6e4110000443637290b05694220ad30608cdc1603650388cdc06) (.step 102 (.step 103 (.sum 13 8 0xc67432218c85462230da84541e) (.step 173 (.step 104 (.step 172 (.step 53 (.sum 14 13 0x115a45620d0c1a8868517884e3110c3830d0c22307940e) (.step 188 (.step 122 (.sum 25 16 0x2730ac50003d0b8c0d000146616723033391785620a868704e333a1c09cd0d00028588fc4221eb20f0a4d07119b824442c0e) (.sum 25 16 0x3020bc43503d1b7c0d4cfb068001a3321a91806ec0a837c04e181226000d0b000c84400641e52da0b16cb04829781ca5b406)) (.sum 13 6 0x22f10d04643179894c2e))) (.step 105 (.step 106 (.step 110 (.sum 13 7 0x43721a90d261e30b1844c1e) (.sum 22 16 0xb48373e90d46f034b5306800519ace460b39178440546b41396943a59d0e1f5c2ce8f05986c1275703ba3c06)) (.step 107 (.sum 13 3 0x43591a8c40) (.step 108 (.step 110 (.sum 13 8 0x86e43621a486861e30d1844c1e) (.sum 23 18 0x16906e3eb0d80081ac6f034aa443400146659c8c0b391782202a1ad04e00487c5a50e8b3a1c1f5c3474782c61b048eae073a3c06)) (.step 109 (.sum 23 17 0x5000daa301b00103586383400146659c8c0b391782202a1ad04e00487c59d0e1462190de024cd283dd1d068c36091d5c0e) (.step 110 (.sum 13 3 0x43711b4c3c) (.step 111 (.step 112 (.step 53 (.sum 25 17 0x8f50e051806f52f03700081ad39806a435834000519859c8c02ce45e04982c272c138a3089800243e52f21d059d0e119b824acac0e) (.step 122 (.step 115 (.sum 25 16 0xa0007a09d03980081ac353068000a330b3918199c8bc2b105434382700090f8cce8708fc4221eb20f0a4d07119b824442c0e) (.step 116 (.step 117 (.sum 24 16 0xa340ea3c68e086d0680014662ce4602ce45e2b105468704e51a44c16743800142c6894223d641e159c1c8cdc12442c0e) (.sum 13 4 0x87523a1894c2e)) (.sum 24 15 0xcd20e88f60e62d20dc74706a3530680014662ce4602ce45e3e785455084e16943a16743800142c8cdc121d5c0e))) (.sum 25 17 0x10ec0f430206f0030359b940d4cfb068001a3321a91800188b83760541bb0270c0913000c87c00643652f20b16b304828b81ca5e406))) (.step 113 (.sum 13 3 0x43891c0c38) (.step 115 (.sum 25 18 0x1b941cc5a40e2ec006f002035a5630d00024662ce23016711780d50a806a84e76022600110f800886c56942215a60c23370581b281c8cdc06) (.step 116 (.step 117 (.step 118 (.step 53 (.sum 24 16 0x78d0eca340ea93c06a86d0680014662ce4602ce45e09385849c04e51a44c52dc3800142c52fc1e52fc1a39e41259c40e) (.sum 22 16 0x6838a5406ad4c1a001466b39182ce45e584152bd04e5690e00142c5710895c41ea3505bb3c1272303a8d406)) (.step 121 (.sum 26 18 0xdc803c85a40ec76003a92b1868000919859c460167117806a85401aa138ec044c6e4110000443637290b05694220ad30608cdc1603650388cdc06) (.step 119 (.step 120 (.sum 25 16 0x1079466c3c152e1dcaa30ec031c3400031982ce8c016745e24e42a000214800287c49e43644321117e907828c83110c402) (.sum 22 18 0x83cbab0f00403a9b18680031996746059d1782205435a1380844c0050f8b3c381ac090b4c1e47f069424166b904942406)) (.step 122 (.step 123 (.step 124 (.step 125 (.step 53 (.sum 16 10 0x20fa40f8906a0854184e244414381422141e340e) (.sum 22 16 0x683b25406ad4c1a001466b39182ce45e584152bd04e5690e00142c5710895c41ea3505bb3c1272303a8d406)) (.step 126 (.sum 26 17 0x37200fc51903e9d800f40fc61a0002466167118145c45e01aa15006a84e6e4110000443637290b05694220ad30608cdc1603650388cdc06) (.step 127 (.step 128 (.step 53 (.sum 15 7 0x640207f106a30d09130a110c18) (.sum 22 16 0x574400040fcb483ebb006ad4c1a001466b39182ce45e2cc150b304e0090f802436fa5058fbc121b303be9406)) (.step 129 (.step 130 (.step 131 (.step 53 (.sum 24 16 0x78d106a3410493c06a86d0680014662ce4602ce45e09385849c04e51a44c52dc3800142c52fc1e52fc1a39e41259c40e) (.sum 24 17 0x681046bb06aa2d06800346686a46086a45e42985486484e03444c43543800342c43b42243b41e78d416b4ec12580c0e78d406)) (.step 132 (.sum 23 16 0x722210eac418aa83400146659c8c0b391783642a06ec360028582340919260f7adc1a3fc83023d0580120908f406) (.step 133 (.sum 26 18 0xdc804285a410676004112b1868000919859c460167117806a85401aa138ec044c6e4110000443637290b05694220ad30608cdc1603650388cdc06) (.step 134 (.step 135 (.step 136 (.step 53 (.sum 16 10 0x2110410e906a0854184e244414381422141e340e) (.sum 22 16 0x6841a5406ad4c1a001466b39182ce45e584152bd04e5690e00142c5710895c41ea3505bb3c1272303a8d406)) (.step 120 (.step 137 (.sum 13 8 0xc89444221c85462230da84541e) (.step 138 (.sum 26 17 0x37201145190441d8010c0fc61a0002466167118145c45e01aa15006a84e6e4110000443637290b05694220ad30608cdc1603650388cdc06) (.step 139 (.step 140 (.sum 25 18 0x1b94231d8011600408a16904425630d00024662ce23016711780d50a806a84e76022600110f800886c56942215a60c23370581b281c8cdc06) (.step 141 (.step 142 (.step 143 (.sum 24 17 0x6bb11e91c11c7e10680014662ce4602ce45e0440541ad04e48e44c16743835ec2c16942216941e3a3c16186c121d5c0e3a3c06) (.step 144 (.sum 13 3 0x448123cc40) (.step 145 (.step 146 (.step 53 (.sum 16 10 0x21244122906a0854184e244414381422141e340e) (.sum 22 18 0x104802011c8fc1ab6306800519ace460b3917963854b321381044c0090f9674385a50896941ea1105bc5c1275703a84406)) (.step 147 (.sum 13 8 0xc93449224485462230da84541e) (.step 148 (.sum 24 17 0x2a21286f5126010120c38868004466dda460dda45e374854a6984e00843e6ed43822741a113c18a6dc16c344128a740ea6dc06) (.step 149 (.step 53 (.sum 24 14 0x6ed12a2ce1286ef126004120b9506a3530680014660008586ee84e00243e125416683c1275bc0e125406) (.sum 22 16 0x684925406ad4c1a001466b39182ce45e584152bd04e5690e00142c5710895c41ea3505bb3c1272303a8d406)) (.step 150 (.sum 13 3 0x44b1254c38) (.step 151 (.sum 25 15 0x2a584b954625919b0f003183400031982ce8c016745e24e42a000214893c86c000c2c44321117e507828d83110b402) (.step 152 (.sum 13 3 0x44c125cc3c) (.step 153 (.step 154 (.step 155 (.step 156 (.step 53 (.sum 16 10 0x21384136906a0854184e244414381422141e340e) (.sum 24 17 0x681346bb06aa2d06800346686a46086a45e42985486484e03444c43543800342c43b42243b41e78d416b4ec12580c0e78d406)) (.step 157 (.sum 13 8 0xc9d44e226c85462230da84541e) (.step 158 (.sum 23 16 0xad82780104eace09c3f78680048cd671182ce22f0688540d909cae10b0fd81275841a55d8314870586ea07521c06) (.step 159 (.sum 24 16 0x22f13e00613c4a613a9f906800346686a46086a45e2fb05496504e4354381c44221c441e7a4416b20c127afc0e7a4406) (.step 160 (.sum 13 3 0x450127cc38) (.step 161 (.step 162 (.sum 25 17 0x131414451a0a107f45010da0d00014661672300b391780d509c51a44c4c521e01a30e00028581274224fa60f23370681ae81c175402) (.step 163 (.step 164 (.step 165 (.step 53 (.sum 16 10 0x214a4148906a0854184e244414381422141e340e) (.sum 24 17 0x681466bb06aa2d06800346686a46086a45e42985486484e03444c43543800342c43b42243b41e78d416b4ec12580c0e78d406)) (.step 166 (.sum 13 8 0xca6452a29085462230da84541e) (.step 167 (.sum 24 16 0x45a14e4a814c9f906800346686a46086a45e2f905496104e66243800342c1c04221c041e7a7416b1ac127adc0e7a7406) (.step 168 (.sum 25 15 0x2a5854154629d19b0f003183400031982ce8c016745e24e42a000214893c86c000c2c44321117e507828d83110b402) (.step 169 (.sum 13 3 0x45492a0c3c) (.step 170 (.sum 24 17 0x45a1549501529f906800346686a46086a45e2f905496104e4a843a66243800342c1c04221c041e7a7416b1ac127adc0e7a7406) (.step 171 (.sum 24 15 0x42115643b1541200f00c60680014662ce4602ce45e0b38540010520b6c3600142c00142236cc1e885c1a28d418) (.sum 22 16 0x6855b5306800519ace460b39178440546b4139674380050b0de02453d07a2d41aa3505986c1275703a8d406)))))))) (.sum 24 17 0x78d14851a146b6f0f0436868000c6616746016745e0b485828d44c3c6c420b3c38000c2c0d58240b4c1e18a41a001412d6d402)) (.sum 24 18 0x53c14687614475b06800346686a46086a45e0cc05450704e29e44a43b43a43543800342c3e90243e941a8f6416493c12580c0e8f6406))) (.sum 24 17 0xae814287614000613c00346686a46086a45e11605411604e57444a0064364c0024dca41a4854185d94160ecc12145c0e5d9406))))))) (.sum 24 17 0x78d13651a134b6f0f0436868000c6616746016745e0b485828d44c3c6c420b3c38000c2c0d58240b4c1e18a41a001412d6d402)) (.sum 13 4 0x89a24c9894c2e)) (.sum 24 17 0x29e1328761309f906800346686a46086a45e0cc05450704e43b43a43543800342c3e90243e941a8f6416493c12580c0e8f6406))))))))) (.sum 24 18 0x78c12200212051811cb6d0f0435868000c6616746016745e04985806b04e28c44c3c644200143e0b3c380b4c1e0b4c1a0d7412e41402)))) (.step 53 (.sum 24 16 0x4e611cf1a11a93c06a0e00680014662ce460a5b45e09385849c04e27344a52dc3800142c52fc1e52fc1a39e41259c40e) (.sum 22 16 0x684425406ad4c1a001466b39182ce45e584152bd04e5690e00142c5710895c41ea3505bb3c1272303a8d406))) (.sum 24 15 0xb3811a17f1180041123f786800246659c46006885406c84e00242c4c9024a2641a2aec183bac160dd40e3bac06))) (.sum 13 6 0x222c9108863179894c2e)))) (.sum 22 17 0x1a10ef7c3c1a98680031996746059d1783c0543c21380d4442cf0e000c2c0ec090b4c1e3bf06946c1678904946c06))) (.sum 24 16 0x8c510ea3410c1ef9083530680014662ce4607e845e09385836284e462c423f443800142c206c1e206c1a6c7412ac1402)) (.sum 26 18 0x86a043001810a0060418bd810447021a0006466435118013f85404fe1385ec44c00310f800c4362d64091b9441a2077060c9ec160a2d038c9ec06))))) (.sum 13 4 0x8822409894c2e)) (.sum 25 15 0x7d2040a97c2005a40fa3530340009198b388c059c45e03542a01aa13800886c00242c8cd812466d0681b281c569402))) (.sum 13 6 0x21fc8fa87a3179894c2e)))) (.sum 25 16 0xb3807c0f7c3dadbc1e89f9068001a3321a91827b28bc9f285859c22127b30e00068590700244f960f698b06800c824bf4402)) (.step 53 (.sum 26 15 0xcd20f68f503d00040f229783b939806a0d4c1a00014660b391814b845e024c1609cb04e00090f8a5c4382337048acac0e) (.sum 24 16 0x5740f600c0f28760ecdca06a9f906800346686a46086a45e37605437604e00643e006436a5e4165acc12145c0ea5e406))) (.sum 26 18 0x86a03d00180f200603b0bd80ea47021a0006466435118013f85404fe1385ec44c00310f800c4362d64091b9441a2077060c9ec160a2d038c9ec06))))) (.sum 13 4 0x87523a1894c2e)) (.sum 25 15 0x7d203a297c1cc5a40e23530340009198b388c059c45e03542a01aa13800886c00242c8cd812466d0681b281c569402))))) (.sum 25 19 0x66903785a41b91ea0d800206b000519859c8c02ce45e02202a06b41399a489400243e0b4a1d059d0e11ea86527442e3a38121d1d06830d8241d5c0e))))))) (.sum 24 16 0xf1a158a000d20014662ce4602ce45e0440541ad04e16743878d43243a42e00142c5de02416941e74741a186c121d5c0e))) (.sum 26 18 0x6e5056bdb40d00d5033002c0ca00b032263b068002d199eda4603bf4150efd04e06a9130dca44400590f8016436aa71058b9cc1249cf03aa9c406)) (.step 120 (.sum 25 17 0x8f515a71f87802d2338a301980020ca21ac3400031982ce8c016745e024c2c01ac13851889847ac42000a1f02cf0e01ae825113402) (.sum 22 17 0x3df0f0068319a98680031996746059d1783c0543c21380d4442cf0e000c2c0ec090b4c1e3bf06946c1678904946c06)))) (.sum 13 6 0x21988c88613179894c2e)))) (.sum 25 16 0xb380630f7c312dbc1849f9068001a3321a91827b28bc1ba85841c0272ce11093d987000342c4f960f27cb06a0ec825c64402)) (.step 53 (.sum 26 16 0x33483123d40c252f03000040bc4e601a835306800051982ce46052e1178093058272c13800243e29790e8a5c4382337048acac0e) (.step 104 (.sum 13 4 0x868231116cc5e) (.sum 24 16 0xae80d000c0bc3020b6dca06a9f906800346686a4602f645e37605437604e00643e006436a5e4165acc12145c0ea5e406)))) (.sum 23 18 0x2ce0610040c00081787f02e90383400146659c8c049c150948270fe44c00487c0090ea4a20d24a41825482c7970483760712a406)))) (.step 90 (.step 53 (.sum 16 10 0x40ba30b4b06a1854184e244a342e24221418340e) (.sum 24 17 0xae80ba8760b600c0acdca06a48506800346686a46086a45e37605437604e57444a00643e006436a5e4165acc12145c0ea5e406)) (.step 95 (.sum 26 19 0x12738bef5f02eb02f0b6860c2b80100ac0011198b384602ce117926f8540010149ebe44a430711000843e49ef0d996642e3fa10887f4418466d05919b406) (.sum 25 16 0x4f8c5f20782e95951680080ace3f0500a5c1a00048cc59c4609eda2f049816119709c40f44a00221f27b70e233682598f402))))) (.sum 13 6 0x21648b08503179894c2e))) (.sum 24 18 0x77a0ae0040ac2920a879e0a049c0680014662ce46069d45e0930582bd84e14944c3bd44200243e34ec38350c1e350c1a57d412977402)))) (.sum 25 17 0x14000a878c05300082900028cc2ce46016722f011015035a09ca0044a0b3a1c1e310c9c7285c5de0240b4a0f1d1d06830d8241d5c0e)))) (.sum 26 18 0x6e5057bdb40a00d5027802c09c00b025263b068002d199eda4603bf4150efd04e06a9130dca44400590f8016436aa71058b9cc1249cf03aa9c406)) (.step 120 (.sum 26 18 0x734857b4d10f03d2027831709c0018250ca0868000719843546010d517809385800061487a444c39a510800343e023d0e0092422024907bac8402) (.sum 22 16 0xf7c3c00d09a6301a000c6659d1816745e1661510e04e2cf0e000c2c2d3078efc1a0770612941687504929406))) (.sum 13 6 0x213c89c8413179894c2e))) (.step 120 (.sum 25 16 0x7658780fa426816913028c09600104a018e1a00018cc1674600b3a2f00050f816787014643205981202cd0680028250c9402) (.sum 22 16 0xf7c3c0340826161a000c6659d1818145e14c1511484e3030e000c2c30707909c1a09106115c168a904915c06))))))) (.sum 26 17 0x3e900900b4823a97808c0010228002466167118059c45e01aa15006a84e7d211282ce43852f10cad5e42e466c09119b41a0365038569402)))))) (.step 195 (.sum 24 15 0xb3d1860dd08459c0827ea0803530680014662ce46006d85400305200205006ec36201422acec1e8cdc1a3fa402) (.step 71 (.step 177 (.step 178 (.sum 26 17 0x1b9416400b0213db408206a820002c07c92441a000b4667b69180efd0543bf4138dca44400590f8016436aa71058b9cc1249cf03aa9c406) (.sum 13 3 0x45912c4c42)) (.step 120 (.sum 25 15 0x461893c2c519b0f01670410e4c2000040f8179868000633059d1800030b0000852000a1f0181088060831338402) (.sum 16 9 0xb0f0088e207e084e14440c1e0c1a1412540c))) (.step 120 (.step 178 (.sum 26 16 0x6e405900f308ee90020a491068002d199eda46006e9178ef90543be4138dc844403750e000b42caa7d058b96c1249c703aa9f406) (.sum 26 16 0x6eb85934d10f0157a238d0407811a81a0001c6610d5180ab745e0006160001852375d10855bc3800070b0125422024b0639a3402)) (.sum 24 16 0x8af0f059c08230207e3530680014662ce46016685416884e18144400142c00241e00241a3f44162d34120f140c3f4406))))) (.step 67 (.sum 13 4 0x84322010d0c4c) (.sum 13 6 0x210c88483c3179894c2e))) (.step 65 (.sum 23 15 0x1bc0209a983400146659c8c19191782f02a1a2052d8e09cc8d0e0692162b442298e83c84d06b5d609391c0e) (.sum 24 17 0x14908459c08206c07e7ea07c3530680014662ce4600930583f30526b084e0364443f543e0a4c36350c1e350c1a57d412977402))))) (.sum 24 17 0x77e07e7a607829206e49c0680014662ce4606a145e0930580020502bb84e14944c3bf442350c38350c1e350c1a57d412977402)) (.step 53 (.step 54 (.sum 13 5 0x106cc353121860c0e) (.step 10 (.sum 26 16 0x55181b09de06800051982ce4600b391783e9854000814054e84e2a8d11816743800610a066b422053d07828e4188cd8052214402) (.step 120 (.sum 26 16 0x8cd83c152e06c27481a00014660b391802ce45e0fbe1500020501522138a97446059d0e0677422056d07828e41800300521f0402) (.sum 22 15 0x3df0f00d01e22b06a0031996746060517853054452138c0c381c10c000c2c30707b34c1a4e70622a412)))) (.step 57 (.sum 24 13 0x6eb07224306a0014662ce45a49d05400205049b04e375c3422c43093942249cc188cdc1206ec0e) (.step 62 (.sum 14 6 0x81f107221a144030c8c2c) (.step 196 (.sum 24 17 0x50018800407c5180720014662ce4602ce45e2b105468704e00243e3e743828c4320c74303fc4223d641e01341c8cdc12442c0e) (.step 61 (.sum 25 16 0x93b0c400101f1f480f54bc0725c10351c2c1a00028cd27246093922f127015093809c00243e00121b29790c919b82406cc0e) (.step 65 (.step 180 (.sum 26 17 0x64e188b3705a092808200201f059c07a663c1a800246612511789a4854232e13800443e59b90f00dd4361a990c1595422565507919b412) (.step 64 (.step 77 (.step 191 (.step 66 (.sum 24 16 0xa3417e78d0840014662ce4602ce45e2b105468704e51a44c52dc3886d43000142c6894223d641e159c1c8cdc12442c0e) (.step 72 (.step 69 (.sum 15 8 0x8120c2292261c303858508860c1404) (.step 70 (.step 80 (.sum 25 16 0xa0005013a023000411400146616723033391785620a868704e333a1c09d10d0b8e8608fc4221eb20f0a4d07119b824442c0e) (.sum 25 15 0x4350280bf812000608a6e0035000d1990d48c0dd10546eb8270bf913053a8614ba42200320f29690634d182414bc0e)) (.step 71 (.sum 24 16 0x28008e51a08c0014662ce4602ce45e2b105468704e16743828d4320c643000142c3fc4223d641e01341c8cdc12442c0e) (.step 79 (.step 75 (.sum 15 8 0x813cc2592261c346860508860c1404) (.step 74 (.sum 14 6 0x425a09421a144030c8c2c) (.step 41 (.step 78 (.step 76 (.sum 24 17 0x2800985180960040940014662ce4602ce45e2b105468704e00243e16743828c4320c74303fc4223d641e01341c8cdc12442c0e) (.step 80 (.step 97 (.sum 24 15 0xa340c227309c0014662ce4607e845e2b105468704e52dc3835343000142c6894223d641e159c1c8cdc12442c0e) (.step 174 (.step 190 (.sum 15 7 0x105f0cae244c3860508860c1404) (.sum 14 7 0x217c828089841a145e5128c38)) (.sum 25 15 0x1fa0571670184cce09c1e18350009198b388c0602854636c27199d0e0d4c86000242c335a1119ad07a33682474440e))) (.sum 25 16 0xfa4050334827297812c0040945c10351c2c1a00028cc2ce46066b22e127015093809c00243e00121b29790c919b82406cc0e))) (.step 84 (.step 82 (.sum 15 8 0x8150c2912261c303858508860c1404) (.step 97 (.step 86 (.sum 25 16 0xa0006127302b00028cc2ce46066722f0ac4150d0e09c4e6440333a1c0d4d0c04e88588fc4221eb20f0a4d07119b824442c0e) (.step 93 (.step 91 (.step 94 (.sum 15 9 0x60bc81749131a201c303858508860c1404) (.step 96 (.sum 24 18 0xf180c00040bca300ba74706a0014662ce4602ce45e3e785455084e51844c00243e78c43c16743886b4308f54228f541e8cdc121d5c0e) (.sum 25 16 0x51806152f0300008178cd20b6000a330b39180fcc8bc0930584e582700090f94bc874a5c4381a9a180f9f049f6181d39840c))) (.step 94 (.sum 15 10 0x206160bc416c21a122f34403858508860c1404) (.step 104 (.step 101 (.sum 15 9 0x40d0819442d922f2440187050b0a110c1c) (.step 103 (.sum 24 16 0xa300d02740ce0040ca0014662ce4607e645e2b105468704e00243e3f343835343068842264a41e01f41c8cdc12442c0e) (.step 100 (.step 188 (.sum 24 16 0xa3417878d0c80014662ce4602ce45e2b105468704e51a44c52dc3886d43000142c6894223d641e159c1c8cdc12442c0e) (.sum 26 16 0x66905e23d40d029783380040ca25fc1a00014660b391814b845e024c1609cb04e334912800243e29710e08cdc122b2b039398404)) (.step 122 (.step 107 (.sum 25 16 0xa0007a27303580028cc2ce46066722f0ac4150d0e09c4e6440333a1c0d4d0c04e88588fc4221eb20f0a4d07119b824442c0e) (.step 114 (.sum 24 17 0xa300f49d00e44ec0d60014662744642ce4607e645e2b105468704e27643e3f343835343068842264a41e01f41c8cdc12442c0e) (.step 108 (.sum 25 17 0x14080f400407213b03600028cc00246216723033491785620a868704e334a1c09d90d0b928608fe4221ea20f0a5507119b824442c0e) (.step 110 (.sum 24 18 0x80e4a040dc5180d874706a0014660024622ce4602ce45e3e785455084e50243c16743828c4320c743066942266941e8cdc121d5c0e) (.step 117 (.step 134 (.step 130 (.step 125 (.sum 24 16 0xa3410478d0fa0014662ce4602ce45e2b105468704e51a44c52dc3886d43000142c6894223d641e159c1c8cdc12442c0e) (.step 141 (.step 137 (.sum 24 15 0xa3411a2731120014662ce4607e845e2b105468704e3f443835343000142c68942264941e02041c8cdc12442c0e) (.step 138 (.sum 15 11 0x1046a08a111248bc21604272440287050b0a073404) (.step 189 (.step 136 (.sum 24 16 0xa3417a78d1100014662ce4602ce45e2b105468704e51a44c52dc3886d43000142c6894223d641e159c1c8cdc12442c0e) (.sum 24 15 0x1a11025406a0014662ce4602ce45e3ee05454a04e15a4380c643000142c67642215c41e28d4188cdc121c8c0e)) (.sum 26 16 0x66905ea3d411a0010450a5e11225fc1a00014660b391814b845e024c1609cb04e334912800243e29710e03e7c123ec303939840c)))) (.sum 24 15 0x3a011a1020fa49806a0220680014662ce4600fe45e49c05449c04e00243600142c6ea4223754188cdc1206cc0e))) (.sum 24 16 0xf1a10c4e61040014662ce460a5b45e2b105468704e27344a52dc380e043000142c6894223d641e159c1c8cdc12442c0e)) (.sum 25 15 0x4350430c081d4dbe06a001a3321a9181ba20a8dd704e1812260a810c00068594bc42200320f296d0634d182414bc0e)) (.sum 25 18 0x33481d40080e416706e47a8360e8e0d5274068000a33000918859c8c02ce45e1f3c2a15421399a489416743a0b3a1c23d50c919b8241d5c0e)))))) (.step 182 (.sum 24 15 0x30216c59c0f40a10680014662ce46055c85455c84e18144400142c7ec42200241c3f44188cdc121edc0e0e9404) (.sum 27 16 0x375c2d8341034055e8646e7406a00038cc10d518055ba2f000185800030a4375d108001a1b046a4300003858049508804960c34d140c)))))) (.sum 25 16 0x57406800302f060416cdca06a032834000d1990d48c02f645e6ea02a375013800c87c006436a5e21129790634d1824145c0e)))) (.sum 24 17 0xf180c24e80ba0040ac0014662ce460a5a45e2b105468704e27444a00243e52d4380df4306884223d641e15941c8cdc12442c0e))) (.sum 25 15 0x4350308bf81500060a46e0035000d1990d48c0dd10546eb8270bf913053a8614ba42200320f29690634d182414bc0e))) (.step 90 (.sum 16 10 0x30b440a830681854184e244a24221418340eb404) (.sum 24 16 0x15d0b416909c002094be706a000c6616746016745e19f85419f84e00143e001436063c3028c42214641834041249b40c)))) (.sum 25 15 0x41826896211d98f06a0012331671180b388bc07685451a0294bfe13859c8706a643028e21621550890aa83d19b412)))) (.sum 25 16 0xfa404f05a423a97c118b8206ab58034000519859c8c02ce45e24e02a1270139f4889416743852fa1900050b119b82406cc0e))))) (.step 41 (.step 175 (.sum 16 11 0x615e409030681854184e244a344424221418340eb404) (.sum 27 16 0x375c2bc2af42106820416e7406a00038cc10d518055ba2f000185800030a4375d108001a1b046a4300003858049508804960c34d140c)) (.sum 15 12 0x51358242842306810b0c149827344a586c70b06110c1e)))) (.sum 13 4 0x8bf22010d0c4a)) (.sum 25 16 0xb48b411ea26851810000207cfa903500031982ce8c016745e024c2c01ac13800287c0b4c3a059e1c06a70c01ae824e3f40c)) (.sum 26 16 0x52f05a23d4082334820000407c00051982ce46052e1178093058272c13800243e29790e8a5c4380d4d0c08cdc122b2b039398404))) (.sum 24 17 0x5a408200407c18107251906a0a20680014662ce46000445c49c05449c04e00243e0024360c0c32669422334c188cdc1206cc0e)))))))) (.sum 26 16 0x6df01e373806e000d198dbe45e21a91683760540dd8139b9c44a1b7d0e11a342e00190a8a5e41616b30486e54100517038a5e406)) (.step 52 (.sum 27 15 0x6cf01e0ef583400094661b3c8bc64f9168ca882c15e50546c2e09c1b3d0e0009215203242806fc82d20f7049201607037e406) (.step 54 (.step 53 (.sum 13 5 0x106cc353121860c0e) (.sum 25 13 0x6c906a001a3321a9168dd60b0a61854003028451a138d088606eb4283752110dd50634d1824836c0e)) (.sum 25 16 0x51c03c4d441b0cab0d00014661672301fa9178a8a0b000205049c02726a31187ea87093a4284b2012259108119b824cc7c02))))) (.step 39 (.sum 23 15 0x18481e000a3322c4601ba8b8289168aa82a15505038309c1bb0d83761507d42200f841887069a9a0c2ac412) (.sum 24 15 0xdde0780034666ef46017b45a69005469004e00642a634422dbe41a9f9418065416be0c12006410145c0e065406))))))
  h (by decide +kernel)
private theorem zLO {a q o k p v r i l j e c:ℤ}
    (site:zc3 a k p v r i l j) (strong:wz4 a k v r q i l)
    (hq:0<=q) (ho:0<=o) (size:a<=2*o+2) (qo:q%2=0) (oo:o%2=0)
    (u1:min (o+2*r) (q+2*(p-k))<=v-k) (u2:min (v-k) (q+2*(p-k))<=o+2*r)
    (u3:min (v-k) (o+2*r)<=q+2*(p-k))
    (v1:min k (2*a+4*r)<=q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)<=k)
    (v3:min (q+(v-k)) k<=2*a+4*r)
    (credit:j=0\/j=1/\4-3*l<=k/\4-3*l<=p/\4<=v+max 0 (-(a+2*r)))
    (ck:2*c=k) (ee:0<=e) (de:c+r-(c+r)%2<=2*r+e)
    (do₂:(q+o)/2-(q+o)/2%2<=e):
    0<=294*a-851*(a%2)+2*o+2*k+2360*v+2*p+2*r+10032*l-9014*j+718*e:=by
 unfold zc3 at site
 unfold wz4 at strong
 dsimp only at site strong
 obtain ⟨a0,pl,kl,ek,ev,ll,ii,il,jj,lj,pj,ch,fj,v0,reg,fr,kr,ap,rp⟩:=site
 obtain ⟨⟨_,fq⟩,_,fl⟩:=strong
 by_contra! bad
 have f0:0 <= a:=by clear*-a0;omega
 have f1:0 <= l:=by clear*-ll;omega
 have f2:0 <= (1)+(-l):=by clear*-ll;omega
 have f3:0 <= i:=by clear*-ii;omega
 have f4:0 <= j:=by clear*-jj;omega
 have f5:0 <= (1)+(-j):=by clear*-jj;omega
 have f6:0 <= (1)+(-l)+(-j):=by clear*-ll jj lj;omega
 have f7:0 <= p+(3)*l:=by clear*-pl;omega
 have f8:0 <= k+(2)*l:=by clear*-kl;omega
 have f9:0 <= p+(3)*l+(-4)*j:=by clear*-pj;omega
 have f10:(0 <= (-j)\/0 <= (-4)+k+(3)*l):=by clear*-credit;omega
 have f11:0 <= a+(2)*v+(-i)+(8)*l+(-8)*j:=by clear*-ch;omega
 have f12:0 <= a+(2)*l+(-(a%2))+(-2)*(max 0 (-(a+2*r))):=by clear*-fj;omega
 have f13:0 <= v+(4)*l+(-4)*j+(max 0 (-(a+2*r))):=by clear*-v0;omega
 have f14:0 <= (4)+k+(-2)*(max 0 (-(a+2*r))):=by clear*-kr;omega
 have f15:0 <= (1)+q+(-(max 0 (-(a+2*r)))):=by clear*-fq;omega
 have f16:0 <= (max 0 (-(a+2*r))):=by clear * -;omega
 have f17:0 <= a+(2)*r+(max 0 (-(a+2*r))):=by clear * -;omega
 have f18:(0 <= (-(max 0 (-(a+2*r))))\/0 <= (-a)+(-2)*r+(-(max 0 (-(a+2*r))))):=by clear * -;omega
 have f19:(0 <= (-l)\/(0 <= (-(max 0 (-(a+2*r))))\/0 <= (3)+v+(max 0 (-(a+2*r))))):=by clear*-fl ll;omega
 have f20:0 <= q:=by clear*-hq;omega
 have f21:0 <= o:=by clear*-ho;omega
 have f22:0 <= (2)+(-a)+(2)*o:=by clear*-size;omega
 have f23:0 <= (a%2):=by clear * -;omega
 have f24:0 <= (1)+(-(a%2)):=by clear * -;omega
 have f25:0 <= a+(-(a%2))+(-2)*(a/2):=by clear * -;omega
 have f26:0 <= (-a)+(a%2)+(2)*(a/2):=by clear * -;omega
 have f27:0 <= k+(-2)*c:=by clear*-ck;omega
 have f28:0 <= (-k)+(2)*c:=by clear*-ck;omega
 have f29:0 <= q+(-2)*(q/2):=by clear*-qo;omega
 have f30:0 <= (-q)+(2)*(q/2):=by clear*-qo;omega
 have f31:0 <= o+(-2)*(o/2):=by clear*-oo;omega
 have f32:0 <= (-o)+(2)*(o/2):=by clear*-oo;omega
 have f33:0 <= v+(-2)*(v/2):=by clear*-ev;omega
 have f34:0 <= (-v)+(2)*(v/2):=by clear*-ev;omega
 have f35:0 <= p+(-(a%2))+(-2)*(p/2):=by clear*-ap;omega
 have f36:0 <= (-p)+(a%2)+(2)*(p/2):=by clear*-ap;omega
 have f37:0 <= r+(-(a%2))+(-2)*(r/2):=by clear*-ap rp;omega
 have f38:0 <= (-r)+(a%2)+(2)*(r/2):=by clear*-ap rp;omega
 have f39:(0 <= (-o)+(-k)+v+(-2)*r\/0 <= (-q)+k+(-2)*p+v):=by clear*-u1;omega
 have f40:(0 <= o+k+(-v)+(2)*r\/0 <= (-q)+o+(2)*k+(-2)*p+(2)*r):=by clear*-u2;omega
 have f41:(0 <= q+(-k)+(2)*p+(-v)\/0 <= q+(-o)+(-2)*k+(2)*p+(-2)*r):=by clear*-u3;omega
 have f42:(0 <= q+(-2)*k+v\/0 <= (-2)*a+q+(-k)+v+(-4)*r):=by clear*-v1;omega
 have f43:(0 <= (-q)+(2)*k+(-v)\/0 <= (-2)*a+k+(-4)*r):=by clear*-v2;omega
 have f44:(0 <= (2)*a+(-q)+k+(-v)+(4)*r\/0 <= (2)*a+(-k)+(4)*r):=by clear*-v3;omega
 have f45:0 <= e:=by clear*-ee;omega
 have f46:0 <= r+c+(-2)*((c+r)/2):=by clear * -;omega
 have f47:0 <= (1)+(-r)+(-c)+(2)*((c+r)/2):=by clear * -;omega
 have f48:0 <= (2)*r+e+(-2)*((c+r)/2):=by clear*-de;omega
 have f49:0 <= q+o+(-4)*((q+o)/4):=by clear * -;omega
 have f50:0 <= (3)+(-q)+(-o)+(4)*((q+o)/4):=by clear * -;omega
 have f51:0 <= (-1)+(-294)*a+(-2)*o+(-2)*k+(-2)*p+(-2360)*v+(-2)*r+(-10032)*l+(9014)*j+(-718)*e+(851)*(a%2):=by clear*-bad;omega
 have f52:(0 <= (-(a%2))\/0 <= (-1)+(a%2)):=by clear * -;omega
 have f53:(0 <= (-l)\/0 <= (-1)+l):=by clear * -;omega
 have f54:(0 <= (-1)+(-(p/2))\/0 <= (p/2)):=by clear * -;omega
 have f55:(0 <= (-1)+(-(r/2))\/0 <= (r/2)):=by clear * -;omega
 have f56:(0 <= (2)+(-a)\/0 <= (-3)+a):=by clear * -;omega
 have f57:(0 <= (-(a/2))\/0 <= (-1)+(a/2)):=by clear * -;omega
 have f58:(0 <= (-1)+(-r)\/0 <= r):=by clear * -;omega
 have f59:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=by clear * -;omega
 have f60:(0 <= (-1)+(-((c+r)/2))\/0 <= ((c+r)/2)):=by clear * -;omega
 have f61:(0 <= (1)+(-e)\/0 <= (-2)+e):=by clear * -;omega
 have f62:(0 <= (-(o/2))\/0 <= (-1)+(o/2)):=by clear * -;omega
 have f63:(0 <= (-1)+(-(v/2))\/0 <= (v/2)):=by clear * -;omega
 have f64:(0 <= (-4)+(-r)\/0 <= (3)+r):=by clear * -;omega
 have f65:(0 <= (-2)+(-((c+r)/2))\/0 <= (1)+((c+r)/2)):=by clear * -;omega
 have f66:(0 <= (1)+(-c)\/0 <= (-2)+c):=by clear * -;omega
 have f67:(0 <= (-2)+(-(r/2))\/0 <= (1)+(r/2)):=by clear * -;omega
 have f68:(0 <= (8)+(-a)\/0 <= (-9)+a):=by clear * -;omega
 have f69:(0 <= (3)+(-o)\/0 <= (-4)+o):=by clear * -;omega
 have f70:(0 <= (4)+(-(a/2))\/0 <= (-5)+(a/2)):=by clear * -;omega
 have f71:(0 <= (7)+(-k)\/0 <= (-8)+k):=by clear * -;omega
 have f72:(0 <= (-4)+(-(r/2))\/0 <= (3)+(r/2)):=by clear * -;omega
 have f73:(0 <= (4)+(-o)\/0 <= (-5)+o):=by clear * -;omega
 have f74:(0 <= (2)+(-(o/2))\/0 <= (-3)+(o/2)):=by clear * -;omega
 have f75:(0 <= (5)+(-(a/2))\/0 <= (-6)+(a/2)):=by clear * -;omega
 have f76:(0 <= (9)+(-k)\/0 <= (-10)+k):=by clear * -;omega
 have f77:(0 <= (-6)+(-v)\/0 <= (5)+v):=by clear * -;omega
 have f78:(0 <= (5)+(-c)\/0 <= (-6)+c):=by clear * -;omega
 have f79:(0 <= (-5)+(-(r/2))\/0 <= (4)+(r/2)):=by clear * -;omega
 have f80:(0 <= (-3)+(-((c+r)/2))\/0 <= (2)+((c+r)/2)):=by clear * -;omega
 have f81:(0 <= (16)+(-a)\/0 <= (-17)+a):=by clear * -;omega
 have f82:(0 <= (7)+(-o)\/0 <= (-8)+o):=by clear * -;omega
 have f83:(0 <= (8)+(-(a/2))\/0 <= (-9)+(a/2)):=by clear * -;omega
 have f84:(0 <= (-7)+(-(r/2))\/0 <= (6)+(r/2)):=by clear * -;omega
 have f85:(0 <= (8)+(-o)\/0 <= (-9)+o):=by clear * -;omega
 have f86:(0 <= (4)+(-(o/2))\/0 <= (-5)+(o/2)):=by clear * -;omega
 have f87:(0 <= (-5)+(-(v/2))\/0 <= (4)+(v/2)):=by clear * -;omega
 have f88:(0 <= (9)+(-c)\/0 <= (-10)+c):=by clear * -;omega
 have f89:(0 <= (-8)+(-(r/2))\/0 <= (7)+(r/2)):=by clear * -;omega
 have f90:(0 <= (-11)+(-v)\/0 <= (10)+v):=by clear * -;omega
 have f91:(0 <= (10)+(-c)\/0 <= (-11)+c):=by clear * -;omega
 have f92:(0 <= (-17)+(-r)\/0 <= (16)+r):=by clear * -;omega
 have f93:(0 <= (-9)+(-(r/2))\/0 <= (8)+(r/2)):=by clear * -;omega
 have f94:(0 <= (5)+(-(o/2))\/0 <= (-6)+(o/2)):=by clear * -;omega
 have f95:(0 <= (10)+(-q)\/0 <= (-11)+q):=by clear * -;omega
 have f96:(0 <= (5)+(-(q/2))\/0 <= (-6)+(q/2)):=by clear * -;omega
 have f97:(0 <= (-4)+(-((c+r)/2))\/0 <= (3)+((c+r)/2)):=by clear * -;omega
 have f98:(0 <= (-20)+(-r)\/0 <= (19)+r):=by clear * -;omega
 have f99:(0 <= (-7)+(-(v/2))\/0 <= (6)+(v/2)):=by clear * -;omega
 have f100:(0 <= (13)+(-c)\/0 <= (-14)+c):=by clear * -;omega
 have f101:(0 <= (6)+(-(o/2))\/0 <= (-7)+(o/2)):=by clear * -;omega
 have f102:(0 <= (-11)+(-(r/2))\/0 <= (10)+(r/2)):=by clear * -;omega
 have f103:(0 <= (13)+(-q)\/0 <= (-14)+q):=by clear * -;omega
 have f104:(0 <= (-5)+(-((c+r)/2))\/0 <= (4)+((c+r)/2)):=by clear * -;omega
 have f105:(0 <= (-26)+(-r)\/0 <= (25)+r):=by clear * -;omega
 have f106:(0 <= (16)+(-o)\/0 <= (-17)+o):=by clear * -;omega
 have f107:(0 <= (8)+(-(o/2))\/0 <= (-9)+(o/2)):=by clear * -;omega
 have f108:(0 <= (17)+(-(a/2))\/0 <= (-18)+(a/2)):=by clear * -;omega
 have f109:(0 <= (16)+(-q)\/0 <= (-17)+q):=by clear * -;omega
 have f110:(0 <= (8)+(-(q/2))\/0 <= (-9)+(q/2)):=by clear * -;omega
 have f111:(0 <= (-14)+(-(r/2))\/0 <= (13)+(r/2)):=by clear * -;omega
 have f112:(0 <= (36)+(-k)\/0 <= (-37)+k):=by clear * -;omega
 have f113:(0 <= (18)+(-c)\/0 <= (-19)+c):=by clear * -;omega
 have f114:(0 <= (8)+(-((q+o)/4))\/0 <= (-9)+((q+o)/4)):=by clear * -;omega
 have f115:(0 <= (37)+(-a)\/0 <= (-38)+a):=by clear * -;omega
 have f116:(0 <= (-29)+(-r)\/0 <= (28)+r):=by clear * -;omega
 have f117:(0 <= (-15)+(-(r/2))\/0 <= (14)+(r/2)):=by clear * -;omega
 have f118:(0 <= (19)+(-c)\/0 <= (-20)+c):=by clear * -;omega
 have f119:(0 <= (19)+(-q)\/0 <= (-20)+q):=by clear * -;omega
 have f120:(0 <= (-j)\/0 <= (-1)+j):=by clear * -;omega
 have f121:(0 <= (9)+(-(o/2))\/0 <= (-10)+(o/2)):=by clear * -;omega
 have f122:(0 <= (-6)+(-((c+r)/2))\/0 <= (5)+((c+r)/2)):=by clear * -;omega
 have f123:(0 <= (-32)+(-r)\/0 <= (31)+r):=by clear * -;omega
 have f124:(0 <= (-11)+(-(v/2))\/0 <= (10)+(v/2)):=by clear * -;omega
 have f125:(0 <= (21)+(-c)\/0 <= (-22)+c):=by clear * -;omega
 have f126:(0 <= (10)+(-(o/2))\/0 <= (-11)+(o/2)):=by clear * -;omega
 have f127:(0 <= (-17)+(-(r/2))\/0 <= (16)+(r/2)):=by clear * -;omega
 have f128:(0 <= (45)+(-a)\/0 <= (-46)+a):=by clear * -;omega
 have f129:(0 <= (-35)+(-r)\/0 <= (34)+r):=by clear * -;omega
 have f130:(0 <= (-18)+(-(r/2))\/0 <= (17)+(r/2)):=by clear * -;omega
 have f131:(0 <= (23)+(-c)\/0 <= (-24)+c):=by clear * -;omega
 have f132:(0 <= (23)+(-q)\/0 <= (-24)+q):=by clear * -;omega
 have f133:(0 <= (11)+(-(o/2))\/0 <= (-12)+(o/2)):=by clear * -;omega
 have f134:(0 <= (-7)+(-((c+r)/2))\/0 <= (6)+((c+r)/2)):=by clear * -;omega
 have f135:(0 <= (-13)+(-(v/2))\/0 <= (12)+(v/2)):=by clear * -;omega
 have f136:(0 <= (25)+(-c)\/0 <= (-26)+c):=by clear * -;omega
 have f137:(0 <= (25)+(-q)\/0 <= (-26)+q):=by clear * -;omega
 have f138:(0 <= (12)+(-(o/2))\/0 <= (-13)+(o/2)):=by clear * -;omega
 have f139:(0 <= (-20)+(-(r/2))\/0 <= (19)+(r/2)):=by clear * -;omega
 have f140:(0 <= (53)+(-a)\/0 <= (-54)+a):=by clear * -;omega
 have f141:(0 <= (-8)+(-((c+r)/2))\/0 <= (7)+((c+r)/2)):=by clear * -;omega
 have f142:(0 <= (-22)+(-(r/2))\/0 <= (21)+(r/2)):=by clear * -;omega
 have f143:(0 <= (28)+(-o)\/0 <= (-29)+o):=by clear * -;omega
 have f144:(0 <= (14)+(-(o/2))\/0 <= (-15)+(o/2)):=by clear * -;omega
 have f145:(0 <= (-15)+(-(v/2))\/0 <= (14)+(v/2)):=by clear * -;omega
 have f146:(0 <= (29)+(-c)\/0 <= (-30)+c):=by clear * -;omega
 have f147:(0 <= (29)+(-q)\/0 <= (-30)+q):=by clear * -;omega
 have f148:(0 <= (74)+(-e)\/0 <= (-75)+e):=by clear * -;omega
 have f149:(0 <= (60)+(-k)\/0 <= (-61)+k):=by clear * -;omega
 have f150:(0 <= (30)+(-c)\/0 <= (-31)+c):=by clear * -;omega
 have f151:(0 <= (30)+(-q)\/0 <= (-31)+q):=by clear * -;omega
 have f152:(0 <= (15)+(-(q/2))\/0 <= (-16)+(q/2)):=by clear * -;omega
 have f153:(0 <= (-49)+(-r)\/0 <= (48)+r):=by clear * -;omega
 have f154:(0 <= (-25)+(-(r/2))\/0 <= (24)+(r/2)):=by clear * -;omega
 have f155:(0 <= (-17)+(-(v/2))\/0 <= (16)+(v/2)):=by clear * -;omega
 have f156:(0 <= (33)+(-c)\/0 <= (-34)+c):=by clear * -;omega
 have f157:(0 <= (33)+(-q)\/0 <= (-34)+q):=by clear * -;omega
 have f158:(0 <= (33)+(-o)\/0 <= (-34)+o):=by clear * -;omega
 have f159:(0 <= (68)+(-k)\/0 <= (-69)+k):=by clear * -;omega
 have f160:(0 <= (34)+(-c)\/0 <= (-35)+c):=by clear * -;omega
 have f161:(0 <= (-27)+(-(r/2))\/0 <= (26)+(r/2)):=by clear * -;omega
 have f162:(0 <= (17)+(-(q/2))\/0 <= (-18)+(q/2)):=by clear * -;omega
 have f163:(0 <= (-28)+(-(r/2))\/0 <= (27)+(r/2)):=by clear * -;omega
 have f164:(0 <= (-19)+(-(v/2))\/0 <= (18)+(v/2)):=by clear * -;omega
 have f165:(0 <= (37)+(-c)\/0 <= (-38)+c):=by clear * -;omega
 have f166:(0 <= (37)+(-q)\/0 <= (-38)+q):=by clear * -;omega
 have f167:(0 <= (38)+(-c)\/0 <= (-39)+c):=by clear * -;omega
 have f168:(0 <= (38)+(-q)\/0 <= (-39)+q):=by clear * -;omega
 have f169:(0 <= (19)+(-(q/2))\/0 <= (-20)+(q/2)):=by clear * -;omega
 have f170:(0 <= (40)+(-c)\/0 <= (-41)+c):=by clear * -;omega
 have f171:(0 <= (40)+(-q)\/0 <= (-41)+q):=by clear * -;omega
 have f172:(0 <= (16)+(-(a/2))\/0 <= (-17)+(a/2)):=by clear * -;omega
 have f173:(0 <= (-8)+(-(v/2))\/0 <= (7)+(v/2)):=by clear * -;omega
 have f174:(0 <= (13)+(-a)\/0 <= (-14)+a):=by clear * -;omega
 have f175:(0 <= (-4)+(-(v/2))\/0 <= (3)+(v/2)):=by clear * -;omega
 have f176:(0 <= (6)+(-e)\/0 <= (-7)+e):=by clear * -;omega
 have f177:(0 <= (-3)+(-v)\/0 <= (2)+v):=by clear * -;omega
 have f178:(0 <= (-2)+(-(v/2))\/0 <= (1)+(v/2)):=by clear * -;omega
 have f179:(0 <= (-2)+(-r)\/0 <= (1)+r):=by clear * -;omega
 have f180:(0 <= (-(q/2))\/0 <= (-1)+(q/2)):=by clear * -;omega
 have f181:(0 <= (1)+(-(a/2))\/0 <= (-2)+(a/2)):=by clear * -;omega
 have f182:(0 <= (-10)+(-(v/2))\/0 <= (9)+(v/2)):=by clear * -;omega
 have f183:(0 <= (3)+(-(q/2))\/0 <= (-4)+(q/2)):=by clear * -;omega
 have f184:(0 <= (6)+(-o)\/0 <= (-7)+o):=by clear * -;omega
 have f185:(0 <= (7)+(-(a/2))\/0 <= (-8)+(a/2)):=by clear * -;omega
 have f186:(0 <= (-2)+(-(p/2))\/0 <= (1)+(p/2)):=by clear * -;omega
 have f187:(0 <= (-q)\/0 <= (-1)+q):=by clear * -;omega
 have f188:(0 <= (-12)+(-(r/2))\/0 <= (11)+(r/2)):=by clear * -;omega
 have f189:(0 <= (-21)+(-(r/2))\/0 <= (20)+(r/2)):=by clear * -;omega
 have f190:(0 <= (-6)+(-(r/2))\/0 <= (5)+(r/2)):=by clear * -;omega
 have f191:(0 <= (-3)+(-(r/2))\/0 <= (2)+(r/2)):=by clear * -;omega
 have f192:(0 <= (2)+(-(q/2))\/0 <= (-3)+(q/2)):=by clear * -;omega
 have f193:(0 <= (-10)+(-r)\/0 <= (9)+r):=by clear * -;omega
 have f194:(0 <= (-6)+(-(v/2))\/0 <= (5)+(v/2)):=by clear * -;omega
 have f195:(0 <= (1)+(-q)\/0 <= (-2)+q):=by clear * -;omega
 have f196:(0 <= (-1)+(-c)\/0 <= c):=by clear * -;omega
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf a) (.leaf l)) (.branch 3 (.leaf i) (.branch 4 (.leaf j) (.leaf p)))) (.branch 8 (.branch 6 (.leaf k) (.branch 7 (.leaf v) (.leaf (a%2)))) (.branch 9 (.leaf (max 0 (-(a+2*r)))) (.branch 10 (.leaf q) (.leaf r))))) (.branch 16 (.branch 13 (.branch 12 (.leaf o) (.leaf (a/2))) (.branch 14 (.leaf c) (.branch 15 (.leaf (q/2)) (.leaf (o/2))))) (.branch 19 (.branch 17 (.leaf (v/2)) (.branch 18 (.leaf (p/2)) (.leaf (r/2)))) (.branch 20 (.leaf e) (.branch 21 (.leaf ((c+r)/2)) (.leaf ((q+o)/4))))))) ⟨⟨⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨f10,f11⟩⟩⟩⟩,⟨⟨⟨f12,⟨f13,f14⟩⟩,⟨f15,⟨f16,f17⟩⟩⟩,⟨⟨f18,⟨f19,f20⟩⟩,⟨f21,⟨f22,f23⟩⟩⟩⟩⟩,⟨⟨⟨⟨f24,⟨f25,f26⟩⟩,⟨f27,⟨f28,f29⟩⟩⟩,⟨⟨f30,⟨f31,f32⟩⟩,⟨f33,⟨f34,f35⟩⟩⟩⟩,⟨⟨⟨f36,⟨f37,f38⟩⟩,⟨f39,⟨f40,f41⟩⟩⟩,⟨⟨f42,⟨f43,f44⟩⟩,⟨⟨f45,f46⟩,⟨f47,f48⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f49,⟨f50,f51⟩⟩,⟨f52,⟨f53,f54⟩⟩⟩,⟨⟨f55,⟨f56,f57⟩⟩,⟨f58,⟨f59,f60⟩⟩⟩⟩,⟨⟨⟨f61,⟨f62,f63⟩⟩,⟨f64,⟨f65,f66⟩⟩⟩,⟨⟨f67,⟨f68,f69⟩⟩,⟨f70,⟨f71,f72⟩⟩⟩⟩⟩,⟨⟨⟨⟨f73,⟨f74,f75⟩⟩,⟨f76,⟨f77,f78⟩⟩⟩,⟨⟨f79,⟨f80,f81⟩⟩,⟨f82,⟨f83,f84⟩⟩⟩⟩,⟨⟨⟨f85,⟨f86,f87⟩⟩,⟨f88,⟨f89,f90⟩⟩⟩,⟨⟨f91,⟨f92,f93⟩⟩,⟨⟨f94,f95⟩,⟨f96,f97⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨f98,⟨f99,f100⟩⟩,⟨f101,⟨f102,f103⟩⟩⟩,⟨⟨f104,⟨f105,f106⟩⟩,⟨f107,⟨f108,f109⟩⟩⟩⟩,⟨⟨⟨f110,⟨f111,f112⟩⟩,⟨f113,⟨f114,f115⟩⟩⟩,⟨⟨f116,⟨f117,f118⟩⟩,⟨f119,⟨f120,f121⟩⟩⟩⟩⟩,⟨⟨⟨⟨f122,⟨f123,f124⟩⟩,⟨f125,⟨f126,f127⟩⟩⟩,⟨⟨f128,⟨f129,f130⟩⟩,⟨f131,⟨f132,f133⟩⟩⟩⟩,⟨⟨⟨f134,⟨f135,f136⟩⟩,⟨f137,⟨f138,f139⟩⟩⟩,⟨⟨f140,⟨f141,f142⟩⟩,⟨⟨f143,f144⟩,⟨f145,f146⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f147,⟨f148,f149⟩⟩,⟨f150,⟨f151,f152⟩⟩⟩,⟨⟨f153,⟨f154,f155⟩⟩,⟨f156,⟨f157,f158⟩⟩⟩⟩,⟨⟨⟨f159,⟨f160,f161⟩⟩,⟨f162,⟨f163,f164⟩⟩⟩,⟨⟨f165,⟨f166,f167⟩⟩,⟨⟨f168,f169⟩,⟨f170,f171⟩⟩⟩⟩⟩,⟨⟨⟨⟨f172,⟨f173,f174⟩⟩,⟨f175,⟨f176,f177⟩⟩⟩,⟨⟨f178,⟨f179,f180⟩⟩,⟨f181,⟨f182,f183⟩⟩⟩⟩,⟨⟨⟨f184,⟨f185,f186⟩⟩,⟨f187,⟨f188,f189⟩⟩⟩,⟨⟨f190,⟨f191,f192⟩⟩,⟨⟨f193,f194⟩,⟨f195,f196⟩⟩⟩⟩⟩⟩⟩⟩
end SquareE
namespace SquareF
set_option maxHeartbeats 16000000
open ugQ
private def tbl:Lean.RArray Formula:=(.branch 39 (.branch 19 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.var 1)))) (.branch 3 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 1))))) (.leaf (.le (.num 0) (.var 2))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.neg (.var 2)) (.var 1)))) (.leaf (.le (.num 0) (.var 3)))) (.branch 7 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 1))) (.neg (.var 3))))) (.branch 8 (.leaf (.le (.num 0) (.add (.var 4) (.mulL (3) (.var 1))))) (.leaf (.le (.num 0) (.add (.var 5) (.mulL (2) (.var 1))))))))) (.branch 14 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.var 4) (.mulL (3) (.var 1))) (.mulL (-4) (.var 3))))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.add (.neg (.num 4)) (.var 5)) (.mulL (3) (.var 1))))))) (.branch 12 (.leaf (.le (.num 0) (.add (.add (.add (.add (.var 0) (.mulL (2) (.var 6))) (.neg (.var 2))) (.mulL (8) (.var 1))) (.mulL (-8) (.var 3))))) (.branch 13 (.leaf (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (2) (.var 1))) (.neg (.var 7))) (.mulL (-2) (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.add (.var 6) (.mulL (4) (.var 1))) (.mulL (-4) (.var 3))) (.var 8))))))) (.branch 16 (.branch 15 (.leaf (.le (.num 0) (.add (.add (.num 4) (.var 5)) (.mulL (-2) (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.var 9)) (.neg (.var 8)))))) (.branch 17 (.leaf (.le (.num 0) (.var 8))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL (2) (.var 10))) (.var 8)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.add (.add (.neg (.var 0)) (.mulL (-2) (.var 10))) (.neg (.var 8))))))))))) (.branch 29 (.branch 24 (.branch 21 (.branch 20 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.neg (.var 0))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 0))) (.alt (.le (.num 0) (.add (.neg (.num 5)) (.neg (.var 6)))) (.alt (.le (.num 0) (.add (.num 3) (.var 6))) (.le (.num 0) (.var 10)))))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.add (.num 4) (.var 6))) (.le (.num 0) (.add (.add (.num 2) (.var 6)) (.var 8))))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.add (.add (.num 3) (.var 6)) (.var 8)))))) (.branch 23 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.var 11)))))) (.branch 26 (.branch 25 (.leaf (.le (.num 0) (.add (.add (.num 2) (.neg (.var 0))) (.mulL (2) (.var 11))))) (.leaf (.le (.num 0) (.var 7)))) (.branch 27 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 7))))) (.branch 28 (.leaf (.le (.num 0) (.add (.add (.var 0) (.neg (.var 7))) (.mulL (-2) (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.neg (.var 0)) (.var 7)) (.mulL (2) (.var 12))))))))) (.branch 34 (.branch 31 (.branch 30 (.leaf (.le (.num 0) (.add (.var 5) (.mulL (-2) (.var 13))))) (.leaf (.le (.num 0) (.add (.neg (.var 5)) (.mulL (2) (.var 13)))))) (.branch 32 (.leaf (.le (.num 0) (.add (.var 9) (.mulL (-2) (.var 14))))) (.branch 33 (.leaf (.le (.num 0) (.add (.neg (.var 9)) (.mulL (2) (.var 14))))) (.leaf (.le (.num 0) (.add (.var 11) (.mulL (-2) (.var 15)))))))) (.branch 36 (.branch 35 (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.mulL (2) (.var 15))))) (.leaf (.le (.num 0) (.add (.var 6) (.mulL (-2) (.var 16)))))) (.branch 37 (.leaf (.le (.num 0) (.add (.neg (.var 6)) (.mulL (2) (.var 16))))) (.branch 38 (.leaf (.le (.num 0) (.add (.add (.var 4) (.neg (.var 7))) (.mulL (-2) (.var 17))))) (.leaf (.le (.num 0) (.add (.add (.neg (.var 4)) (.var 7)) (.mulL (2) (.var 17))))))))))) (.branch 59 (.branch 49 (.branch 44 (.branch 41 (.branch 40 (.leaf (.le (.num 0) (.add (.add (.var 10) (.neg (.var 7))) (.mulL (-2) (.var 18))))) (.leaf (.le (.num 0) (.add (.add (.neg (.var 10)) (.var 7)) (.mulL (2) (.var 18)))))) (.branch 42 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.neg (.var 11)) (.neg (.var 5))) (.var 6)) (.mulL (-2) (.var 10)))) (.le (.num 0) (.add (.add (.add (.neg (.var 9)) (.var 5)) (.mulL (-2) (.var 4))) (.var 6))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 11) (.var 5)) (.neg (.var 6))) (.mulL (2) (.var 10)))) (.le (.num 0) (.add (.add (.add (.add (.neg (.var 9)) (.var 11)) (.mulL (2) (.var 5))) (.mulL (-2) (.var 4))) (.mulL (2) (.var 10)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.var 9) (.neg (.var 5))) (.mulL (2) (.var 4))) (.neg (.var 6)))) (.le (.num 0) (.add (.add (.add (.add (.var 9) (.neg (.var 11))) (.mulL (-2) (.var 5))) (.mulL (2) (.var 4))) (.mulL (-2) (.var 10))))))))) (.branch 46 (.branch 45 (.leaf (.alt (.le (.num 0) (.add (.add (.var 9) (.mulL (-2) (.var 5))) (.var 6))) (.le (.num 0) (.add (.add (.add (.add (.mulL (-2) (.var 0)) (.var 9)) (.neg (.var 5))) (.var 6)) (.mulL (-4) (.var 10)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 9)) (.mulL (2) (.var 5))) (.neg (.var 6)))) (.le (.num 0) (.add (.add (.mulL (-2) (.var 0)) (.var 5)) (.mulL (-4) (.var 10))))))) (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.add (.mulL (2) (.var 0)) (.neg (.var 9))) (.var 5)) (.neg (.var 6))) (.mulL (4) (.var 10)))) (.le (.num 0) (.add (.add (.mulL (2) (.var 0)) (.neg (.var 5))) (.mulL (4) (.var 10)))))) (.branch 48 (.leaf (.le (.num 0) (.add (.add (.add (.var 5) (.neg (.var 4))) (.var 10)) (.mulL (-4) (.var 19))))) (.leaf (.le (.num 0) (.add (.add (.add (.neg (.var 5)) (.var 4)) (.neg (.var 10))) (.mulL (4) (.var 19))))))))) (.branch 54 (.branch 51 (.branch 50 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-161795) (.var 0))) (.mulL (-2) (.var 11))) (.mulL (-13091) (.var 4))) (.mulL (-202225) (.var 6))) (.mulL (-80894) (.var 10))) (.mulL (326704) (.var 2))) (.mulL (-1000032) (.var 1))) (.mulL (362424) (.var 3))) (.mulL (229601) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7)))))) (.branch 52 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))) (.branch 53 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 5)))) (.le (.num 0) (.add (.num 1) (.var 5))))) (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.add (.neg (.num 1)) (.var 9)))))))) (.branch 56 (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 17)))) (.le (.num 0) (.add (.num 1) (.var 17)))))) (.branch 57 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 4)) (.neg (.var 6)))) (.le (.num 0) (.add (.num 3) (.var 6))))) (.branch 58 (.leaf (.alt (.le (.num 0) (.neg (.var 12))) (.le (.num 0) (.add (.neg (.num 1)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 3)) (.neg (.var 4)))) (.le (.num 0) (.add (.num 2) (.var 4)))))))))) (.branch 69 (.branch 64 (.branch 61 (.branch 60 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 10)))) (.le (.num 0) (.var 10)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 5)))) (.le (.num 0) (.var 5))))) (.branch 62 (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1))))) (.branch 63 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 17)))) (.le (.num 0) (.var 17)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 19)))) (.le (.num 0) (.var 19))))))) (.branch 66 (.branch 65 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 18)))) (.le (.num 0) (.add (.num 1) (.var 18))))) (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14)))))) (.branch 67 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 18)))) (.le (.num 0) (.var 18)))) (.branch 68 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 10)))) (.le (.num 0) (.add (.num 1) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 13)))) (.le (.num 0) (.var 13)))))))) (.branch 74 (.branch 71 (.branch 70 (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 0)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 12)))) (.le (.num 0) (.var 12))))) (.branch 72 (.leaf (.alt (.le (.num 0) (.neg (.var 19))) (.le (.num 0) (.add (.neg (.num 1)) (.var 19))))) (.branch 73 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 3)) (.neg (.var 6)))) (.le (.num 0) (.add (.num 2) (.var 6))))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.add (.neg (.num 1)) (.var 15)))))))) (.branch 76 (.branch 75 (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 13))) (.le (.num 0) (.add (.neg (.num 1)) (.var 13)))))) (.branch 77 (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))) (.branch 78 (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 11))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 16)))) (.le (.num 0) (.add (.num 1) (.var 16))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 50 (.step 43 (.step 51 (.sum 31 11 0x6f80e19998f0c32000014620000485c277fd088277fe0c18af8c160664681db4031028d99a2040000c400) (.step 45 (.step 19 (.sum 12 2 0x866826) (.step 19 (.step 46 (.step 56 (.sum 15 6 0x8380866104c305a2054404) (.sum 33 12 0x1a48a0383d8c30198696e60c80000146200cc8c2e0066461580000485c06adc42201ab720c161ee10328be788101a496400)) (.step 56 (.sum 15 6 0x8380866104c305a2054404) (.sum 33 12 0x1b1e58383f37a0198701c20c8000014620277fc2e00d122168033230ac0000242e00d5ba16161ee1032994308101da04400))) (.step 19 (.step 20 (.sum 12 2 0x866828) (.step 20 (.step 42 (.step 41 (.step 46 (.sum 33 13 0xfcde80661c07083200000518809dff0b80199185601ab7029006ae10c0692280501bf4e02601ab721100d5b9078b0f708194ca18408) (.sum 33 11 0x3727e8198701c20c8000014620277f42e00000815062be60501da0602601991a09013bf3040976588192c62a408)) (.step 46 (.sum 33 12 0x7b1860330d2dcc190000028c40199185c00cc8c2b0000050c0692280501a4970260356e21100d5b9060b0f7081945f3c408) (.sum 32 12 0xa1624066380e10640000146204efe85c0000205404efc85204efcc2c2c6f68281da060260d11c4122434840cf1254408))) (.step 46 (.sum 33 12 0x7b1860330d2dcc190000028c40199185c00cc8c2b0000050c0692280501a4970260356e21100d5b9060b0f7081945f3c408) (.sum 33 12 0x6e4f10330e0384190000028c404efe85c0000102a0000090b062be20501da0602601993a09013beb040976388192c612408))) (.step 46 (.sum 33 12 0x60cfc033069ba4190000028c40199185c00cc8c2b0000050c0692280500000d0260356e2110767e1060b0f7081911628408) (.sum 33 12 0x5f8008330913a0190000028c404eff85c00000a180c57c40a013c1804c04effc1c09dfca0c00cc8d048976588190ec31408)))) (.step 19 (.step 20 (.sum 12 2 0x866828) (.step 20 (.sum 12 2 0x828826) (.step 46 (.sum 33 12 0x60cef033069b70190000028c40199185c00cc8c2b0000050c06925c0500001a0260356e211076815060b0f708191160e408) (.sum 31 12 0x507d40cc95f4c1900000a3104eff85c00002860bc06c0a09e0c01304effc1c2521c8302c3dd0581991a076cf23408)))) (.step 19 (.step 46 (.sum 33 12 0x7b1860330d2dcc190000028c40199185c00cc8c2b0000090b86922804c06adc42201ab720c161ee10328be788101a496400) (.sum 33 12 0x7e6f40330e0384190000028c404eff85c01a2442d0066461580000485c01ab742c1b1e5813161ee1032994308101da04400)) (.step 57 (.step 41 (.sum 32 12 0x56f6f066380e1064000014621e72605a019918563b4ba8523b4bcc2e1cd94c2c8a5730260b0f74169baa84081c70c400) (.step 54 (.step 44 (.step 52 (.sum 15 10 0x839206810cc219082d0c382858305a2054404) (.sum 33 12 0x1a48a03619e25a1a1f9bd00cc380e106400000a310cbe0a160033230ac0000242e09dff013161ee10329943081027803400)) (.sum 33 12 0xf393036188198198701c20c8000014620f39302d1196c616012ecb0a40000242e969620130587b90496392c810b4366400)) (.step 44 (.step 55 (.sum 13 5 0x106e432313181dc04) (.sum 33 13 0x8cb6306e0c57c43624c2641981b7400c800001c620c57c42c0c57c41488cb638940000342e0ecfe813084b9504a155c28103b404c00)) (.sum 31 11 0x1abd0199c07083200001462315f10b062be21480001217767e00262c3dc82479c9903ab39220458df4400)))) (.sum 31 11 0x768541c949eb432000014621da1586c000090b89dff01318af8c160664681db4031029b89be0412004c04))))))) (.step 44 (.step 41 (.step 55 (.sum 13 5 0x106e432313181dc04) (.step 19 (.sum 12 2 0x866826) (.step 19 (.sum 31 13 0x332306e5ee160cc2e78c190000063118af88520332389462be70b8c5794131d9f84221d9f883062be304161ee20657523408) (.step 19 (.step 20 (.sum 12 2 0x866828) (.step 20 (.sum 33 12 0x33230373cbfa41985fd7d0c80000146201991a250000050c062be205018b0582604effa11013bff060b0f7081942c19408) (.sum 32 12 0x332306e60cfc0660b9e306400000c6201991c4a00000c3018af88280000682604effc220ecfc4182c3dc40c88b14408))) (.step 19 (.step 20 (.sum 12 2 0x866828) (.step 20 (.sum 12 2 0x828826) (.sum 32 12 0x733f98661c07086400000c621da050520ed0343018b058281da1202622904c221da0541c01991c1225d9640c9b211c08))) (.step 19 (.sum 33 13 0x996906e913680330ee26e190000038c418b048520265a625062c1f0b862bca04c2780342209e00e0c062c13041097288199a118408) (.sum 32 11 0x58900866380e1064000014621e72605a1e7260521e72842eca6e202609765c16033234129edcb4085aee9c00))))))) (.step 55 (.sum 13 5 0x106e432313181dc04) (.sum 34 14 0x6789681bad8fbb06600000d188315f105818af88148cf12d44a0d6e230c80000642e0c57c50b01d9fd42203b3fb0610972840cf2112d0204a10dc00))) (.step 41 (.step 55 (.sum 13 5 0x106e432313181dc04) (.step 19 (.sum 12 2 0x866826) (.step 19 (.sum 31 13 0x332306e5ee160cc2e78c190000063118af88520332389462be70b8c5794131d9f84221d9f883062be304161ee20657523408) (.step 19 (.step 20 (.sum 12 2 0x866828) (.step 20 (.sum 33 12 0x33230373cbfa41985fd7d0c80000146201991a250000050c062be205018b0582604effa11013bff060b0f7081942c19408) (.sum 32 12 0x332306e60cfc0660b9e306400000c6201991c4a00000c3018af88280000682604effc220ecfc4182c3dc40c88b14408))) (.step 19 (.step 20 (.sum 12 2 0x866828) (.step 20 (.sum 12 2 0x828826) (.sum 32 12 0x733f98661c07086400000c621da050520ed0343018b058281da1202622904c221da0541c01991c1225d9640c9b211c08))) (.step 19 (.sum 33 13 0x996906e913680330ee26e190000038c418b048520265a625062c1f0b862bca04c2780342209e00e0c062c13041097288199a118408) (.sum 32 11 0x58900866380e1064000014621e72605a1e7260521e72842eca6e202609765c16033234129edcb4085aee9c00))))))) (.step 55 (.sum 13 5 0x106e432313181dc04) (.sum 33 13 0x6922806e60cfc033000005188315f10b018af88521a48a2250688ad0c80000485c3b3f04220ecfc20c161ee103222c508100000c400)))))) (.step 41 (.step 46 (.step 18 (.sum 29 12 0xe03843200003188d0f90a4687dc2e68768122ddf108832e28348485c16343e6080664703b8c28815f992c08) (.step 51 (.sum 31 12 0x37bfb0cccc76e1900000a310000c0520001c85c2782d0882782e0c18af2c16000188200cc8d03b67ee2051b340408) (.step 20 (.sum 12 2 0x866828) (.step 20 (.step 19 (.sum 12 2 0x866826) (.step 19 (.sum 31 12 0x83c110cc701c219000006311d9f805c6c9e10a4d93c70b8ecfc216277ee8260332382462be30412ecb20669c20c08) (.step 19 (.sum 33 13 0xfcde80661c07083200000518809dff0b80199185600dee429006ae10c0692280501bf4e02601ab721100d5b9078b0f708194ca18408) (.step 19 (.sum 12 2 0x828826) (.step 19 (.sum 33 12 0x72f600330e0384190000028c413c0185c00cc8c2b0701ca1483b40c85c1227042c148c001302de51040b0f7081935af0408) (.sum 31 11 0x107822198e03843200000c62315f10a462be70b9d9f801301991c12315f1820976590334e1060413c01c00)))))) (.sum 33 13 0xfcde80661c0708320000051883e72b0b8019918560e0394290768190b800030858349140280b7940120767b1078b0f708194ca18408))))) (.step 51 (.sum 31 12 0x37bfb0cccc76e1900000a310000c0520001c85c2782d0882782e0c18af2c16000188200cc8d03b67ee2051b340408) (.step 20 (.sum 12 2 0x866828) (.step 20 (.step 45 (.step 19 (.sum 12 2 0x866826) (.step 19 (.sum 32 12 0x56f6f066380e106400001462452b985c639df85a019918567ede28528077642e6204e42c6de670260b0f74169baa8408) (.step 19 (.sum 33 11 0x3727d0198701c20c8000014620277fc2e0000050c062be20501da0502601991a09013bff040976588192c624408) (.step 19 (.sum 12 2 0x828826) (.step 19 (.sum 33 12 0x7e6f40330e0384190000028c413c0185c0cbe5c2d006646158380e50a41da0642e0bf1d2160bb528098b0f708194ca18408) (.sum 32 12 0x56f6f066380e1064000014621e72605a0199185639b290523b4bcc2e1cd94c2c8a5730260b0f74169baa84081c70c400)))))) (.step 55 (.sum 13 5 0x106e432313181dc04) (.step 19 (.sum 12 2 0x866826) (.step 19 (.sum 31 12 0x66460dcbdc2c198d36f83200000c621d9f80b862be21480cc8e2518af9c2e13bed04c9dfd304161ee20657523408) (.step 19 (.sum 33 12 0x33230373cbfa419869b7c0c8000014620277fc2e00cc8d12800002860315f10280ed02813013bff040b0f7081942c19408) (.step 19 (.sum 12 2 0x828826) (.step 19 (.sum 32 12 0x664606e9a1dd06634dbe0640000146213c0185c1da040520332344a1da0642e13bed02631605c10587b840ce9e0d408) (.sum 32 11 0x58900866380e1064000014621e72605a1e7260521e72842eca6e202609765c16033234129edcb4085aee9c00)))))))) (.step 55 (.sum 13 5 0x106e432313181dc04) (.sum 31 13 0x332306eaddca0cc423a2190000063104f0585c09e170a406647128278661713bed02813bed8302784504161ee2067ecfd408)))))) (.step 44 (.step 46 (.step 51 (.sum 30 13 0x29805066cc786190000146236806160da01852000090b89dff42213bff060b0f741636807041e72640e6ccd1020da0dc00) (.step 19 (.sum 12 2 0x866826) (.step 19 (.sum 32 12 0x93bc0066380e1064000014623cd8185c6fd040566e3728526fd0642e3b3f042c5230002634914410587b840ce37f0408) (.step 19 (.sum 31 13 0x380e1064000028c462be2160c57c429000014303b40a04c277fd088277fe0e0deaec12277f28209a997039067f2064fc30408) (.step 19 (.sum 15 6 0x42c0852204c3040a074404) (.step 19 (.sum 33 12 0x72f600330e0384190000028c413c0185c0ed0202b0701ca1483b40c85c1227042c148c001302de51040b0f7081935af0408) (.sum 31 12 0x4a4340cce03841900000a3127e8b85662be20a49fa370b84bb2e16639150262c3dc82479c99043a72520427803400))))))) (.step 10 (.step 51 (.sum 30 13 0x29805066cc786190000146236806160da01852000090b89dff42213bff060b0f741636807041e72640e6ccd1020da0dc00) (.step 58 (.step 55 (.sum 13 5 0x106e432313181dc04) (.sum 13 4 0x43a41b9894c32)) (.sum 34 12 0x297ea61d19af780662308ca19000002c6208a3de1702c6f18561edb6a1482c6f6c2e13bfa50b0dd34c0149897c10201da18c00))) (.sum 30 12 0x701c21900000c623b3f01718af885662be21489df6c3013c330ba77f4814032630480cf940ea45e90327e18408))) (.step 46 (.step 18 (.sum 30 13 0x19a998640000318835a90581babe158a4588521bac30b8dd530244a40508825d7418161ef0586eafc102138f03a259cc08) (.step 51 (.sum 30 12 0xa601419a57e006400005188da0185836806148000242e9480908929014182c3dd059e72640e6ccd1020000c400) (.step 19 (.sum 12 2 0x866826) (.step 19 (.sum 32 12 0x93bc0066380e1064000014623cd8185c6fd040566e3728526fd0642e3b3f042c5230002634914410587b840ce37f0408) (.step 19 (.step 20 (.sum 12 2 0x866828) (.step 20 (.sum 33 13 0xfcde80661c07083200000518809dff0b80356e05600dee429006ae10c0692280501bf4e02601ab721100d5b9078b0f708194ca18408) (.sum 33 13 0xfcde80661c0708320000051883e7130b81d9f80560e03342903b3f50c0692280500ed090260b78e0120767e1078b0f708194ca18408))) (.step 19 (.sum 33 13 0xa82a306400001a3111aef61616383c0acff2818522c7092182c71b009ab9b2c84406aa641e558bc20e109729048c40cc81cef490408) (.step 19 (.sum 33 12 0x72f600330e0384190000028c413c0185c0ed0202b0701ca1483b40c85c1227042c148c001302de51040b0f7081935af0408) (.sum 31 12 0x4a4340cce03841900000a3127e8b85662be20a49fa370b84bb2e16639150262c3dc82479c99043a72520427803400)))))))) (.step 10 (.step 51 (.sum 30 12 0xa601419a57e006400005188da0185836806148000242e9480908929014182c3dd059e72640e6ccd1020000c400) (.step 58 (.step 55 (.sum 13 5 0x106e432313181dc04) (.sum 13 4 0x43a41b9894c32)) (.sum 34 12 0x297ea61d19af780662308ca19000002c6208a3de1702c6f18561edb6a1482c6f6c2e13bfa50b0dd34c0149897c10201da18c00))) (.sum 30 12 0x701c21900000c623b3f01718af885662be21489df6c3013c330ba77f4814032630480cf940ea45e90327e18408)))))) (.step 42 (.step 43 (.step 46 (.step 61 (.step 59 (.step 57 (.sum 14 7 0x107a81db07270e14345088c18) (.step 18 (.sum 30 12 0x555fa1e9da0507200003188ed02c3634db90d00000c30767e00904effc2262be30681991c0eda01902a7e18408) (.step 62 (.sum 13 5 0x107cc3d3131868c0e) (.step 63 (.step 64 (.step 41 (.step 53 (.sum 30 15 0x380e9080199181f96f1007aa4f681a80000c6206647180199085c00004151c074c50e03950d108e0c22ab5ab079a48a41af393102a7e18408) (.step 65 (.sum 13 3 0x42090d4c40) (.sum 31 15 0x1cd494208664603f2de2007a000028c40cc8d181da0502e380e70527352587ce03850d0e03a61832f9c824032ef83cd245106bce4c2054fc30408))) (.sum 34 15 0x2c709007e07b7d01f0000034622c70911803000785c00001815081c1685203dbe912898ba94341639690b0167fa422163711078425ca41a12f9e1038ef490408)) (.sum 31 15 0x1e6c0c200332303f13bef07ab1bec0e535030190000063101991c60000020a8f3607139637da1b18af9824315f383406643041b40520527e18408)) (.step 41 (.step 10 (.sum 33 15 0x62be201f9a48a00f8316250721a238032000009188c57c48bc62be205234914225062c4b0d862be6860451ef4221147be0c2c3dc00513f0c081103a71402) (.step 54 (.sum 33 14 0x3ce1800fc988f707a2009d836000009188f38608bc4013b0563b4a08290cd1030d0769458604d727422161ee20d0f360706079c980289f860408) (.sum 31 15 0x1b3e901fa009d83e4b3f386c000038c46cfa517a59f9c2e741f80524013b894d02d10d1d07ee18212e5024425ca8343686e053bd2420448f61c02))) (.step 44 (.sum 34 16 0xb1bc401f94bedd07c9b88781c8389e606400001f188b1bc445e2c6f4c1600000f0542c6f4c148a5f6ec4a4dc43d0d80ecf882403b3e306897180c123c080703a56368408) (.sum 31 14 0x1e72603e0001a072080940c8000051886d00c2c0da018523ce4c894000350d80000a18252024222c3dc834767e10627e1820410a88402))))))) (.step 66 (.sum 13 4 0x84221d98a0c34) (.sum 30 12 0x4eff8213cd8187a066401900000c62277fd138000142e3b42b0818af8c1a4f0070601991c0eda01902a7e18408))) (.step 41 (.step 45 (.step 52 (.step 21 (.sum 12 2 0x87a82a) (.step 21 (.step 57 (.sum 13 10 0x20e486842d2149870c3461730b1054c22) (.step 67 (.sum 30 12 0x768182180001068000031880001054701c30d2c6fb02a4f0070898af9c1a0664703b680a40a9f8610215582c04) (.sum 14 9 0x208641c9068219105a4148c3630c142c))) (.step 19 (.sum 31 12 0xfb01b0f40000318800030290d374c340000e85c62bca0a93f0c01304f05c221d9f883006647048000320825d9640c) (.step 19 (.sum 13 7 0x21a10b885a82950ba859026) (.step 19 (.step 57 (.sum 13 4 0x83930e1868826) (.step 64 (.sum 32 14 0x76818080e67f307a2c6fd0680000146213c0185c000020543b40c450734ed434451f482a13c01c1e18af9c1c033234124bb2c40c4fc30408) (.sum 15 10 0x2040107220d0a19082d1052489c30d8618142c))) (.step 19 (.sum 13 4 0x43440aa04cc1c) (.step 19 (.sum 13 4 0x8342169858826) (.sum 13 6 0x10d085a42930b9859026)))))))) (.step 55 (.step 20 (.sum 32 13 0xa7e7d07a25d9606e18b0586800001462315f105212ecb44c4609fc3418af9c304fc300283b3f042218aebc1c04f0cc18161ee412) (.step 20 (.step 68 (.sum 13 3 0x42210d0c3c) (.sum 32 14 0x768140886206607ab01a806e000014622290485c229048563b40a052580d444c3b40a43a901b54341da064303b3f0028161ee4124fc30408)) (.step 18 (.sum 33 14 0xc40cc0f59d1d006e00000a3108a412170768140b45dd0e8561da0502933a3a11320d3928681da0643058e020142c70100902c3dc8244fc30408) (.sum 14 7 0x206e2170856513143440a1024)))) (.step 60 (.step 68 (.sum 13 3 0x42210d0c3c) (.sum 13 3 0x42210f0c3a)) (.step 44 (.sum 31 13 0x7e6f407a4efe90f00cc8c1b800006310ecfc05c1d9f80b062be21480cc8e251a6df43413bed86013c330b961ee20627e18408) (.step 53 (.sum 31 14 0x3067703d18af8878066460dcc57941a8000063118af9858000020a8066471285cee21a364f1c22315d783c3b40d06161ee20627e18408) (.step 54 (.step 65 (.sum 13 3 0x42090d4c40) (.sum 13 3 0x42090d8c3e)) (.step 20 (.sum 33 14 0x245ac80f418b1f878066460371148241b0000048c44520905c3b40a029019919128d36f88683b40c4304fc30014062baf07062bae834147ec40a) (.step 20 (.sum 32 13 0xfcde807a18b058780664606e2290486c000014622290485c3b40a0520332344a34dbe4341da0643018aeb828587b840c4fc30408) (.sum 33 14 0x3f37a00f418b1f878066460371148241b0000048c44520905c3b40a029019919128d36f88683b40c43018aeb814062baf07161ee08189f860408))))))))) (.step 52 (.step 19 (.step 21 (.sum 12 2 0x87a82a) (.step 21 (.sum 13 4 0x434216a055422) (.sum 31 12 0xfb01b0f40000318800030290d374c340000e85c62bca0a93f0c01304f05c221d9f883006647048000320825d9640c))) (.step 19 (.sum 13 7 0x21a20b885a82950ba859026) (.step 19 (.step 51 (.step 21 (.sum 12 2 0x87a82a) (.step 21 (.sum 13 4 0x434216a055422) (.sum 33 13 0x13642307a0ecfd03413f0c0198000028c404efe85c0000102a0e03850d06c9e30541da060260277f60f062be7070066468244bb2c40c))) (.step 69 (.step 64 (.sum 15 7 0x422a040086848a090d0a110c1c) (.sum 15 6 0x2040086840c821692271026)) (.step 20 (.sum 12 2 0x866828) (.step 20 (.sum 33 13 0x2c70908aacdf643d013c061a0000038c404efe85c0000182a1505470d09dfd605004efec220277f60f0132d3048e318481877a48408) (.sum 13 5 0x106842e2169050c1e))))) (.step 19 (.step 21 (.sum 12 2 0x87a82a) (.step 21 (.sum 13 4 0x434216a055422) (.sum 13 4 0x43440aa04cc1c))) (.step 19 (.sum 13 5 0x106842e2169858826) (.sum 14 4 0x21a085a8099400)))))) (.step 55 (.step 20 (.sum 32 13 0xa7e7d07a25d9606e18b0586800001462315f105212ecb44c4609fc3418af9c304fc300283b3f042218aebc1c04f0cc18161ee412) (.step 20 (.step 57 (.sum 14 10 0x81ca06e41a085c2159052513143890d142e) (.step 21 (.sum 12 2 0x87a82a) (.step 21 (.sum 32 14 0x6206607a09e1907225d9606e00001462315f105a315f105212ecb44c04f0cc364609fc3418af9c309dfd202a9dfd2422161ee4124fc30408) (.step 18 (.sum 32 14 0x6206607a09e1907225d9606e00001462315f105a315f105212ecb44c04f0cc364609fc3418af9c309dfd20249dfd2422161ee4124fc30408) (.step 54 (.step 68 (.sum 13 3 0x42210d0c3c) (.sum 14 8 0x422206e21b08565130c3a50d0828)) (.sum 30 15 0x3103307a000341c92ecb06e767e01b00000c62767e0171d9f805225d971300006c3695f3f0d0ecfcc3062be20a98af88242c3dd04a7e18408)))))) (.step 18 (.sum 33 14 0xc40cc0f59d1d006e00000a3117743a170768140b45dd0e8561da0502933a3a11320d3928681da0643058e020142c70100902c3dc8244fc30408) (.sum 14 7 0x206e2170856513143440a1024)))) (.step 59 (.step 20 (.sum 33 13 0x142bff07a03323037062c161a0000028c4315f105201991a250bfac70d0315f38604fc300281d9f8211062baf07009e19830587b840c) (.step 20 (.step 19 (.sum 33 13 0x1cb72107a04cb4837062c121a0000038c418b048520265a6250ee26f0d03160f85c315e50283bd2401309e00d0882780383084b9440c) (.step 19 (.sum 13 6 0x20ec85c42930b9859026) (.step 19 (.step 44 (.step 54 (.sum 32 13 0xfcde807a0664606e315f306c67ae28680000146204efe85c364f1858000020540332344a34dbe4341da06026587b840c4fc30408) (.step 21 (.sum 12 2 0x87a82a) (.step 21 (.sum 32 13 0xfcde807a0664606e00001462315f105a315f10520332344a34dbe43418af9c309dfd202a04f0c8269dfd2422587b840c4fc30408) (.step 18 (.sum 32 13 0xfcde807a0664606e00001462315f105a315f10520332344a34dbe43418af9c3004f0c8269dfd20249dfd2422587b840c4fc30408) (.sum 33 14 0x2f69b80f40996906e2c701036000007188b1c040b80000d05a2c7078290132d31289e93a8682c7094302506e4151283720910972881877a48408))))) (.step 54 (.step 56 (.step 68 (.sum 13 3 0x42210d0c3c) (.step 63 (.step 53 (.sum 13 7 0x42210e186a42c30ea84541e) (.step 64 (.sum 33 14 0xcbe72100132d207ebda6e03d0979ca1a8000038c404cb4c6012f3942e0846f814865f398a0870ee4340847061813b6780a10972881877a48408) (.sum 15 9 0x2088810041c10321052489c50e86180826))) (.sum 15 11 0x101f8838206e10d84190a2f1052289430c06110c1e))) (.sum 32 12 0xf2fe907a315f10700664606e000014620332344a2febec340000143018b0582609dff42204effc18587b840c4fc30408)) (.step 21 (.sum 12 2 0x87a82a) (.step 21 (.sum 32 13 0xfcde807a0664606e00001462315f105a315f10520332344a34dbe43418af9c309dfd202a04f0c8269dfd2422587b840c4fc30408) (.step 18 (.sum 31 13 0x7e6f407a066460dc00003188c57c42d18af88520332389469b7d0d04efb61804f0cc2e9dfd20493bfa508961ee20627e18408) (.sum 33 14 0x2f69b80f40996906e2c701036000007188b1c040b80000d05a2c7078290132d31289e93a8682c7094302506e4151283720910972881877a48408)))))) (.step 19 (.sum 12 2 0x828826) (.step 19 (.step 68 (.sum 13 3 0x42210d0c3c) (.step 53 (.sum 31 15 0x76810223f37a03d0332306e278030d400003188768102901991c4a1da0487469b7d0d07681a1709df6826278038444f00707961ee20627e18408) (.sum 32 14 0x13c05088fcde807a0664606e13c0186a0000146213c0185c1da040520332344a09e02c3a34dbe4341da0642e277ee826587b840c4fc30408))) (.sum 12 2 0x876826)))))) (.step 57 (.step 68 (.sum 13 3 0x42210d0c3c) (.sum 31 15 0xc57c4223067e03d315e5072066460dc00003188c57c42901991c4a315f187462bcb0e1226ae1a18af9c2e3b3f08443b3f106161ee20627e18408)) (.step 18 (.sum 31 13 0x7e6f407a3b40a0e40cc8c1b8000063101991c4a1da0586c2e7730d0000061818af88283b3f004813bff08961ee20627e18408) (.step 53 (.sum 31 14 0x3f37a03d1da05072066460dc767e01a8000063101991c4a1da0586c2e7730d0000061818af882809dff844767e107961ee20627e18408) (.sum 31 15 0x1f9bd01e800068390332306e3b3f00d400003188ecfc02e1d9f8052033238940001b0d8d36c61a0ecfcc30315f105062be209161ee20627e18408)))))) (.sum 33 12 0x7e6f403d5230c01d8000028c40199185c1a48a02d006646158692280a4380e14341a48b217161ee10309f8608108d708400))))) (.step 70 (.sum 13 4 0x84630e1868c00) (.step 19 (.step 21 (.sum 12 2 0x87a82a) (.step 21 (.sum 30 12 0x76810231289987a00003188ed0243634dbb0d0000142e767e00aa7e1802613bff0898af8c1a0664703b680640a) (.sum 31 12 0x18119f60661e80000631000064361a6dd868000050b8c57c41527e1802609dff8443b3f10600cc8e0925d9640c))) (.step 19 (.sum 13 4 0x846219186c826) (.step 19 (.step 18 (.step 57 (.sum 13 4 0x83930e1868826) (.step 44 (.step 63 (.sum 31 14 0x3b40c03f0848587a000018c476819180000082a0e672052380e1868399c90b0f04481213c01c221490f834031bf04879c9a0827e18408) (.sum 30 15 0x277fc07e9e0101c80000c62277fd1789dff058277fc1493c02436211bb0d00000c3013bea0904efac1a7ce3b03987f240c9f8610206b8bc04)) (.sum 31 13 0x6af407a768140e400005188c57c42c18af88523b40a86c69b710d00000a183b3f0024767e0844587b9048f3932074fc30408))) (.step 21 (.sum 12 2 0x87a82a) (.step 21 (.step 44 (.step 57 (.sum 13 4 0x83930e1868826) (.step 63 (.sum 31 14 0x3b40c03f0848587a000018c476819180000082a0e672052380e1868399c90b0f04481513c01c221490f834031bf04879c9a0827e18408) (.sum 32 15 0xc57bc07ea7e0707200002462315ef45e315f305800004054315f305253f03c361c2bec3404efd82404efdc202c3dc4126e43f40e9f86040886bf1404))) (.sum 31 12 0xd5e80f400005188c57c42c18af8852701c2868000050c1d9f80151da05026767e0844587b9048f3932074fc30408)) (.step 51 (.sum 31 11 0x1f60661e93f0c03300000c621a6e9868000050b8c57c4150000602609dff8443b3f10600cc8e0925d9640c) (.step 45 (.step 57 (.sum 13 4 0x83930e1868826) (.step 63 (.sum 31 14 0x3b40c03f0848587a000018c476819180000082a18af9852380e186813be10b09e00e1113c01c1e161ee82413c2f0405243e0727e18408) (.step 52 (.sum 16 11 0x807e207228681064245e085c085a10561436202a2024) (.step 44 (.sum 31 13 0x6aee07a768180e4767d81a00000a3104efe85c3b3f00b000008150c57cc291da0643634db6868587b9048f3942074fc30408) (.step 56 (.step 64 (.step 20 (.sum 12 2 0x866828) (.step 20 (.step 55 (.sum 31 13 0x3b40a080620660f4e9b3c1b8000063109e0105c13c020ac76815140e9b3e2656ddd43400001860b1bea0a0587ba0927e18408) (.sum 32 13 0xc19de07a0001a0706925c06e1a2520640000146218b0585818b058523492e44a000014303b40a4221da05418587b840c4fc30408)) (.step 55 (.sum 14 7 0x206e2170856513143440a1024) (.sum 32 13 0xc19de07a0001a0706925c06e1a2520640000146218b0585818b058523492e44a000014303b40a4221da05418587b840c4fc30408)))) (.sum 14 8 0x820107221c18645138c3620a8824)) (.sum 32 13 0xf630c07a3492e07234914070000014620199185c019918561a4974361a6dc4340000143006adc4220356e418587b840c4fc30408)))))) (.step 57 (.sum 13 4 0x83930e1868826) (.step 63 (.sum 31 14 0x3b40c03f0848587a000018c476819180000082a18af9852380e186813be10b09e00e1113c01c1e161ee82413c2f0405243e0727e18408) (.step 52 (.sum 16 11 0x807e207228681064245e105c085a10561436202a2024) (.step 44 (.sum 31 13 0x6aee07a768180e4767d81a00000a3104efe85c3b3f00b000008150c57cc291da0643634db6868587b9048f3942074fc30408) (.step 56 (.step 64 (.step 20 (.sum 12 2 0x866828) (.step 20 (.step 55 (.sum 31 13 0x3b40a080620660f4e9b3c1b8000063109e0105c13c020ac76815140e9b3e2656ddd43400001860b1bea0a0587ba0927e18408) (.sum 32 13 0xc19de07a0001a0706925c06e1a2520640000146218b0585818b058523492e44a000014303b40a4221da05418587b840c4fc30408)) (.step 55 (.sum 14 7 0x206e2170856513143440a1024) (.sum 32 13 0xc19de07a0001a0706925c06e1a2520640000146218b0585818b058523492e44a000014303b40a4221da05418587b840c4fc30408)))) (.sum 14 8 0x820107221c18645138c3620a8824)) (.sum 32 13 0xf630c07a3492e07234914070000014620199185c019918561a4974361a6dc4340000143006adc4220356e418587b840c4fc30408))))))))))) (.step 19 (.step 21 (.sum 12 2 0x87a82a) (.step 21 (.sum 14 5 0x82a2098c1a902a404) (.step 20 (.sum 31 11 0x1f60321e800006310d36e4340000186062c160a93f0c0140000d02609dff8443b40b0600cc8e0925d9640c) (.step 20 (.sum 12 2 0x828826) (.step 55 (.step 18 (.sum 12 3 0x828826824) (.sum 14 7 0x206e2170856513143440a1024)) (.step 44 (.sum 14 8 0x81b9064216085251290288098c1c) (.sum 32 13 0xc19de07a6925c06e1a2520640000146218b0585818b058523492e44a000014300001a0263b40a4221da05418587b840c4fc30408))))))) (.step 19 (.step 45 (.step 66 (.step 54 (.step 44 (.step 52 (.sum 13 4 0x8342169858826) (.step 53 (.sum 32 13 0x76818084fcde807a3491606a7b49a0680000146213c0185c46b8605801991856000020543b40c450734ed434587b840c4fc30408) (.step 55 (.sum 15 7 0x101b8436085a20ac913121a1826) (.sum 32 14 0x76810084fcde807aa462006e1d9fc06a0000146213c0185c1d9fc058277f68523b4084505231044a211d94340000242e587b840c4fc30408)))) (.step 55 (.sum 15 7 0x101b8436085a20ac913121a1826) (.sum 32 14 0x20084c19f007a6922806e1a21f0640000146218af885818af8852000104503491444a0000242e3b3f84221d9fc418587b840c4fc30408))) (.step 55 (.sum 32 13 0x768100846206607a74d9c06e0000146213c0185c13c018563b4084503a6ce44cadbb74340000242e58df4026161ee4124fc30408) (.step 44 (.sum 32 14 0x76810084fcde807aa462006e1d9fc06c0000146213c0185c1d9fc058277f68523b4084505231044a211d94340000242e587b840c4fc30408) (.sum 32 14 0x20084c19f007a6922806e1a21f0640000146218af885818af8852000104503491444a0000242e3b3f84221d9fc418587b840c4fc30408)))) (.sum 31 12 0x4f0061184eff821399fcc3d01990064000018c4277fd1389e00e1b0000142e315f104c066470492ecb20627e18408)) (.step 44 (.step 55 (.step 59 (.sum 31 12 0xc40cc0f4ed0201dba6ce03700001462278030b84f006159d367226727af4340000485d637d0098b0f72094fc30408) (.sum 32 13 0xb1be808c06af407a767e007620d130640000146218af885a18af885818af885258df44360000242e161ee4121e72640e4fc30408)) (.sum 34 14 0x2c7090232f69b807a6c79701b889a9d06400000d1880ecfb85c0ecfc81600000605419eb8a148d8f2e44a1638490d83b3ec42c425ca1030ef490408)) (.step 57 (.step 18 (.step 59 (.sum 13 6 0x20ed07261c30d1048c22) (.sum 32 12 0xb1be808c06af407a767e007620d130640000146218af885818af885258df44360000242e161ee4121e72640e4fc30408)) (.step 55 (.step 59 (.sum 14 9 0x207681ca06e2170856513143890d1026) (.sum 13 6 0x211907643230d9048c20)) (.sum 32 14 0x1808cc19f807a6922806e1a2370640000146218af885818af88523491444a0000c4360000242e3b3f04221d9f8418587b840c4fc30408))) (.sum 32 13 0xf630c07a3492e072000014620199185c019918561a4974361a6dc434000014303491402606adc4220356e418587b840c4fc30408)))) (.step 66 (.sum 13 4 0x8423141868826) (.step 71 (.sum 32 15 0xcbe0a08e2780308c79b0308449de007a3491286400000c6232f82c6018af88523cd81c4e13c01c360000142e18af8c2c1a48a4102c3dc40c27e18408) (.step 44 (.sum 31 14 0x277fc0474521108c000028c44eff91789dff02c13bfe0524521186c55f630d0000121704efac167ce3a81cc3f91032569ae040881cc04) (.sum 32 13 0xb1be808cecfc008406af407a974f30640000146218af885818af8852767e044e58df44360000242e161ee4121e72640e4fc30408)))))))))))) (.step 41 (.step 66 (.step 18 (.step 51 (.sum 31 13 0x768180849f8600cc00005188944bc2e00002054768188a1cd3b50d19e63812026d442262be68344a2570401991a076d01440a) (.step 57 (.sum 14 7 0x208441c945030e1c342090c22) (.step 63 (.sum 31 14 0x664603f380e9072000028c40cc8d180000102a1c074c36380d9868f36060905bc7611315f341a06642821b405102a7e18204277de404) (.step 52 (.sum 33 13 0x1d9f8007e402fc8391147bc1a0104370c8000014623b3f022f0c57c4148805f986c18af9c300b0f720918e4550389f860810c8ad9404) (.sum 33 13 0x9e1907218af8834399fcc198000028c4315f10520278661b0cc7530d0315f38603b3f00241d9f821100cc8d0489765881936423408))))) (.step 51 (.step 57 (.sum 34 13 0x2611440845601f01c84fc3006600000518869c2085c0c57c4149308a24502b00f90e2149c14340c57cd0b80332341226c8470404bb2c40c) (.sum 32 13 0x768180729f860066000024623028f85c000040543b40c43634db64344c9250240b160c1c62be641a2512b4100664640eda02840a)) (.step 73 (.step 57 (.step 19 (.sum 12 2 0x866826) (.step 19 (.sum 15 7 0x102112281c34304c508860c1404) (.step 19 (.sum 13 4 0x83930e1868826) (.step 19 (.sum 14 10 0x81c905250e143450b90265088c1c3041404) (.step 19 (.sum 15 10 0x849608440e4217042a3450188850e221a0826) (.sum 13 4 0x8423141868826)))))) (.sum 14 6 0x8249072219144430d8c30)) (.step 56 (.step 63 (.step 21 (.sum 12 3 0x86682ac08) (.step 21 (.sum 32 14 0x701d20921991807e084858700000246206646460380e5052380e9442701c243481f8882a4f00642232f82c1a3e72b4101ae9a40a9f860408) (.step 62 (.sum 31 14 0x3b40c03f380e907c2d7de0cc00003188ed032301637d85c000020a8701d3131c072a1a18af982a315f3048cf60b04161ee2063ea07408) (.step 64 (.sum 32 14 0xed0300800cc8c07c0000246258df605c00004054768184500664644ae039443439be882a62be602428ffdc1a58df24100cf7a40c9f860408) (.sum 14 9 0x1092820087041908525138c423041404))))) (.sum 33 13 0x9e017092c581603f0768621c0000028c462c0b45e09e00c2e13c0261489e017884380e143432f97207161ee10309f86081034fa2404)) (.sum 32 12 0x3b40c09213bed07083be80660000146213c0185c1da040521da06442380e14340332341231605c104bb2c40cd3818408))))) (.sum 33 13 0x142928084266c343200000918879c980a4a149444e1e7282170dd5a50803756983012ecb416033232090f39310411932a81020686c00)) (.step 62 (.step 44 (.step 61 (.sum 13 5 0x107cc3d3131868c0e) (.step 45 (.step 52 (.step 70 (.sum 13 4 0x84630e1868c00) (.step 18 (.step 74 (.step 71 (.step 57 (.sum 15 11 0x10238839086828c021684290c38186850b04120c22) (.step 63 (.sum 31 14 0x3b40c03f0848587a000018c476819180000082a0e672052380e1868399c90b0f04481213c01c221490f834031bf04879c9a0827e18408) (.sum 30 15 0x277fc07e9e0101c80000c62277fd1789dff058277fc1493c02436211bb0d00000c3013bea0904efac1a187f3049919240e9f861021f37dc04))) (.sum 14 6 0x225208e21a0c5e3039c04)) (.sum 31 11 0x4eff8250ed0a846000014621da1586ca4f5b0d0000121718af8c160664681db4031029b89be0412004c04)) (.step 63 (.sum 32 14 0xed03007e000014623b40c4600848585c0a487858000020542716b852380e143405dec42c16ef842216ef841e161ee412310334104fc30408) (.step 19 (.sum 31 14 0x18b048461b33407a000028c462be2160c57c42918b04c3634dba868000090ba7e1801309dff42209dff830587b9048c57c6081e72640e) (.step 19 (.sum 13 4 0x846219186c826) (.step 19 (.step 57 (.sum 13 4 0x83930e1868826) (.sum 15 10 0x203f107220d02190a2f0c3610483080a073404)) (.step 19 (.sum 15 6 0x42c0852204c3040a074404) (.step 19 (.sum 13 4 0x8342169858826) (.sum 13 6 0x211886461b4099048c20))))))))) (.step 53 (.step 55 (.sum 14 7 0x206e41a986821608565131434) (.sum 34 13 0x2f69b807a6c79601b830c8906400000d1880ecfe85c0b1bc616067ae1852363cb11280000642e0ecfc10b10972840c3bd24102058e0c400)) (.step 55 (.step 57 (.step 59 (.sum 14 6 0x81da07221a085c50e1434) (.step 66 (.sum 13 4 0x84221d98a0c34) (.step 54 (.sum 14 7 0x206e41b186821608565131434) (.step 56 (.sum 15 6 0xc38086c10b041492076404) (.step 70 (.sum 13 4 0x84630e1868c00) (.sum 30 13 0x2780308c4eff8213103307a62be21c12ecb06e000031889dff44e25d971313c01c361f7570d0000142e2c3dd04a7e18408)))))) (.sum 31 13 0x6aee07a768180e4767d81a00000a3104efe85c315f30b000008150c57cc291da0643634db6868587b9048f3942074fc30408)) (.sum 34 13 0x2f69b807a6c79601b83b3f006a0c32241900000346203b3fa1702c6f185819eb86148d8f2c44a0000190b90972840c3bd24102058e0c400)))) (.step 55 (.step 19 (.sum 31 13 0x1b33407a000028c462be2168c57c42c18af885234dd2868000090ba7e180133b3f04223b3f0830587b9048f3932070000c400) (.step 19 (.step 70 (.sum 13 4 0x84630e1868c00) (.sum 13 4 0x846219186c826)) (.step 19 (.step 57 (.sum 13 4 0x83930e1868826) (.step 64 (.sum 31 14 0x3b40c040000014620197f0b462be6160000102a18af9852768188a1cd3b50d148c1211148c141c2c3dc8240d5dd040f3942074fc30408) (.sum 34 15 0x2c6f40080854ef81c80d5e806e6fcfa0190000034621283a61684a0e98581283a6149637a044e01abd11310a9df43600000d0c0425ca412188199038ef490408))) (.step 19 (.sum 15 8 0x10b441608292026284430712076404) (.step 19 (.step 70 (.sum 13 4 0x84630e1868c00) (.step 59 (.step 57 (.step 54 (.step 65 (.sum 15 10 0x1041406e10b44159226144048684098a110c1c) (.sum 13 3 0x42090d8c3e)) (.sum 31 13 0x58ded076767ce0e462be61b0000063118afa85c000020a862be6148ecf9e1c39a6443465f0981cb0f710313f0c2041a799c04)) (.sum 31 13 0x5826d07a768180e4976581b80000a3104efe85c000040a84bb2d130ed0321b2d5a643462be604c587b9048277e6084fc30408)) (.sum 34 14 0x854ee0231637a00760357a01b85bc4506400000d1884a0e985a1283a61604a0e985201abd11310a9dc4360000190b8425ca412188199038ef490408))) (.step 70 (.sum 13 4 0x84630e1868c00) (.sum 34 14 0x854ee02300d5e806e16f114190000034621283a61684a0e98581283a614806af444c42a7710d80000642e58de80098425ca412188199038ef490408))))))) (.sum 34 13 0x2f69b807a6c79601b830c8906400000d1880ecfe85c0b1bc616067ae1852363cb11280000642e0ecfc10b10972840c3bd24102058e0c400)))) (.step 45 (.step 57 (.step 54 (.step 59 (.step 19 (.sum 31 13 0x36664076000028c4a32f4170c57cc2c00002054315f30a4d68350d27e1801304da842204da8830587b9049465da081e72840e) (.step 19 (.sum 15 5 0x407610b88098a110c1c) (.step 19 (.sum 13 4 0x83930e1868826) (.step 19 (.sum 15 8 0x10b841608292026284430712076404) (.step 19 (.sum 15 8 0x80ed01c882e085a487090d06160826) (.sum 12 2 0x876826)))))) (.step 51 (.sum 31 13 0x7688e0763ce4c0d93f0c019906b5032000014623ce4c0b5196c61604bb2c290000242eb6a3684559ded082c725a0c161ee412) (.sum 33 12 0xd8f2c03b0d24501b1f9bd00cc000014621a48a02d19e25a160033230ac380e143400001217161ee103299430810f6930400))) (.step 55 (.step 59 (.sum 15 10 0x303b607220d8617042d08526870d0d0a073404) (.step 66 (.sum 13 4 0x84221d98a0c34) (.sum 34 13 0x2c6f400840357a01b8b4a0906400000d1884a0e98581283a6149637a044e01abd11300000642e1097290486206640e3bd2410210a9dc400))) (.step 51 (.sum 32 14 0x401a806e3b3f006cef490066000034623b3f005c2c6f185867ae1852200d444a2f3c34340000642eb1c1842058e0c418425ca4127688e40e) (.sum 34 13 0x1b1e5806e0ecfc01b2f69b80660c3224190000034620ecfc01702c6f185819eb86148d8f2c44a0000190b90972840cf9792102058e0c400)))) (.step 51 (.sum 32 14 0x3666407cb1c24072ef4900660000346258de805c4a0ec858000060544a0ec8521b33244c58e124366a7c3434425ca41258de2410768aa40e) (.step 52 (.step 64 (.sum 33 14 0x2c7090100000034622153dc2e11add61600000c0a84d66385258e12228567b1d0d0fd3fa84406aee41e1dfc3e0e109729048c40cc81cef490408) (.sum 15 8 0x810081c8434306410b421612271436)) (.sum 31 13 0x3b40c0723b3ec0d01abb81980000a311d9f805c315f30b000008150c57cc291da0643634db6868587b9048f3942075671e408)))) (.step 57 (.step 10 (.step 59 (.step 19 (.sum 32 13 0xa332c076000034625197c05c214318580000605472da7852a0e274345197642cef4900260e8f84220747c418425ca412aceee40e) (.step 19 (.sum 15 5 0x407610b88098a110c1c) (.step 19 (.sum 13 4 0x83930e1868826) (.step 19 (.sum 15 8 0x10b841608292026284430712076404) (.step 19 (.step 51 (.sum 33 12 0xe0afe03b6187c01c89f8600cc000014623aa3ec2e000008151861f0870fb1d943418af981312ecb0050066468247547bc10) (.step 55 (.step 54 (.step 65 (.sum 15 10 0x1041406e10b44159226144048684098a110c1c) (.sum 13 3 0x42090d8c3e)) (.sum 31 13 0x58ded076767ce0e462be61b0000063118afa85c000020a862be6148ecf9e1c39a64434161ee8249fa370393f0c20446b75c04)) (.sum 33 14 0x226a740ec9cd22072be853037523180198000048c45562b05c0356fc2c000010150b820d0a4be85344a27348a1c15589d0b161ee0029e84c0408))) (.sum 12 2 0x876826)))))) (.step 54 (.step 51 (.sum 32 13 0xb8e580763491406c4fc300664204f064000014623491405a32f82858019918560000242e7c80042277a604207a130418587b8014) (.sum 33 12 0xd8f2c03b0d24501b148c600cc000014621a48a02d0cbe0a160033230ac380e143400001217161ee0051e84c0810f6930400)) (.step 55 (.step 70 (.sum 13 4 0x84630e1868c00) (.sum 34 13 0x2153b808c58de801d80d5e806e16f114190000034621283a61604a0e985201abd11310a9dc4360000190b8425ca412188199038ef490408)) (.step 51 (.sum 32 14 0x401a806e3b3f006cef490066000034623b3f005c2c6f185867ae1852200d444a2f3c34340000642eb1c1842058e0c418425ca4127688e40e) (.sum 34 13 0x1b1e5806e0ecfc01b1ed2900660c3224190000034620ecfc01702c6f185819eb86148d8f2c44a0000190b909728014b71c8102058e0c400))))) (.step 51 (.sum 31 12 0x9f8600cc00005188ecfc02e18af8858315f10a4e03850d000012171d9f80142c3dc82479c9903813622021da04400) (.step 55 (.step 75 (.sum 13 4 0x84b30f1029c04) (.sum 32 14 0xb1bd00960d5e806e0000346258de805c4a0e98584a0e985206af444c58de843aaed974340000642e425ca4126206640eef49040858e0c400)) (.sum 31 13 0x3ce4c06e124fc0cc00005188ecfc02e18af8858315f10a479c99128ccdda1a0000242e3b3f0028587b904ac7572041da04400)))) (.step 51 (.sum 32 14 0x3666407cb1c24072ef490066000034623b3f205c2c6f68580000605467ae28521b33244c58e124366a7c34343b3ec42c425ca412b1c9640e) (.step 52 (.step 64 (.sum 33 14 0x2c7090100000034622153dc2e11add61600000c0a84d66385258e12228567b1d0d0fd3fa84406aee41e1dfc3e0e109729048c40cc81cef490408) (.sum 15 7 0x10201039086860c821692271436)) (.sum 31 13 0x3b40c0723b3ec0d01abb81980000a311d9f805c315f30b000008150c57cc291da0643634db6868587b9048f3942075671e408)))))) (.step 10 (.step 44 (.sum 33 14 0x363cb80f889a9d06400001a3103b3ee17058ded0b00000605433d71429363cb9128767d8858b1c244202c70920c425ca0051de9208113b66c402) (.sum 33 14 0x363cb80f889a9d06400001a310ecfc817058ded0b00000605433d71429363cb9128767d8858b1c244202c70920c425ca0051de9208113b66c402)) (.step 44 (.sum 31 14 0x1e72603e0000146209dff0b862be2160c57c4291e72644a2a0f8868000090b8493f2100493f4183b3f0028587b904a7e18204190c5400) (.sum 31 14 0x1e72603e000014623b3f00b862be2160c57c4291e72644a2a0f8868000090b8493f2100493f4183b3f0028587b904a7e18204190c5400)))))) (.step 46 (.step 45 (.step 41 (.step 66 (.step 57 (.step 55 (.step 19 (.sum 32 14 0x941af0724c92506e00001c624a0e985226492c4c4a0d7c3897fc7c344a0ecc2e77a4802658de84222c6f4418212e54124a0e9c1009e6240e) (.step 19 (.sum 14 10 0x81b985c4168856a14944c50d342e90b3026) (.step 19 (.sum 13 4 0x83930e1868826) (.step 19 (.sum 14 10 0x81c905250e143450b90265088c1c3041404) (.step 19 (.sum 15 11 0x81cb037085c20b4615842a344c287110d0a172026) (.sum 14 9 0x206e4168856414944c50d1c2e30b3026)))))) (.step 19 (.sum 33 15 0x5752302126ea9c0e40332306e00000631062be21495d48c8a001991c4a4dd53a1c4a90fb0d0315f385c27e180263a78da110e9e37060315f18202c3dc40c) (.step 19 (.sum 14 8 0x821085c214945050d0c2e30b1026) (.step 19 (.sum 13 4 0x83930e1868826) (.step 19 (.sum 14 10 0x81c905250e143450b90265088c1c3041404) (.step 19 (.step 63 (.step 68 (.sum 14 5 0x2088216943c30b0826) (.sum 33 16 0x1a48a0446003342100cc8c0fd53cd907200000631006647180315f10a4c0066c500d24521d2a79b30e28d79386818af9c2e3f37a2110fcde9060587b881827e18408)) (.sum 33 16 0xda4f084218af881faa79b20e43491406e00000631062be3178315f10a4da4f0c500d2452252a79b30e28d79386818af9c2e3f37a2110fcde9060587b881827e18408)) (.sum 13 4 0x8423141868826))))))) (.step 18 (.step 51 (.sum 30 12 0x768141c9557e86600003188ed02c3634db90d00000c30767e00904effc2262be30681991c0eda0190292899c08) (.step 52 (.step 63 (.sum 31 14 0x664603f380e9072000028c40cc8d180000102a1c074c36380d9868f36060905bc7611315f341a06642821b405102a7e18204277de404) (.sum 16 12 0x807e107218680864245e085a085608520c360c30140e3404)) (.sum 33 13 0x9e1907218af8834399fcc198000028c4315f10520278661b0cc7530d0315f38603b3f00241d9f821100cc8d0489765881936423408))) (.step 62 (.step 44 (.step 20 (.sum 32 14 0x76818072000024623028f85c3028f858000040543b40c43634db64349f8600284c9250240b160c1c62be641a2512b4100664640eda02840a) (.step 20 (.step 21 (.sum 13 5 0x107c62630d3054c0e) (.step 21 (.step 51 (.sum 30 15 0xc5b907c768181ca7e1806600003188000105c00004160000105418b73130ed034364d9290d1d9f602a13bf30898af9c1a1f1b903b680a40a) (.step 63 (.sum 31 15 0x1da0601f9c07483e00000c623b40c8c0154ce168000082a1c074c4c701ca868154cf0b0f67c41512f36028278038442c3dd06897cf20827e18408) (.step 52 (.sum 15 12 0x80fc41c8c34086428bc216842b0854186c40a04120c20) (.sum 33 13 0x9e1907218af8834399fcc198000028c4315f10520278661b0cc7530d0315f38603b3f002a1d9f821100cc8d0489765881936423408)))) (.step 51 (.sum 32 14 0x768180729f860066000024623b3f005c3b3f0058000040543b40c43634db64340b16082a62be602457a85c1a3b3ec4100664640eadaa640a) (.step 63 (.sum 32 14 0xed03007e701d207c5edd1066000014623b40c46013c0185c13c0185800002054380e944c701ca434315f30284f00bc10587b840caea01408) (.sum 33 15 0x3b3ec01f99ec140e4d142d866000016310ecfb1178767e20b83b3f10580000282a19ec150d848e5b8687b6df82a3db6fc120dd34d04817de181d98aa5c08))))) (.step 51 (.sum 32 14 0x768180729f860066000024623b3f005c3b3f0058000040543b40c43634db64340b16082862be602457a85c1a3b3ec4100664640eadaa640a) (.sum 33 14 0xb1c240e559bec86600000e310ecfbc1703b3f20b00000305416384a1b09e9230d03b3ec85867ae282833d714120132d3048e3184819d1634c08)))) (.step 53 (.step 60 (.step 55 (.step 63 (.sum 34 15 0x2c709007e5d98801b851c0f06a00000d188b1c2446014703c160000060542ecc41131635b343446809d088ae2f8c1c10972906855534c1004c155038ef490408) (.sum 15 11 0x101f8839186a10c8517842c085610a830d86110c1e)) (.step 61 (.sum 13 3 0x41e90f0c10) (.step 52 (.step 63 (.sum 32 15 0xed03007e701d207caddd707a315f306a000014623b40c460315f305800002054380e944c701ca4348a3e9422451f4c1c27808c10587b840c4fc30408) (.sum 16 10 0x807e2072406e28683064245e085a0858244a1436)) (.sum 31 15 0x1f9bd01e8ed030390332306e9dfd60d462be21a0000063118af9858000020a8066471287681a1b0b9dc4346c9e3844d93c707961ee20627e18408)))) (.step 51 (.sum 31 15 0x138bf41f0c57c43c1da060729dfd60d49f860198000063118af9858000020a89c5fb1307681a1b344ec4346c9e3844d93c7078587ba091da1940e) (.sum 33 14 0x692280f03b40c0725230e0353f37a0198000028c432f8485800cc8c2b00664e1503b40c86c1a6db43437e832111bf419078b0f708194ca18408))) (.step 55 (.step 21 (.sum 13 5 0x106e62630d3054c0e) (.step 21 (.sum 33 15 0x7692c1ca6b31c0dc000034624a0e982d25074c161283a60a49acc744c07692e1b4d09130d0941d9861d9f7602aecfbb211109729048c40cc81cef490408) (.step 20 (.sum 31 15 0x341ca717e8371d9f806a000018c4767e0170ecfc0292717ec4c0000d86d0c7a30d0767e61818af882a4fc3005062be2090587ba091da1940e) (.step 20 (.step 64 (.sum 33 14 0x16383c101114d306e00000e3107680c1703b4060ac1da030542c707a282229a71326b39486800001c3042a77c14084b950486206681c77a48408) (.sum 35 15 0x1d9f760201e8c9b83913598e06e8b383b0c800000d1884a0e982d0941d30581283a60a4ecfbb11384d663a261e8c9bc360941d9860109729048310332070ef490408)) (.sum 14 8 0x81b885c2158854513143440a1024))))) (.step 61 (.sum 13 5 0x107cc3d3131868c0e) (.step 20 (.sum 31 14 0x2ba9403d0ed09072066460dc00003188767e02901991c4a0ed0986c4c16b0d03b3f61827e18028277f78443b3f10704efe60d04bea40c) (.step 20 (.step 21 (.sum 12 2 0x87a82a) (.step 21 (.sum 32 15 0xfcde807a09e190720664606e00001462315f105a315f1058315f10520332344a04f0cc362feb1c3418af9c309dfd202a9dfd2422587b840c4fc30408) (.step 63 (.sum 31 15 0x1da0601f9c07483e7e6f407a3b40a0d400003188ed032301da0505c000020a8701d3131c072a1a2780882a1d9ec0509e02209161ee20627e18408) (.sum 33 15 0x62be201fbf37a00f431625072692280371147bc1a8236f10c800002462315f122f1147bc1714fba20a46922844a0c58961b14fbab0c161ee08189f860408)))) (.sum 31 15 0x1f9bd01e800068390332306e3b3f00d400003188ecfc02e1d9f8052033238940001b0d8d36c61a0ecfcc30315f105062be209161ee20627e18408))))))) (.step 63 (.step 64 (.step 53 (.sum 30 14 0xed028200332307cb1bea1a80000c62768151401991c4ae03910d00000c304f00908ac6fac1e62be306b680640a9f86102108ca404) (.step 54 (.step 65 (.sum 13 3 0x42090d4c40) (.sum 13 3 0x42090d8c3e)) (.step 51 (.sum 31 14 0x664603f39a9286c5bc400cc000051881991a303b40a05c701ce0a4e03850d0e03a61832f9c824032ef83cd245106bce4c20521e10408) (.step 20 (.sum 12 2 0x866828) (.step 20 (.sum 33 14 0xcbe72100132d207e12f394365ed370198000038c404cb4c6012f3942e0846f814865f398a0870ee4340847061813b6780a109728819f2f24408) (.sum 33 14 0x199180fc39a9286c7e6f4033000005188066468c03b40a05c1c0738290e03850d0380e986034914028197ce4120065df078b0f708194ca18408)))))) (.sum 14 7 0x208041c98645138c362090c20)) (.step 10 (.sum 33 15 0x62be201f9a48a00f8316250721a238032000009188c57c48bc62be205234914225062c4b0d862be6860451ef4221147be0c2c3dc00513f0c081103a71402) (.step 44 (.sum 32 15 0xffaf07c20a5507200002c624a0ec05c4a0ec058737c405207fd7c4a1052ac3673d30c3439be4c3007f1682407f16c1abd8b0014bd6f240cc7678408) (.step 54 (.sum 35 16 0x9eb5000fc5c78981f0414878391599a506c13d4cc0c800001d1889eb5022f1599a505800001c0a82e3c4d12820a43e1b2599e54222599e5830070bdc0504d6c120922e550408) (.sum 31 15 0x1b3e901fa009d83e4b3f386c000038c46cfa517a59f9c2e741f80524013b894d02d10d1d07ee18212e5024425ca8343686e053bd2420448f61c02)))))))) (.sum 33 14 0x235c041087ce2306400000a31079c98168001950ac3ccb705246b80a270f360f0b83ccb78583bfa64200983020d09e00d0600631c8244fc30408)) (.step 62 (.step 59 (.step 18 (.step 51 (.sum 32 12 0x2513307c58e0c07677a4806600001c6212899c4c669eb4340000342e854ee0243b404c224a0e9c1a1754e40ea381240a) (.step 57 (.sum 13 6 0x20ed07261c30d1048c22) (.step 76 (.sum 13 5 0x1098839219186cc30) (.step 63 (.sum 31 14 0x3b40c03f08485866000018c476819180000082a0e672052380e1868399c90b0f04481213c01c221490f834031bf04879c9a083029dc08) (.sum 33 14 0xa7e071313bfd407e0c6c84330000071889dfea8bc04f0b85a29f8042b13bfd4148a82a38683b4048241da02611084b950485175b81c907d8c08))))) (.step 57 (.step 55 (.step 19 (.sum 32 14 0x9921a06e000034624a0e9856941d30524c90d44ce5e8dc344a0efc2e0004842cef49002667ae6c224a0a1c1e0ed22c18425ca412a7e7f40e) (.step 19 (.sum 14 6 0x81d886460994223061404) (.step 19 (.sum 13 4 0x83930e1868826) (.step 19 (.sum 14 11 0x1072215905230e0c3430b90263088c1e503b404) (.step 19 (.sum 15 11 0x81cb037085c20b4615842a344c287110d0a172026) (.sum 12 2 0x876826)))))) (.sum 34 15 0x1b49e1076a9e6c81c86922806e00000518818af88560c57c41483491444a54f3650e0d8db2434062beb0b818af8c2c3f37a10887e6f4418161ee10304fc30408)) (.step 44 (.step 64 (.sum 31 14 0x3b40c04000001462315f30b000008150c57cc293b40c450e69da8689e00d0889e00e0e1552ec1209dec8207cf9f038197f2064fc30408) (.sum 14 7 0x208041c98645138c362090c20)) (.step 53 (.step 51 (.sum 31 15 0xe68601f1da060393b3f406a9f8600cc00005188c57d42c00002054315f10a473431130ed0321b373e7434767e4844ecfc9078b0f72093b43240e) (.step 52 (.step 64 (.sum 33 14 0x2c7090100854f706800001a3111add61600000c0a84d66385258e12228567b1d0d207de884406aee41e3f501a0e109729048c40cc81cef490408) (.sum 15 8 0x810081c8434306410b421612271436)) (.sum 33 14 0x768180e4a461c06a1a48a0343f37a0198000028c432f8485800cc8c2b00664e1503b40c86c1a6db43437e832111bf419078b0f708194ca18408))) (.step 61 (.sum 13 5 0x107cc3d3131868c0e) (.step 20 (.sum 31 13 0x5672407a000340e4ecfc01a80000a31228f785c767e00ad4fba21480006a1b380d44343b3f28613f0c00a0b0f72091e72640e) (.step 20 (.step 68 (.sum 14 5 0x208821a885a50f0828) (.step 55 (.sum 32 14 0x768140886206607ab01a806e000014622290485c3b40a05618b05852580d444c3b40a43a901b54341da064303b3f0028161ee4124fc30408) (.sum 32 14 0xfcde807a0001a0726922806e3b3f006a00001462228f785c3b3f005653ee88523491444a0000d436037c04341d9f9430587b840c4fc30408))) (.sum 32 14 0xfcde807a0001a0723b3f006a000014623cd8185c3b3f005639a5e8520000d436380d44341d9f94303491402834914024587b840c4fc30408)))))))) (.sum 14 9 0x207cc1d905a6159052513143470b8c2c)) (.step 10 (.step 44 (.sum 33 14 0x363cb80f889a9d06400001a3103b3ee170767e40b00000605433d71429363cb9128767d8858b1c244202c70920c425ca0051de9208113b66c402) (.sum 31 13 0x6922807c3446e0c800005188c57c42c18af885269228894000090b9d9f8211000184203b40883161ee00527e1820469228402)) (.step 44 (.sum 34 13 0xaaef807c00001d1888a40a85c33d720160cf61c056451f661485577c44a4cbaad0d0cf62a42e67af900504b1f44124fb8e10322e550408) (.sum 31 14 0x1e70c03e04023064000028c4367d2160000d02b0da0e8523ce18894000390c12901211161ee41a3b3f0830000680527e1820410a3a402))))) (.step 59 (.step 18 (.step 51 (.sum 30 11 0x1da04076555fa1980000c62701c30d0000142eb1be80913c01c2262be30681991c0eda0190292899c08) (.step 41 (.sum 32 12 0x733f986600000c6218af885a18af88521c070c3409df6c3004f0cc2e4efe90244efe942201991c1225d9640c9b211c08) (.sum 32 13 0x733f986600000c6218af885a18af885618af88521c070c3409df6c3004f0cc2e4efe90244efe942201991c1225d9640c9b211c08))) (.step 57 (.step 19 (.step 21 (.sum 14 7 0x2076c1c9c3850d102a5088c18) (.step 21 (.sum 13 6 0x20ed07261c30d1054c22) (.sum 34 12 0x7d81981daf108107200000518978840c38455c410d00000242e0c57c40a84fc300264138c90889b211c1800cc8d0484bb2c40c))) (.step 19 (.sum 14 6 0x81d886460994223061404) (.step 19 (.sum 13 4 0x83930e1868826) (.step 19 (.sum 15 8 0x20e430e061a1026182d10286034404) (.step 19 (.step 51 (.sum 34 12 0x9631201db53c6307213f0c0198000014626a78c70e146d014340000090b8315f10264d908d0889b211c1800cc8d0484bb2c40c) (.step 55 (.sum 15 11 0x81cb037185c20b4615842a344c287110d0a172026) (.step 68 (.sum 14 6 0x822085c216943c30b0826) (.step 41 (.sum 32 15 0x315f1088315e50720332306e60cfc06600000c6218af885201991c4a18af8c3a18af2c38244d5c3418af9c2e1d9f84220ecfc4182c3dc40c88b14408) (.sum 34 15 0x315c10723491401b9b49e106600b9f4190000024620c57c415862be20521a48a112818ae0c380c57d50b8315f142c1147bd088228f7c182c3dc103254241408))))) (.sum 12 2 0x876826)))))) (.step 51 (.step 61 (.step 62 (.sum 13 5 0x107cc3d3131868c0e) (.step 63 (.step 64 (.step 53 (.sum 30 15 0x380e9080199181fa93da06a5bc401980000c6206647180199085c00004151c074c50e03950d108e0c22ab5ab079a48a41af39310290f08408) (.step 65 (.sum 13 3 0x42090d4c40) (.step 41 (.sum 31 15 0x1cd494208664603f2de20066000028c40cc8d181da0502e380e70527352587ce03850d0e03a61832f9c824032ef83cd245106bce4c20521e10408) (.sum 34 16 0x2c72d020ac709007e07b7d01f0000034622c70911803000785c00001815081c1685203dbe912858e5a43e262ea50d0167fa422163711078425ca41a12f9e1038ef490408)))) (.sum 31 15 0x1e6c0c200332303f58df6072277de0cd35030190000063101991c60000020a8f3607139637da1b18af9824315f383406643041b40520514229408)) (.step 41 (.step 10 (.sum 33 15 0x62be201f9a48a00f8316250721a238032000009188c57c48bc62be205234914225062c4b0d862be6860451ef4221147be0c2c3dc00513f0c081103a71402) (.step 54 (.sum 33 14 0x3ce1800fc4013b06c4c47b833000009188f38608bc4013b0561b4030290cd1030d0769458604d727422161ee20d0f360706079c9802806f69408) (.sum 31 15 0x1b3e901fa009d83e4b3f386c000038c46cfa517a59f9c2e741f80524013b894d02d10d1d07ee18212e5024425ca8343686e053bd2420448f61c02))) (.step 10 (.sum 33 16 0xc57c403f3491401f062c4a0e4344700640000123118af89178c57c40ac62be205234914225062c4b0d862be6860451ef4221147be0c2c3dc00513f0c081103a71402) (.step 44 (.sum 31 14 0x1e72603e3b40a0769f8600cc00005189149cc2e3b432058315f10a479c99128ccdda1a000014303b4de048769bd081da1900a161ee412) (.sum 31 14 0x1e70c03e04023064000028c4367d2160000d02b0da0e8523ce18894000390c12901211161ee41a3b3f0830000680527e1820410a3a402)))))) (.step 21 (.sum 12 2 0x87a82a) (.step 21 (.sum 30 12 0x4a2661e9da050729f8601980000c623b40b0d8d36e434000030c1d9f802a13bff0898af8c1a0664703b680640a) (.sum 34 14 0x8a4a581e80335707227e1801980000246200cc8c170033230560066af0d836749c3400664f0c065f0502a04236d0880332341c0e0335060b0f7040c)))) (.step 52 (.step 20 (.sum 12 2 0x866828) (.step 20 (.step 69 (.step 64 (.sum 15 9 0x188ac10021a042e3450686820a06110c1e) (.sum 15 7 0x10201039086860c821692271436)) (.sum 33 13 0x58e1208ab1cf7c3400000d18813bfa0b80000605454151a1a277f580a013bfa84409dfd41e04cb4a09566fb3041c6308818ef490408)) (.sum 13 6 0x30d105c42d50b2051024))) (.step 53 (.step 44 (.sum 33 13 0x3b40c07218af983519eb8a1a1ccfe60cc000014620277f42e0d93c6160000040a81da064360d36da1a00cc8d0489765881936423408) (.sum 33 14 0x768180e4a461c06a1a48a0343f37a0198000028c432f8485800cc8c2b00664e1503b40c86c1a6db43437e832111bf419078b0f708194ca18408)) (.step 55 (.step 68 (.sum 13 3 0x42210d0c3c) (.step 20 (.sum 12 2 0x866828) (.step 20 (.step 41 (.sum 34 14 0x58e0f0222d45c406e00000d18867b0d85c19ec361584a1108525a8b89130b1c1e43a8496150d058e124302c6f400a0425ca412188199038ef490408) (.sum 34 14 0x58e0f0222d45c406e00000d18867b0d85c2c70781584a1108525a8b89130b1c1e43a8496150d058e124302c6f400a0425ca412188199038ef490408)) (.sum 14 8 0x81b885c2158854513143440a1024)))) (.step 56 (.step 41 (.step 68 (.sum 13 3 0x42210d0c3c) (.step 63 (.step 64 (.step 20 (.sum 12 2 0x866828) (.step 20 (.sum 33 14 0xcbe72100132d207e12f394355ed370198000038c404cb4c6012f3942e0846f814865f398a0870ee4340847061813b6780a109728819f2f24408) (.sum 34 15 0x7352508007fd781fa782c406600000b18807fd7c60169e1a170527af0520e6a4b140c5cc54340a4f690c0836b20280a3cae0905a786c1e374d310333f93c408))) (.sum 15 10 0x1044408020e441c14321052489c50e861b0c30)) (.sum 33 15 0x6ca1501f8a7e390e0dc74d06e3f37a033148cd8190000018c46ca1545e0ed0282e229068148dc74d8944520dc300ed02a11076815078587b8818a650c408))) (.sum 33 14 0x768480e0dfa7006e7e6f40330df15c190000028c404eff85c1da0502b1c6452148dfa708941da064301da052110ed029078b0f708194ca18408)) (.sum 34 14 0x1a49701c86922807000cc8c1a9ef93b0660000091880664605c00cc8c1583492e4360d9d270d001993c30028a550880514ac182c3dc10328f19b408)))))))) (.step 41 (.step 10 (.sum 32 13 0xd24500761a237064000014620199185c3491405a0199185632f828523491642e3b3f04226924042052318418587b80144fc30408) (.sum 35 13 0x4a07000760000328c409fcd617013f9ac2b35073685292398a868de1a790b8e79342110e79344181a9c8882cde19b0050fe76c2066f526c408)) (.step 10 (.sum 32 13 0xd24500761a237064000014620199185c3491405a3491405632f828523491642e3b3f04226924042052318418587b80144fc30408) (.sum 35 13 0x4a07000760000328c409fcd6171bc33602b35073685292398a868de1a790b8e79342110e79344181a9c8882cde19b0050fe76c2066f526c408))))) (.step 41 (.step 66 (.step 18 (.step 51 (.sum 31 13 0x768180849f8600cc00005188944bc2e00002054768188a1cd3b50d19e63812026d442262be68344a2570401991a076d01440a) (.step 57 (.sum 14 7 0x208441c945030e1c342090c22) (.step 63 (.sum 31 14 0x664603f380e9072000028c40cc8d180000102a1c074c36380d9868f36060905bc7611315f341a06642821b405102a7e18204277de404) (.step 52 (.sum 33 13 0x1d9f8007e402fc8391147bc1a0104370c8000014623b3f022f0c57c4148805f986c18af9c300b0f720918e4550389f860810c8ad9404) (.sum 33 13 0x9e1907218af8834399fcc198000028c4315f10520278661b0cc7530d0315f38603b3f00241d9f821100cc8d0489765881936423408))))) (.step 51 (.step 57 (.sum 34 13 0x2611440845601f01c84fc3006600000518869c2085c0c57c4149308a24502b00f90e2149c14340c57cd0b80332341226c8470404bb2c40c) (.sum 32 13 0x768180729f860066000024623028f85c000040543b40c43634db64344c9250240b160c1c62be641a2512b4100664640eda02840a)) (.step 73 (.step 57 (.step 19 (.sum 12 2 0x866826) (.step 19 (.sum 15 7 0x102112281c34304c508860c1404) (.step 19 (.sum 13 4 0x83930e1868826) (.step 19 (.sum 14 10 0x81c905250e143450b90265088c1c3041404) (.step 19 (.sum 15 10 0x849608440e4217042a3450188850e221a0826) (.sum 13 4 0x8423141868826)))))) (.sum 14 6 0x8249072219144430d8c30)) (.step 56 (.step 63 (.step 21 (.sum 12 3 0x86682ac08) (.step 21 (.sum 32 14 0x701d20921991807e084858700000246206646460380e5052380e9442701c243481f8882a4f00642232f82c1a3e72b4101ae9a40a9f860408) (.step 62 (.sum 31 14 0x3b40c03f380e907c2d7de0cc00003188ed032301637d85c000020a8701d3131c072a1a18af982a315f3048cf60b04161ee2063ea07408) (.step 64 (.sum 32 14 0xed0300800cc8c07c0000246258df605c00004054768184500664644ae039443439be882a62be602428ffdc1a58df24100cf7a40c9f860408) (.sum 14 9 0x1092820087041908525138c423041404))))) (.sum 33 13 0x9e017092c581603f0768621c0000028c462c0b45e09e00c2e13c0261489e017884380e143432f97207161ee10309f86081034fa2404)) (.sum 32 12 0x3b40c09213bed07083be80660000146213c0185c1da040521da06442380e14340332341231605c104bb2c40cd3818408))))) (.sum 33 13 0x142928084266c343200000918879c980a4a149444e1e7282170dd5a50803756983012ecb416033232090f39310411932a81020686c00)) (.step 62 (.step 44 (.step 59 (.step 18 (.step 51 (.sum 32 14 0x4a25e07cb1c24076ef4900660000346228e078580000605428e078522512f44ccd3d2434b8dd302476809422425ca41a28e01c10806a740e) (.step 57 (.sum 13 6 0x20ed07261c30d1048c22) (.step 76 (.sum 13 5 0x1098839219186cc30) (.step 63 (.sum 31 14 0x3b40c03f08485866000018c476819180000082a0e672052380e1868399c90b0f04481213c01c221490f834031bf04879c9a083029dc08) (.sum 32 15 0x315f3098c57c407e09e1707206af406600001462315f145e315f1056315f105204f0bc36331d5c34228f7824228f7c22161ee4121e72640e56724408))))) (.step 51 (.sum 31 13 0x366640769f8600cc0000518880e1c2e18af9858000040a862be6149ad06a1a04da842204da8830587b9049465da081e72840e) (.step 45 (.step 52 (.step 19 (.sum 12 2 0x866826) (.step 19 (.sum 15 5 0x407610b88098a110c1c) (.step 19 (.step 57 (.sum 13 4 0x83930e1868826) (.step 64 (.sum 31 14 0x3b40c04000001462315f30b000008150c57cc293b40c450e69da8689e00d0889e00e0e161ee41209dec82079ca103a7e18204032fe404) (.sum 14 7 0x208041c98645138c362090c20))) (.step 19 (.sum 15 6 0x42c0852204c3040a074404) (.step 19 (.sum 13 4 0x8342169858826) (.sum 12 2 0x876826)))))) (.step 53 (.sum 33 12 0x1da0603b0d24581a8f69340d0fcde806600000a3104f00617065f090b00199185600cc9c2a0e03850d0b0f708194ca18408) (.step 55 (.step 54 (.sum 14 8 0x81b906c61a085821588545131434) (.sum 32 13 0xd61c06eb1c0406c0000346267b0d85c67b2785ab1c1e056fbcfa85206b0e44caedb143458e12430425ca4126206640eef490408)) (.sum 34 13 0xb1c240765a1b501b858df206a4984c81980c0c706400000d1883b40485c0767ce160000060541d9f96148b436a44a10972904a155c2408)))) (.step 52 (.step 55 (.step 19 (.sum 12 2 0x866826) (.step 19 (.sum 15 5 0x407610b88098a110c1c) (.step 19 (.step 57 (.sum 13 4 0x83930e1868826) (.step 64 (.sum 31 14 0x3b40c040000014620197f0b462be6160000102a18af9852768188a1cd3b50d148c1211148c141c2c3dc8240d5dd040f3942074fc30408) (.sum 15 7 0x10201039086860c821692271436))) (.step 19 (.sum 15 8 0x10b441608292026284430712076404) (.step 19 (.step 54 (.step 65 (.sum 15 11 0x820a037085a20ac4151226144048684098a110c1c) (.sum 13 3 0x42090d8c3e)) (.sum 31 12 0x768180ecc57cc1b0ecf9c3400001462278030b8000081518af9829380e1434cbe1281d61ee10327e1820434f33404)) (.sum 12 2 0x876826)))))) (.sum 33 14 0x62c1e0ed31d1b06e79fae0341624f6190000038c40000305425076429263a37128941d98582780342209e00e0c2a79b30410972881877a48408)) (.step 53 (.sum 33 12 0x1da0603b0d24581a8f69340d0fcde806600000a3104f00617065f090b00199185600cc9c2a0e03850d0b0f708194ca18408) (.step 55 (.step 57 (.sum 14 6 0x81da07221a085c50e1434) (.sum 32 14 0xb1c240720d5dc06e58de2068000034620ecfb85c4a0ec858000060544a0ec85206aee44c58e1243655f7f434425ca4126206640eef490408)) (.sum 34 13 0xb1c240765a1b501b858df206a4984c81980c0c706400000d1883b40485c0767ce160000060541d9f96148b436a44a10972904a155c2408))))))) (.step 45 (.sum 14 9 0x207cc1d905a6159052513143470b8c2c) (.sum 31 14 0x976583e44c20076000018c462be2168c57c42b18af885212ecb89833ef30d0c57ce172c9d942208cb484062067060587ba0927e18408))) (.step 53 (.step 45 (.step 59 (.step 19 (.sum 31 13 0x36664076000028c4a32f4170c57cc2c00002054315f30a4d68350d27e1801304da842204da8830587b9049465da081e72840e) (.step 19 (.sum 15 5 0x407610b88098a110c1c) (.step 19 (.step 51 (.sum 32 13 0x3666407cef4900660000346258de805c4a0ec858000060544a0ec8521b33244cc35d543458e12026425ca41258de2410768aa40e) (.step 52 (.step 57 (.sum 13 4 0x83930e1868826) (.step 64 (.sum 33 14 0x2c7090100000034622153dc2e11add61600000c0a84d66385258e12228567b1d0d0fd3fa84406aee41e1dfc3e0e109729048c40cc81cef490408) (.sum 15 8 0x810081c8434306410b421612271436))) (.sum 33 12 0x1a48b0351b1e5c1a1f9bd00cc000014621bf4182e0cbe12160033230ac019938541c070a1a076818098b0f708194ca18408))) (.step 19 (.sum 13 5 0x86a42c209a844c1c) (.step 19 (.step 51 (.sum 31 12 0x768180ed3f0c01980000a312c22085c30c3e0b000008150c30f829380e14340136a04c587b9049610f6081dd7340e) (.step 52 (.sum 13 4 0x8342169858826) (.sum 33 12 0x1da0603b0d24581a8f69340d0fcde806600000a3111ae1817065f090b00199185600cc9c2a0e03850d0b0f708194ca18408))) (.sum 12 2 0x876826)))))) (.sum 14 9 0x207cc1d905a6159052513143470b8c2c)) (.step 59 (.step 19 (.sum 31 13 0x36664076000028c4a32f4170c57cc2c00002054315f30a4d68350d27e1801304da842204da8830587b9049465da081e72840e) (.step 19 (.sum 15 5 0x407610b88098a110c1c) (.step 19 (.step 51 (.sum 32 13 0x3666407cef4900660000346258de805c4a0ec858000060544a0ec8521b33244cc35d543458e12026425ca41258de2410768aa40e) (.step 52 (.step 57 (.sum 13 4 0x83930e1868826) (.step 64 (.sum 31 14 0x3b40c040000014622fc740b862be6160000102a18af9852768188a1cd3b50d148c1211148c141c2c3dc8240d5dd040f3942074fc30408) (.sum 15 7 0x10201039086860c821692271436))) (.sum 33 12 0x1a48b0351b1e5c1a1f9bd00cc000014621bf4182e0cbe12160033230ac019938541c070a1a076818098b0f708194ca18408))) (.step 19 (.sum 13 5 0x86a42c209a844c1c) (.step 19 (.step 51 (.sum 31 12 0x768180ed3f0c01980000a312c22085c30c3e0b000008150c30f829380e14340136a04c587b9049610f6081dd7340e) (.step 52 (.step 55 (.sum 15 10 0x2037106a10b4415882a244c48684098a110c1c) (.sum 32 13 0x3b40c076cbe1206e9c0e78682de280640000146213c0185c00002054315f305265f0944a315f342c7e6f4410587b840c4fc30408)) (.sum 33 12 0x1da0603b0d24581a8f69340d0fcde806600000a3111ae1817065f090b00199185600cc9c2a0e03850d0b0f708194ca18408))) (.sum 12 2 0x876826)))))) (.sum 15 9 0x207ca0ec21a882d0856289850d06172400))) (.step 59 (.step 51 (.sum 31 12 0x71a700ec781d01aa7e180330000146239a180b82442a16009b402b284e6852701c286804da90b8b0f72093b43240e) (.step 19 (.sum 12 2 0x866826) (.step 19 (.sum 15 5 0x407610b88098a110c1c) (.step 19 (.step 52 (.sum 32 12 0x315f306a2c6f68680000146204efe85c00002054315f3052380e14341da06026161ee4124fd1b40e4fc304088d6eb404) (.step 54 (.sum 33 12 0x1a48b0361b1e5c1a1f9bd00cc000014621bf4182e0cbe12160033230ac019938541c070a1a076818098b0f708194ca18408) (.step 56 (.sum 15 7 0x61c0436085c10b041492076404) (.sum 32 12 0x2c6f687004efc86ca16240660000146204efe85c0000205404efc852380e14341da060260d11c4122434840cf1254408)))) (.step 19 (.sum 15 7 0x21a842e085820a460992076404) (.step 19 (.step 65 (.sum 13 3 0x42090d4c40) (.step 57 (.sum 31 14 0x18af984158ded076767ce0e400003188c57d42e00001054315f30a462be70f8ecf9e1c39a6443465f0981cb0f710313f0c2041a799c04) (.sum 32 14 0x5c359082b1c24072000034622e1b285c1f4b7058000060544d6638522e1acc3e58e124364f491434276be826425ca4126206640eef490408))) (.sum 12 2 0x876826))))))) (.step 45 (.sum 14 9 0x207cc1d886a4169856414944c50d1c2e) (.sum 31 14 0x976583e44c20076000018c462be2168c57c42b18af885212ecb89833ef30d0c57ce172c9d942208cb484062067060587ba0927e18408))))) (.sum 32 14 0xc73bf07c0b3b386400002c621780085c1650385644207852639dfc4a16508c2e2dd0442c3033a420374d341a33c06c18c76784085641f402))))) (.step 45 (.step 43 (.step 46 (.step 61 (.step 57 (.step 59 (.sum 14 7 0x107a81db07270e14345088c18) (.step 66 (.sum 13 4 0x84221d98a0c34) (.sum 30 12 0x4eff8213cd8187a066401900000c62277fd138000142e3b42b0818af8c1a4f0070601991c0eda01902a7e18408))) (.step 18 (.sum 30 12 0x555fa1e9da0507200003188ed02c3634db90d00000c30767e00904effc2262be30681991c0eda01902a7e18408) (.step 62 (.sum 13 5 0x107cc3d3131868c0e) (.step 44 (.sum 30 15 0x332707cb8af01e9da0607200003188ecfb05c3b3f016000010540664f128ed034362e7690d18af782462bdf068ecfb410da00902a7e18408) (.step 41 (.sum 31 15 0xf39301f0000d0390404a064000028c4368061606d00c2a0da018523ce4c894000350d80000a18252024222c3dc834767e10627e1820410a88402) (.sum 31 14 0x1e72603e0001a072080940c8000051886d00c2c0da018523ce4c894000350d80000a18252024222c3dc834767e10627e1820410a88402)))))) (.step 70 (.sum 13 4 0x84630e1868c00) (.step 19 (.step 21 (.sum 12 2 0x87a82a) (.step 21 (.sum 30 12 0x76810231289987a00003188ed0243634dbb0d0000142e767e00aa7e1802613bff0898af8c1a0664703b680640a) (.sum 31 12 0x18119f60661e80000631000064361a6dd868000050b8c57c41527e1802609dff8443b3f10600cc8e0925d9640c))) (.step 19 (.sum 13 4 0x846219186c826) (.step 19 (.step 18 (.step 57 (.sum 13 4 0x83930e1868826) (.step 44 (.step 63 (.sum 31 15 0x332701f9c072839000014620664e8c000008160000102a1c072c36380dd868f35fe0905bc8611315ef41a0664e821b401102a7e18204277da404) (.step 41 (.sum 31 14 0x34a9803f524af072000028c469531178b85282c170a505434a980a4a495f0d87744e1a01a54c302c3dc824d5f2d03a7e182043e6fb404) (.sum 30 15 0x277fc07e9e0101c80000c62277fd1789dff058277fc1493c02436211bb0d00000c3013bea0904efac1a187f3049919240e9f861021f37dc04))) (.step 41 (.sum 31 14 0x357a03d3b40a072000028c462be2160c57c42a18af88523b40a86c69b710d00000a183b3f0024767e0844587b9048f3932074fc30408) (.sum 31 13 0x6af407a768140e400005188c57c42c18af88523b40a86c69b710d00000a183b3f0024767e0844587b9048f3932074fc30408)))) (.step 21 (.sum 12 2 0x87a82a) (.step 21 (.step 44 (.step 57 (.sum 13 4 0x83930e1868826) (.step 41 (.step 63 (.sum 32 14 0xed03007e1090b07a000014623b40c46000c6f85a1c0748541c072852380e14341cce442c3d9f102a27803422161ee41a1dab6c104fc30408) (.sum 33 15 0x62bde01fa9f81c0e400004462315ef22f18af98160c57cc0a862bde05253f03a1b0e15f50d013bf604809dfb4200a8dfe0947f9db03a1afc48193f0c0408)) (.step 52 (.step 63 (.sum 31 14 0x3b40c03f0848587a000018c476819180000082a0e671052380e1868399c90b0f04481513c01c221490f834031bf04879c9a0827e18408) (.sum 15 10 0x203f107220d02190a2f0c3610483080a073404)) (.sum 31 14 0x357703d3b40c072315ef0d000005188c57cc2c00002054315ef0a4768190d8d36da1a09dfd02a13bfa844587b9048f3942074fc30408)))) (.step 41 (.sum 32 13 0xe67f307a00001462315f105a315f1058315f1052380e143418af9c309dfd202a04f0c8269dfd2422033234124bb2c40c4fc30408) (.sum 31 12 0xd5e80f400005188c57c42c18af8852701c2868000090b9d9f80151da04026767e0844587b9048f3932074fc30408))) (.step 51 (.sum 31 11 0x1f60661e93f0c03300000c621a6e9868000030c0c57c4150000682609dff8443b3f10600cc8e0925d9640c) (.step 57 (.sum 13 4 0x83930e1868826) (.step 63 (.step 41 (.sum 31 14 0x3b40c03f0848587a000018c476819180c57cc2a18af8852380e186813be10b09e00e1113c01c1e161ee82413c2f0405243e0727e18408) (.sum 31 14 0x3b40c03f0848587a000018c476819180000082a18af8852380e186813be10b09e00e1113c01c1e161ee82413c2f0405243e0727e18408)) (.step 44 (.sum 32 15 0xecfb007ed140f87acf60a07200002c623b3ec45e3b3ec05c3b3f10580000505467b054362472dc347b6d582a7b6d5824374d34120befac0ec7678408) (.step 54 (.step 55 (.step 64 (.step 20 (.sum 12 2 0x866828) (.step 20 (.sum 14 10 0x420207e41b886c31788563140c4c50d0828) (.sum 14 7 0x206e2170856513143440a1024))) (.sum 16 11 0xc0806072206e106c8064105a18580856644e144c3436)) (.sum 33 16 0xc57b403f5477fc1e862c420e4d245006e315ef03619697c190000048c462bda45e315f102c000010150d245089418b10c3653ee8a1114fba306161ee08189f860408)) (.step 41 (.sum 31 13 0x6af407a000340e4ecfc01b00000a31228f785c315f10a94fba21480006a1b380d44343b3f2860587b9048f3932074fc30408) (.step 56 (.step 64 (.step 20 (.sum 12 2 0x866828) (.step 20 (.step 55 (.sum 31 13 0x3b40a080620660f4e9b3c1b8000063109e0105c13c020ac76815140e9b3e2656ddd43400001860b1bea0a0587ba0927e18408) (.sum 32 13 0xc19de07a0001a0706925c06e1a2520640000146218b0585818b058523492e44a000014303b40a4221da05418587b840c4fc30408)) (.step 55 (.sum 14 7 0x206e2170856513143440a1024) (.sum 32 13 0xc19de07a0001a0706925c06e1a2520640000146218b0585818b058523492e44a000014303b40a4221da05418587b840c4fc30408)))) (.sum 14 8 0x820107221c18645138c3620a8824)) (.sum 32 13 0xf630c07a3492e07234914070000014620199185c019918561a4974361a6dc4340000143006adc4220356e418587b840c4fc30408))))))))))) (.step 19 (.step 18 (.sum 14 5 0x8262090c1a902a404) (.step 21 (.sum 12 2 0x87a82a) (.step 21 (.sum 14 5 0x82a2098c1a902a404) (.step 20 (.sum 31 11 0x1f60321e800006310d36e4340000186062c160a93f0c0140000d02609dff8443b40b0600cc8e0925d9640c) (.step 20 (.sum 12 2 0x828826) (.step 55 (.sum 14 7 0x206e2170856513143440a1024) (.step 41 (.sum 32 14 0x6206607ab369406e21a690640000146204eff85c3650a8547191485259b4a44a1da064303b4240263b40a4223b40a41e161ee4124fc30408) (.step 44 (.sum 14 6 0x217085880a20264090c1c) (.sum 32 13 0xc19de07a6925c06e1a2520640000146218b0585818b058523492e44a000014300001a0263b40a4221da05418587b840c4fc30408))))))))) (.step 19 (.step 66 (.step 54 (.step 44 (.step 52 (.sum 13 4 0x8342169858826) (.step 53 (.sum 32 13 0x76818084fcde807a3491606a7b49a0680000146213c0185c46b8605801993856000020543b40c450734ed434587b840c4fc30408) (.step 55 (.sum 15 7 0x101b8436085a20ac913121a1826) (.step 41 (.sum 34 14 0x58e120212f69b807a7b49a01b858df206a00000d1883b40485c1637e0160767e58541d9f7e148b1c244503da4d112863593434425ca1030ef490408) (.sum 32 14 0x76810084fcde807aa462006e1d9fc06a0000146213c0185c1d9fc058277f68523b4084505231044a211d94340000242e587b840c4fc30408))))) (.step 55 (.sum 15 7 0x101b8436085a20ac913121a1826) (.step 41 (.sum 32 14 0xc1a1007a6922806e1a21f0640000146218ae085818af885418b108523491444a0001a42e0001842c3b3d84221d9ec418587b840c4fc30408) (.sum 32 14 0x20084c19f007a6922806e1a21f0640000146218af885818af8852000104503491444a0000242e3b3f84221d9fc418587b840c4fc30408)))) (.step 55 (.sum 32 13 0x768100846206607a74d9c06e0000146213c0185c13c018563b4084503a6ce44cadbb74340000242e58df4026161ee4124fc30408) (.step 44 (.sum 33 14 0x1da060109f9bd007a0664e03704f0061b0000048c42780305c09e02c2c000010150ed0308a00664e44a701c621a1d9f7e09961ee08189f860408) (.step 41 (.sum 32 13 0xfcde807a6922806e3b3f006c00001462228f785c18af885453ee88523491444a037cd4341d9ec4300001a42e587b840c4fc30408) (.sum 32 14 0x20084c19f007a6922806e1a21f0640000146218af885818af8852000104503491444a0000242e3b3f84221d9fc418587b840c4fc30408))))) (.sum 31 12 0x4f0061184eff821399fcc3d01990064000018c4277fd1389e00e1b0000142e315f104c066470492ecb20627e18408)) (.step 66 (.sum 13 4 0x8423141868826) (.step 71 (.step 41 (.sum 33 14 0x9e00c119c5a560847e6f403d349134190000028c43491405a00cc8c2b19e25a149c5a5689c2780343633c4c6170cbe0b0b0b0f708184fc30408) (.sum 33 15 0x6789682384f006118e2d2b0843f37a03d1a489a190000018c467896c600d24502d0cbe0a148e2d2b89c13c01c3600000a171350330b0587b881827e18408)) (.step 44 (.step 41 (.sum 33 14 0x3ba8d011c701c20843103303d000005188eea348bc13c0185c0f39302d0c8c9e1592b8800a4380e144e4ae212171039f40982c3dc8244fc30408) (.sum 31 14 0x277fc0474521108c000028c44eff91789dff02c13bfe0524521186c55f630d0000121704efac16187f2824c8c9103a569ae0439800c04)) (.step 41 (.sum 33 14 0x3ba8d011c701c20843103303d000005188eea348bc13c0185c0f39302d0c8c9e1592b8800a4380e144e4ae212171039f40982c3dc8244fc30408) (.sum 32 13 0xb1be808cecfc008406af407a974f30640000146218af885818af8852767e044e58df44360000242e161ee4121e72640e4fc30408)))))))))))) (.step 62 (.step 54 (.step 61 (.sum 13 5 0x107cc3d3131868c0e) (.step 41 (.step 19 (.sum 33 13 0xa942b87a00001e31062b82170c57ac0a8acccb8525347da1a1283f30b8c57ac859172a80261da18a110768630609ad82824833e5c0e) (.step 19 (.sum 32 12 0xfcde807a000014627169585ca5fa985a01991856d8f2c052380e1434d8f2e42ea461842cbb528026587b840c4fc30408) (.step 19 (.step 20 (.sum 33 12 0x706f383d0000151888a3de0b89dfd20547b6da8294611950d058ded8609dfd242cc767801419ec9e098dd34c824dd5ad40e) (.step 20 (.step 57 (.sum 13 4 0x83930e1868826) (.step 76 (.sum 13 5 0x1098839219186cc30) (.step 63 (.sum 32 13 0xed03007e000014623b40c46013c0185c2ba350542ba33052380e14342ba3542c05bbe028161ee412235d6c100919340e4fc30408) (.step 21 (.sum 12 2 0x87a82a) (.step 21 (.sum 33 14 0xa7e071313bfd407e0c6c843d0000071889dfea8bc04f0b85a02785c2b14fc02148a82a38683b40482a1da02611084b950485175b81c77a48408) (.step 18 (.sum 31 12 0x2131ccfe61e8ed0203900000c621da0486c34dbb0d0c57c4151d9f802409dff844066470492ecb20627e18408) (.sum 34 15 0x20050407e7e6f401e8f695907210cf0e1b00b2ea8640000091888014145e0f3606170433c78560000101507b4acc36297ea60a8a5fa98242c3dc10309f860408))))))) (.step 18 (.sum 33 13 0x1f9bd007a00cc9c360000091880331f0b4033270560000202a1c07090d0cf1310503b40c0263da4941204efe908961ee08189f860408) (.sum 34 13 0x2f69b807a00000d1887b49285c10028216804cba856000018150a82a34340ecfb10b0d8f2e028163848098d8f2e024425ca1030ef490408)))) (.step 19 (.step 18 (.sum 14 5 0x8262090c1a902a404) (.sum 15 10 0x42e085410a430b0c1310242834503a2057404)) (.step 19 (.step 55 (.sum 15 7 0x101b8436085a20ac913121a1826) (.sum 34 13 0x2f69b807a5da9401b81328506400000d1883b40485c07686216858ddf8542c6fae148bb52844a1638490b8767f842c425ca1030ef490408)) (.sum 32 12 0xfcde807a000014623491405a0199185667896852380e143467898c2e32f82c2ce2d2b026587b840c4fc3040827803400)))))) (.step 52 (.step 70 (.sum 13 4 0x84630e1868c00) (.step 18 (.step 74 (.step 71 (.step 57 (.sum 15 11 0x10238839086828c021684290c38186850b04120c22) (.step 63 (.sum 31 14 0x3b40c03f0848587a000018c476819180000082a0e671052380e1868399c90b0f04481213c01c221490f834031bf04879c9a0827e18408) (.sum 30 14 0x9dff01fa7804072277fc1a00000c62277fd1793c02436211bb0d00000c3062be20918af8c1a2de4303b680640a9f8610232f7bc04))) (.sum 14 6 0x225208e21a0c5e3039c04)) (.sum 31 11 0x4eff8250ed0a846000014621da1586ca4f5b0d0000121718af8c160664681db4031029b89be0412004c04)) (.step 63 (.sum 32 14 0xed03007e000014623b40c4600e04385c00002054315f1052380e1434315f342c0b77c42205bbe41c161ee4121229cc101490f40e4fc30408) (.step 19 (.sum 32 13 0x7681008c58de30680000246209dff05c62be20523b40843634dba4340000442e62be242c9f8600260d684c12be785c0e7b55e40c) (.step 19 (.sum 13 4 0x846219186c826) (.step 19 (.step 57 (.sum 13 4 0x83930e1868826) (.sum 15 10 0x203f107220d02190a2f0c3610483080a073404)) (.step 19 (.sum 14 6 0x21a085230b0826503b404) (.step 19 (.sum 13 4 0x8342169858826) (.sum 13 6 0x211886461b4099048c20))))))))) (.step 44 (.step 53 (.step 55 (.sum 14 7 0x206e41a986821608565131434) (.sum 34 13 0x2f69b807a6c79601b830c8906400000d1880ecfe85c0b1bc616067ae1852363cb11280000642e0ecfc10b10972840c3bd24102058e0c400)) (.step 55 (.sum 14 7 0x206e41b186821608565131434) (.sum 34 13 0x2f69b807a6c79601b83b3f006a0c32241900000346203b3fa1702c6f185819eb86148d8f2c44a0000190b90972840c3bd24102058e0c400))) (.step 55 (.sum 14 8 0x81b906c61a085c21608565131434) (.sum 34 13 0x2f69b807a6c79601b830c8906400000d1883b3f005c0b1bc616067ae1852363cb11280000642e0ecfc10b10972840c3bd24102058e0c400)))))) (.step 41 (.sum 32 12 0xa45e806c000034625da7885c56f8485a4d663854eb157852a82a343444ce84301412a42e425ca4126206640eef490408) (.step 44 (.step 55 (.step 57 (.step 59 (.sum 15 10 0x303b607220d8617042d08526870d0d0a073404) (.step 56 (.sum 15 6 0xc38086c10b041492076404) (.step 70 (.sum 13 4 0x84630e1868c00) (.step 66 (.sum 13 4 0x84221d98a0c34) (.sum 32 13 0x7680908c3b3fa0844a0e98709acc706e00001c621d9fd44e4d663c4c3b404c36489b3c340000342e212e54123103340e77a48408))))) (.sum 32 13 0xb1c240723b3ec06c000034620ecfb85c2c6f68580000605467adc85258e124364f4914341af0bc12be022c0e9dafa40cef490408)) (.step 51 (.sum 32 14 0x401a806e3b3f006cef490066000034620ecfe85c2c6f185867ae1852200d444a2f3c34340000642eb1c1842058e0c418425ca4127688e40e) (.sum 34 13 0x1b1e5806e0ecfc01b2f69b80660c32241900000346203b3fa1702c6f185819eb86148d8f2c44a0000190b90972840cf9792102058e0c400))) (.step 55 (.step 57 (.step 59 (.sum 15 10 0x303b607220d8617042d08526870d0d0a073404) (.step 70 (.sum 13 4 0x84630e1868c00) (.sum 34 13 0x2153b808c58de801d80d5e806e16f114190000034621283a61604a0e985201abd11310a9dc4360000190b8425ca412188199038ef490408))) (.sum 32 13 0xb1c240723b3ec06c000034623b3f205c2c6f68580000605467adc85258e124364f491434425ca4129696440eef4904089dafa404)) (.step 51 (.sum 32 14 0x401a806e3b3f006cef490066000034623b3f005c2c6f185867ae1852200d444a2f3c34340000642eb1c1842058e0c418425ca4127688e40e) (.sum 34 13 0x1b1e5806e0ecfc01b2f69b80660c3224190000034620ecfc01702c6f185819eb86148d8f2c44a0000190b90972840cf9792102058e0c400)))))) (.step 41 (.sum 32 14 0xc73bf07c0b3b386400002c621780085c2dd0405444207852639dfc4a16508c2e2dd0442c3033a420374d341a33c06c18c76784085641f402) (.step 44 (.sum 33 14 0x25a5900f8474d306400001a3103b3ee17058ded0b00000605433d6e42925a591128767d8858b1c244202c70920c109729049de9208107450e402) (.sum 33 14 0x25a5900f8474d306400001a310ecfc817058ded0b00000605433d6e42925a591128767d8858b1c244202c70920c109729049de9208107450e402))))) (.step 46 (.step 66 (.step 18 (.step 41 (.step 51 (.sum 30 12 0xed020211557e86600003189da04450e69d30d0000142eb1be80913c01c2262be30681991c0eda0190292899c08) (.step 57 (.sum 14 7 0x208441c945030e1c342090c22) (.step 63 (.sum 32 14 0xed03007e1090b066000014623b40c46000c6f85a1c0748541c072852380e14341cce442c3d9f102427803422161ee41a1dab6c106053b408) (.step 44 (.sum 32 14 0xd2a6007ea495e0720000246234a9845e2e14a0582e14a05434a98052524af4361dd13434034a94300d05ec128a313c0e7cdf640c9f860408) (.sum 31 14 0x1da0503906af4066000028c462be2160c57c42a18af88523b40a86c69b710d00000a183b3f0024767e0844587b9048f39320756724408))))) (.step 44 (.step 51 (.sum 31 14 0x3b40c0424fc30066000028c44a25e171014d02c000020541b4010a4ed0311439a76a1a188c202404da8844587b9069014c2081e72840e) (.step 57 (.sum 14 7 0x208441c945030e1c342090c22) (.step 63 (.sum 31 14 0x3b40c03f08485866000018c476819180000082a0e671052380e1868399c90b0f04481213c01c221490f834031bf04879c9a083029dc08) (.sum 32 14 0xd2a6007ea495e0720000246234a9845e2e14a0580694e05634a98052524af4361dd13434034a94300d05ec128a313c0e7cdf640c9f860408)))) (.sum 31 13 0x76810084000028c4555fa160aabf4293b408450e69d2868000090bac6fa012523004220d5e88343dbe9048f3932074fc30408))) (.step 57 (.step 21 (.sum 15 8 0x8108c1c92281c38686840a8a110c18) (.step 21 (.sum 14 7 0x208441c945030e1c3420a8c22) (.step 19 (.sum 34 13 0x3ec0cc084bc42041c8000014627d819914178840c38c2ddd90d00000242e0c57c40a84fc300264138c90889b211c1800cc8d0484bb2c40c) (.step 19 (.sum 15 7 0x102112281c34304c508860c1404) (.step 19 (.sum 13 4 0x83930e1868826) (.step 19 (.sum 13 6 0x20e4c388154099831404) (.step 19 (.step 41 (.step 55 (.sum 16 11 0x4072806e105c185a2056444c24386434242e0c2c2826) (.sum 34 16 0xda4f08212a79b20721a48a01b800001462062be2150315f10526d27851403491444a54f3650e28d793434062beb0b818af8c2c3f37a10887e6f4418161ee10304fc30408)) (.step 55 (.sum 16 11 0x4072806e105c185a2056444c24386434242e0c2c2826) (.sum 34 16 0xda4f08212a79b20721a48a01b800001462062be2158315f10526d27851403491444a54f3650e28d793434062beb0b818af8c2c3f37a10887e6f4418161ee10304fc30408))) (.sum 13 4 0x8423141868826)))))))) (.step 44 (.step 41 (.step 51 (.sum 30 13 0x3b40c072d23f8198000146213bfa171d9f805862be61518af7852768190d9a6db434587b9049d9f641079ca1039b332408) (.step 52 (.step 63 (.sum 32 14 0xed03007e000014623b40c4600848585c1290d0582716b85427169852380e143405dec42c16ef842216ef841e161ee412310334104fc30408) (.sum 15 10 0x203f107220d02190a2f0c3610483080a073404)) (.sum 31 13 0x3b40c0723b3ec0d01abb81980000a3104efe85c3b3f00b062be6150c57bc291da0643634db6868587b9048f3942075671e408))) (.step 51 (.sum 30 13 0x3b40c072d23f8198000146213bfa171d9f8058000081518af7852768190d9a6db434587b9049d9f641079ca1039b332408) (.step 52 (.step 63 (.sum 32 14 0xed03007e000014623b40c4600848585c1290d0580000205427169852380e143405dec42c16ef842216ef841e161ee412310334104fc30408) (.sum 15 10 0x203f107220d02190a2f0c3610483080a073404)) (.sum 31 13 0x3b40c0723b3ec0d01abb81980000a3104efe85c3b3f00b000008150c57bc291da0643634db6868587b9048f3942075671e408)))) (.step 62 (.step 53 (.step 41 (.step 51 (.sum 31 15 0xe68601f1da060393b3f406a9f8600cc00005188c57d42c18af8854315ed0a473431130ed0321b373e7434767e4844ecfc9078b0f72093b43240e) (.step 52 (.step 63 (.sum 32 14 0xed03007e08485868000014623b40c460315f3054315f1052380e143409df042c278034222780341e161ee4121229cc101490f40e4fc30408) (.sum 16 10 0x807e207228681064245e085a08581436240e6404)) (.sum 32 14 0x1da060724efe706a18af6868733eb86600000c6218af8858000010540ed034360d36dc34364efc22364efc1e01993c1225d8e40c9b203c08))) (.step 51 (.sum 31 15 0xe68601f1da060393b3f406a9f8600cc00005188c57d42c00002054315ed0a473431130ed0321b373e7434767e4844ecfc9078b0f72093b43240e) (.step 52 (.step 63 (.sum 34 14 0xb1c2401f806af406800000d188b1c24460048a72170000060542991be148a82a34341991090b0522d0422148b41078425ca412188199038ef490408) (.sum 16 10 0x807e207228681064245e085a08581436240e6404)) (.sum 32 14 0x1da060724efe706a18af6868733eb86600000c6218af8858000010540ed034360d36dc34364efc22364efc1e01993c1225d8e40c9b203c08)))) (.step 41 (.step 61 (.sum 13 5 0x107cc3d3131868c0e) (.step 20 (.sum 31 13 0x5672407a000340e4ecfc01a80000a31228f785c315f10a94fba21480006a1b380d44343b3f28613f0c00a0b0f72091e72640e) (.step 20 (.step 64 (.sum 34 13 0xd24b8080bda6e01e8489c206a00000d1884d67685c0132d215843d0d8521a4971141114ff4340913910c09db3c028425ca1030ef490408) (.sum 32 14 0xecfc008006af407ab1bea072974f40640000146218af885818af885418af8852767e044e58df543600001430161ee4121e72640e4fc30408)) (.sum 32 14 0xfcde807a0001a0723b3f006a000014623cd8185c0199185639a5e8520000d436380d44341d9f94303491402834914024587b840c4fc30408)))) (.step 61 (.sum 13 5 0x107cc3d3131868c0e) (.step 20 (.sum 31 13 0x5672407a000340e4ecfc01a80000a31228f785c767e00ad4fba21480006a1b380d44343b3f28613f0c00a0b0f72091e72640e) (.step 20 (.step 64 (.sum 34 13 0xd24b8080bda6e01e8489c206a00000d1884d67685c12270815843d0d8521a4971141114ff4340913910c09db3c028425ca1030ef490408) (.sum 32 13 0xecfc008006af407ab1bea072974f40640000146218af885818af8852767e044e58df543600001430161ee4121e72640e4fc30408)) (.sum 32 14 0xfcde807a0001a0723b3f006a000014623cd8185c3b3f005639a5e8520000d436380d44341d9f94303491402834914024587b840c4fc30408)))))) (.step 41 (.sum 31 15 0xf39301f0000d0390404a064000028c4368061606d00c2a0da018523ce4c894000350d80000a18252024222c3dc834767e10627e1820410a88402) (.sum 31 14 0x1e72603e0001a072080940c8000051886d00c2c0da018523ce4c894000350d80000a18252024222c3dc834767e10627e1820410a88402)))))) (.step 41 (.sum 33 14 0x235c041087ce2306400000a31079c98168001950ac3ccb705246b80a270f360f0b83ccb78583bfa64200983020d09e00d0600631c8244fc30408) (.sum 33 14 0x235c041087ce2306400000a31079c9816879b030ac3ccb705246b80a270f360f0b83ccb78583bfa64200983020d09e00d0600631c8244fc30408))) (.step 62 (.step 18 (.step 59 (.step 51 (.sum 32 14 0x2512707c58e1207677a4806600001c620000605c0000305412893c4c669e54340000342c854e20243b3f8c224a0e9c1a1754e40ea381240a) (.step 41 (.step 57 (.sum 13 6 0x20ed07261c30d1048c22) (.step 76 (.sum 13 5 0x1098839219186cc30) (.step 63 (.sum 32 14 0xed03007e1090b066000014623b40c46000c6f85a1c0748541c072852380e14341cce442c3d9f102427803422161ee41a1dab6c106053b408) (.sum 33 14 0xa7e071313bfd407e0c6c84330000071889dfea8bc04f0b85a02785c2b13bfd4148a82a38683b4048241da02611084b950485175b81c907d8c08)))) (.step 57 (.sum 13 6 0x20ed07261c30d1048c22) (.step 76 (.sum 13 5 0x1098839219186cc30) (.step 63 (.sum 31 14 0x3b40c03f08485866000018c476819180000082a0e671052380e1868399c90b0f04481213c01c221490f834031bf04879c9a083029dc08) (.sum 33 14 0xa7e071313bfd407e0c6c84330000071889dfea8bc04f0b85a29f8042b13bfd4148a82a38683b4048241da02611084b950485175b81c907d8c08)))))) (.step 41 (.sum 14 9 0x207cc1d905a2159052513143470b8c2c) (.sum 14 9 0x207cc1d905a6159052513143470b8c2c))) (.step 59 (.step 21 (.sum 13 5 0x107c62630d3054c0e) (.step 21 (.step 44 (.step 41 (.step 57 (.sum 13 6 0x20ed07261c30d1054c22) (.step 67 (.sum 31 13 0x3b40c086000028c43680a1606d0142a0da00852701c2868f67c40a93c01a11161ee41a1b40182079ca103a7e182042ab01404) (.sum 13 6 0x210d07243230d9048c20))) (.step 57 (.sum 13 6 0x20ed07261c30d1054c22) (.step 67 (.sum 31 13 0x3b40c086000028c43680a160000102a0da00852701c2868f67c40a93c01a11161ee41a1b40182079ca103a7e182042ab01404) (.sum 13 6 0x210d07243230d9048c20)))) (.step 41 (.sum 33 14 0x1abb80f8b1c2407600001a31000018170941d90b04a0ec8542507342901abb91315db228690a9d602a854eb211109729048c40cc81cef490408) (.sum 33 14 0x1abb80f8b1c2407600001a31000018170941d90b0000060542507342901abb91315db228690a9d602a854eb211109729048c40cc81cef490408))) (.step 41 (.step 44 (.step 51 (.sum 31 13 0x366640769f8600cc0000518880e1c2e18af9858315f30a862bde149ad06a1a04da842204da8830587b9049465da081e72840e) (.step 52 (.step 69 (.step 63 (.sum 16 9 0x108a807e08682460085c105a10541052242c) (.step 19 (.sum 12 2 0x866826) (.step 19 (.sum 15 5 0x407610b88098a110c1c) (.step 19 (.sum 15 10 0x203f206828bc2168616082a104c2090a073404) (.step 19 (.sum 14 5 0x85c80aa0264090c1c) (.step 19 (.sum 13 4 0x8342169858826) (.sum 12 2 0x876826))))))) (.sum 33 13 0x9421e08a00002a31062be2170c24c10b0612608543092b4294611950d0691fc0541a47f41c374d320917e341040c759481d8ecf0408)) (.step 53 (.sum 33 12 0x1c07283b0cbe0a1a8f360d0d0fcde806600000a3104f00617062be20b0019918561c070a1a00664f0b8b0f708194ca18408) (.step 55 (.step 54 (.sum 34 13 0x3fca0606e5177c41b2f36ef86800000d18867b0d85c25074c160b1c1e0567f940d132a67a64341638490c0425ca412188199038ef490408) (.sum 32 13 0xd61c06eb1c0406c0000346267b0d85c67b2785a4a0dc854fbcfa85206b0e44caedb143458e12430425ca4126206640eef490408)) (.sum 34 13 0xb1c240765a1b501b858df206a4984c81980c0c706400000d1883b40485c0767ce160767e58541d9f7e148b436a44a10972904a155c2408))))) (.step 19 (.sum 31 13 0x36664076000028c4a32f4170c57cc2c18af9854315ef0a4d68350d27e1801304da842204da8830587b9049465da081e72840e) (.step 19 (.sum 15 5 0x407610b88098a110c1c) (.step 19 (.step 51 (.sum 32 13 0x3666407cef4900660000346258de805c4a0ec8584a0ec8544a0e68521b33244cc35d543458e12026425ca41258de2410768aa40e) (.step 52 (.step 77 (.step 63 (.sum 15 5 0x89a80fc518042a0c2c) (.sum 16 8 0x807e2868245e085a08581026240e6404)) (.sum 31 13 0x1da0609a000028c45f8e8170211c42c09df68544eff50a4e03850d02ddf01505bbe41e2c3dc824bf20104006912074fc30408)) (.step 54 (.sum 34 12 0x197c141b0d759a8687e6f40198000024621b8dca17062be205800cc8c158701c243400664f0c039a788262c3dc103299430408) (.sum 33 12 0x58e020360504a8198000068c467b0d85c33d93c2d128372151f79f50a4a82a34342c709218109729048b6ab081d035ba408)))) (.step 19 (.sum 14 5 0x85c80aa0264090c1c) (.step 19 (.step 51 (.sum 31 12 0x768180ed3f0c01980000a312c22085c30c3e0b06187c150c30e829380e14340136a04c587b9049610f6081dd7340e) (.step 52 (.sum 13 4 0x8342169858826) (.step 55 (.sum 34 13 0x3fca0606e19ec361a00000346219ec36170b1c1e05a2c7078159fe50344ca99e990d058e124305177c4098425ca412188199038ef490408) (.sum 34 13 0xb1c240767b49a01baf69b8066139a44190000034621637e01701d9f38581d9f96150767df8523da4d112858df242c425ca1033e5e48408)))) (.sum 12 2 0x876826))))))) (.step 19 (.step 44 (.sum 31 13 0x36664076000028c44070e170c57cc2c00002054315ef0a4d68350d27e1801304da842204da8830587b9049465da081e72840e) (.sum 31 13 0x36664076000028c4a32f4170c57cc2c00002054315ef0a4d68350d27e1801304da842204da8830587b9049465da081e72840e)) (.step 19 (.sum 15 5 0x407610b88098a110c1c) (.step 19 (.step 44 (.step 51 (.sum 32 13 0x3666407cef490066000034620ecfb85c4a0ec858000060544a0e68521b33244cc35d543458e12026425ca41258de2410768aa40e) (.step 52 (.step 69 (.step 63 (.sum 16 8 0x108a807e08682460085c105a1052242c) (.sum 15 10 0x203f206828bc2168616082a104c2090a073404)) (.sum 33 13 0x9421e08a00002a31062be2170c24c10b00000a0543092b4294611950d0691fc0541a47f41c374d320917e341040c759481d8ecf0408)) (.step 54 (.sum 34 12 0x197c141b0d759a8687e6f401980000246202de4217062be205800cc8c158701c243400664f0c039a788262c3dc103299430408) (.sum 33 12 0x58e020360504a8198000068c467b0d85c33d93c2d2c7078159f79f50a4a82a34342c709218109729048b6ab081d035ba408)))) (.step 51 (.sum 32 13 0x3666407cef4900660000346258de805c4a0ec858000060544a0e68521b33244cc35d543458e12026425ca41258de2410768aa40e) (.step 52 (.step 69 (.step 63 (.sum 16 8 0x108a807e08682460085c105a1052242c) (.sum 16 8 0x807e2868245e085a08581026240e6404)) (.sum 31 13 0x1da0608a000028c441ee21705c5d02c00002054315ef0a4e03850d0691fc150d23fc1e2c3dc8240d5dd040f3942074fc30408)) (.step 54 (.sum 34 12 0x197c141b0d759a8687e6f40198000024621b8dca17062be205800cc8c158701c243400664f0c039a788262c3dc103299430408) (.sum 33 12 0x58e020360504a8198000068c467b0d85c33d93c2d2c7078159f79f50a4a82a34342c709218109729048b6ab081d035ba408))))) (.step 19 (.sum 14 5 0x85c80aa0264090c1c) (.step 19 (.step 44 (.step 51 (.sum 31 12 0x768180ed3f0c01980000a3113c0185c30c3e0b000008150c30e829380e14340136a04c587b9049610f6081dd7340e) (.step 52 (.sum 13 4 0x8342169858826) (.step 55 (.sum 34 13 0x3fca0606e19ec361a00000346219ec36170b1c1e05a2c7078159fe50344ca99e990d058e124305177c4098425ca412188199038ef490408) (.sum 34 13 0xb1c240767b49a01baf69b8066139a44190000034620ed0121701d9f3858000018150767df8523da4d112858df242c425ca1033e5e48408)))) (.step 51 (.sum 31 12 0x768180ed3f0c01980000a312c22085c30c3e0b000008150c30e829380e14340136a04c587b9049610f6081dd7340e) (.step 52 (.sum 13 4 0x8342169858826) (.step 55 (.sum 34 13 0x3fca0606e19ec361a00000346219ec36170b1c1e05a2c7078159fe50344ca99e990d058e124305177c4098425ca412188199038ef490408) (.sum 34 13 0xb1c240767b49a01baf69b8066139a44190000034621637e01701d9f3858000018150767df8523da4d112858df242c425ca1033e5e48408))))) (.sum 12 2 0x876826))))))))) (.step 41 (.sum 14 9 0x207cc1d905a2159052513143470b8c2c) (.sum 14 9 0x207cc1d905a6159052513143470b8c2c)))) (.step 41 (.sum 32 14 0xc73bf07c0b3b386400002c621780085c2dd0405444207852639dfc4a16508c2e2dd0442c3033a420374d341a33c06c18c76784085641f402) (.sum 32 14 0xc73bf07c0b3b386400002c621780085c1650385644207852639dfc4a16508c2e2dd0442c3033a420374d341a33c06c18c76784085641f402))))) (.step 46 (.step 43 (.step 51 (.step 44 (.step 62 (.step 54 (.step 41 (.step 53 (.step 59 (.sum 31 13 0x366640769f8600cc0000518880e1c2e28cbd058315f30a862bde149ad06a1a04da842204da8830587b9049465da081e72840e) (.sum 32 14 0x5324907c8cbf7076100df86a27e1806600000c6238cb785a100df85628bd805229924c4c1926fc3428bd942e58e4b4222c725c180b0f7412)) (.sum 32 13 0x71a7007c767f806aef490066000034623b40485c1d9ec05858ddf854b1beb85238d3844ce0fdb43458e1242e425ca412b1c9640e)) (.step 59 (.sum 31 13 0x366640769f8600cc0000518880e1c2e28cbd058000040a862bde149ad06a1a04da842204da8830587b9049465da081e72840e) (.sum 31 13 0x7688e0763ce4c0d93f0c019906b5032000014628cb630b49fa2e1604bb2c290000242eb6a3684559ded082c725a0c161ee412))) (.step 41 (.sum 32 13 0x71a7007c767f806cef490066000034623b40485c1d9ec05858ddf854b1beb85238d3844ce0fdb43458e1242e425ca412b1c9640e) (.step 55 (.sum 32 13 0x3666806e3b3f006cef490066000034620ecfe85c3b3f005867ae18521b33444cc35d74340000642e425ca412b1c9640e58e0c400) (.sum 32 14 0x401a806e3b3f006cef490066000034620ecfe85c3b3f005867ae1852200d444a2f3c34340000642eb1c1842058e0c418425ca4127688e40e)))) (.step 41 (.sum 33 14 0x25a5900f8474d306400001a3103b3ee170767e40b067ae285433d6e42925a591128767d8858b1c244202c70920c109729049de9208107450e402) (.sum 33 14 0x25a5900f8474d306400001a3103b3ee170767e40b00000605433d6e42925a591128767d8858b1c244202c70920c109729049de9208107450e402))) (.step 41 (.step 59 (.step 57 (.sum 31 14 0x1b33403b519840729f8600cc00005188c57c42c18af8854315f10a4a33090e1ad08a1a0000242eace48844ace49060b0f72091e72640e) (.step 62 (.step 53 (.sum 31 15 0xe68601f1da060393b3f406a9f8600cc00005188c57d42c18af8854315ed0a473431130ed0321b373e7434767e4844ecfc9078b0f72093b43240e) (.step 61 (.sum 13 5 0x107cc3d3131868c0e) (.sum 31 13 0x5672407a000340e4ecfc01aa7e1803300001462451ef0b862be21529f744290000d436701a8868767e50c0b0f72091e72640e))) (.sum 31 15 0xf39301f0000d0390404a064000028c4368061606d00c2a0da018523ce4c894000350d80000a18252024222c3dc834767e10627e1820410a88402))) (.sum 32 13 0xb36da0764fc3006620d6a064000014621e72605a097658580976585427e8b8521e72842e1e6cf422935c742058e4b418161ee412)) (.step 62 (.step 55 (.sum 32 13 0x3666806eef490066000034624a0e98584a0e98521b33444c6a7ef4340000642eb1bd042258de8418425ca412768a640e00024400) (.step 59 (.step 57 (.sum 33 14 0x1da2980ed639da0721e72603713f0c0198000028c418af88580c57c429079c99129639da8707285d434000012172c7259088b1c96830161ee412) (.step 61 (.sum 13 5 0x107cc3d3131868c0e) (.sum 33 14 0x222c500f40001a0723491403713f0c0198344700c8000014620c57c42c062be2148692288940000d43600000a180ecfc10883b3f0830587b840c))) (.sum 32 13 0x767e00763cdd806e4fc300663f3ff0640000146218af885818af88521e6ec44a0000242eb1be842058df4418161ee4120003a40e))) (.sum 31 13 0x3ce4c07c080920c8000051886d00c2c0da018523ce4c894000090b92901211000184202c3dc834768110627e1820410a70402)))) (.step 69 (.step 52 (.step 63 (.step 41 (.sum 16 9 0x108a807e08682460105c085a10541052242c) (.sum 16 8 0x108a807e08682460105c085a1052242c)) (.step 19 (.sum 12 2 0x866826) (.step 19 (.sum 13 7 0x21a10c885a4135089831404) (.step 19 (.sum 16 7 0x807e2868245e085a1026240e6404) (.step 19 (.sum 16 10 0x807e28681066245e085a20261416240e840ae404) (.step 19 (.sum 13 5 0x106842e2169858826) (.sum 14 4 0x21a085a8099400))))))) (.step 21 (.sum 12 3 0x86682ac08) (.step 21 (.step 44 (.step 41 (.sum 32 13 0x620660660000146227e8b85a097658580976585427e8b852380e143400d224301cce442e7823c02a7823c422161ee412b1c96408) (.step 57 (.step 55 (.step 66 (.sum 14 7 0x208441c945030e1c3420a8c22) (.sum 34 14 0xb1bd002100d5e806e2d2824190000034621283a61684a0e98581283a6149637a044e01abd11300000642e1097290486206640e3bd2410210a9dc400)) (.sum 33 14 0xd24500dcfcde806600000a31062be2168315f10b018af88521a48a22500df350d00000485c3b3f002a1d9f8211161ee1032994308101da04400)) (.sum 31 14 0x1da0603906aee066000028c462bde168c57cc2c00002054315ef0a4768190d8d36da1a3b3ec02a767d8844587b9048f3942075671e408))) (.step 41 (.sum 32 13 0x62066066000014621e72605a097658580976585427e8b852380e143400d224301cce442e7823c02a7823c422161ee412b1c96408) (.step 57 (.step 55 (.step 66 (.sum 14 7 0x208441c945030e1c3420a8c22) (.sum 34 13 0x2c6f400840357a01b8b4a0906400000d1884a0e98581283a6149637a044e01abd11300000642e1097290486206640e3bd2410210a9dc400)) (.sum 33 13 0x6922806e7e6f4033000005188315f10b018af88521a48a22500df350d00000485c3b3f002a1d9f8211161ee1032994308101da04400)) (.sum 31 13 0x3b40a0720d5e80cc00005188c57c42c18af88523b40a86c69b710d00000a183b3f002a767e0844587b9048f39320756724408)))) (.step 44 (.step 55 (.step 66 (.step 19 (.sum 12 2 0x866826) (.step 19 (.sum 15 7 0x10210434085c10b0914121a1026) (.step 19 (.step 18 (.sum 32 12 0x9acc706e00001c624d663c4ca17b54340000342e4a0e982a2c70602658de80240ecfec22212e54123103340e77a48408) (.step 56 (.sum 13 6 0x20e086842e2162055024) (.sum 33 12 0x58de80385c36201b8000068c40ecfe85c0767f42b2e1b11132c12ce868000034302c707813109729048c40cc81cef490408))) (.step 19 (.step 18 (.sum 12 3 0x82a826824) (.sum 13 6 0x10d085c42c40aa04d024)) (.step 19 (.sum 34 13 0x16383008488a6801b8000034620ed0121703b4048562c7061141114d044c9ace2d0d00000642e42a770098425ca412188199038ef490408) (.sum 13 4 0x8423141868826)))))) (.step 41 (.sum 15 11 0x10211037086820c8217042d085620a49138a26142e) (.sum 34 14 0xb1bd002100d5e806e2d2824190000034621283a61684a0e98581283a6149637a044e01abd11300000642e1097290486206640e3bd2410210a9dc400))) (.step 41 (.sum 34 13 0x176a5006ebda6e01981328506400000d1883b40485c0767b016058ddf8542c6fae148bb52844a1638490b8767f842c425ca1033e5e48408) (.sum 34 13 0x1b1e5806ebda6e019830c8906400000d1880ecfe85c0ecfc016067ae1852363cb11280000642e0ecfc10b10972840cf9792102058e0c400))) (.step 55 (.step 66 (.step 19 (.sum 12 2 0x866826) (.step 19 (.sum 15 7 0x102112281c34304c508860c1404) (.step 19 (.step 18 (.sum 32 12 0x9acc706e00001c624d663c4ca17b54340000342e4a0e982a2c70602658de80240ecfec22212e54123103340e77a48408) (.step 56 (.step 57 (.sum 13 4 0x83930e1868826) (.step 64 (.sum 15 7 0x622a04024503868508860c1404) (.sum 14 8 0x820107221c18645138c3620a8824))) (.sum 33 12 0x58de80385c36201b8000068c40ecfe85c0767f42b2e1b11132c12ce868000034302c707813109729048c40cc81cef490408))) (.step 19 (.step 20 (.sum 12 2 0x866828) (.step 20 (.sum 12 2 0x828826) (.sum 13 6 0x11148648144099831404))) (.step 19 (.sum 34 13 0x16383008488a6801b8000034620ed0121703b4048562c7061141114d044c9ace2d0d00000642e42a770098425ca412188199038ef490408) (.sum 13 4 0x8423141868826)))))) (.step 41 (.sum 15 11 0x10211037086820c8217042d085620a49138a26142e) (.sum 34 13 0x2c6f400840357a01b8b4a0906400000d1884a0e98581283a6149637a044e01abd11300000642e1097290486206640e3bd2410210a9dc400))) (.step 41 (.sum 33 14 0xd24500dcc1a100660d10f832000005188315c10b018af88540c5884290d24511280003485c0001842c1d9ec2110767b1060b0f7081911640408) (.sum 33 13 0x6922806e60cfc0330688ac190000028c418af88580c57c4290d24511280000485c3b3f04220ecfc20c161ee103222c508100000c400))))))) (.step 20 (.sum 12 2 0x866828) (.step 20 (.step 55 (.sum 33 12 0x2c7078455c36201b8000068c40ecfe85c0767f42b2e1b11132c12ce8680000343058de8014109729048c40cc81cef490408) (.sum 33 12 0xc582c450199181b9e5fd20cc0000146201991a250bfafb0d000002860315f102804effa11013bff060b0f7081942c19408)) (.step 18 (.sum 31 11 0x3b40a2293c66c3300000c62380e1868000030c079c98141d9f802409dff84425d970680cc8e094f6e5c08) (.step 54 (.sum 33 13 0x1da0508a1d9f80363f37a0198000028c40199185c00cc8c2b0e03850d000002860349140280356e2110ecfc1078b0f708194ca18408) (.step 55 (.sum 14 7 0x206e2170856513143440a1024) (.step 44 (.sum 32 14 0x2c70908a0997506e1d9f606c71db406600001c623b3ec05c1d9f90580000305404cbac4a4f497434467f782867adc824212e541ae97fc408) (.step 41 (.sum 32 13 0xd08a3ce4c06e3b3f006c6206606600001462228f785c18af885453ee88521e72644a199bb4341d9f9430161ee412b1c96408) (.sum 33 13 0xd08a349140373067e0198344560c8000014620c57c42c062be214869228894000014301d9f82110767e1060b0f7081911628408)))))))))) (.step 62 (.step 41 (.step 57 (.step 59 (.step 55 (.step 19 (.sum 32 14 0x9921a06e000034624a0e9854941d30524c90d44ce5e8dc344a0efc2e0004842cef49002667ae6c224a0a1c1e0ed22c18425ca412a7e7f40e) (.step 19 (.sum 14 7 0x2076217085230b98263088c1e) (.step 19 (.sum 13 4 0x83930e1868826) (.step 19 (.sum 15 9 0x407210b4814921c2434485c8099a111c1c) (.step 19 (.sum 16 11 0x4072806e285c185a2056444c24386434242e0c2c2826) (.sum 12 2 0x876826)))))) (.sum 34 15 0x1b49e1076a9e6c81c86922806e00000518818af88540c57c41483491444a54f3650e0d8db2434062beb0b818af8c2c3f37a10887e6f4418161ee10304fc30408)) (.sum 15 10 0x103e407610b8416842b0852289850d0a171400)) (.step 44 (.step 51 (.sum 32 14 0x3666407cb1c24072ef490066000034620ecfb85c58de80584a0ec8544a0e68521b33244c58e124366a7c3434425ca41258de2410768aa40e) (.step 52 (.step 77 (.step 63 (.sum 15 5 0x89a80fc518042a0c2c) (.sum 16 9 0x807e207228681064245e085a1436240e6404)) (.sum 31 13 0x1da0609a000028c43810e170bf1d02c09df68544eff50a4e03850d05bbe21105bbe41c2c3dc824bf20104006912074fc30408)) (.sum 31 13 0x3b40c0723b3ec0d01abb81980000a3104efe85c3b3f00b062be6150c57bc291da0643634db6868587b9048f3942075671e408))) (.step 53 (.step 51 (.sum 31 15 0xe68601f1da060393b3f406a9f8600cc00005188c57d42c18af8854315ed0a473431130ed0321b373e7434767e4844ecfc9078b0f72093b43240e) (.step 52 (.step 77 (.step 63 (.sum 15 5 0x89a80fc518042a0c2c) (.sum 16 9 0x807e207228681064245e085a1436240e6404)) (.sum 31 13 0x1da0609a06b000d0000051882782c2e18af28546c9ed0a4e03850d0ecfc2111d9f841e2c3dc8240d631040f38d2074fc30408)) (.sum 32 14 0x1da060724efe706a18af6868733eb86600000c6218af8858000010540ed034360d36dc34364efc22364efc1e01993c1225d8e40c9b203c08))) (.step 61 (.sum 13 5 0x107cc3d3131868c0e) (.step 65 (.sum 13 3 0x42090d4c40) (.sum 31 14 0x3b3f004106af407a000340e400005189147bc2e18af8854a7dd10a4ecfc10f80006a1b380d44343b3f2860587b9048f3932074fc30408)))))) (.step 18 (.step 44 (.step 51 (.sum 31 14 0x3a71003e4fc30066000028c49dfea1684efb42c1da040564eff50a4e9c4113393f8a1a1da0642eecff0049d9fe1088b0f72093b43240e) (.sum 32 13 0x620660660000146227e8b85a097658581e72605627e8b852380e143400d224301cce442e7823c0247823c422161ee412b1c96408)) (.step 51 (.sum 31 14 0x3a71003e4fc30066000028c4768101684efb42c1da040564eff50a4e9c4113393f8a1a1da0642eecff0049d9fe1088b0f72093b43240e) (.sum 32 13 0x62066066000014621e72605a097658581e72605627e8b852380e143400d224301cce442e7823c0247823c422161ee412b1c96408))) (.step 57 (.step 59 (.step 55 (.step 19 (.sum 32 14 0x9921a06e000034624a0e9856941d30524c90d44ce5e8dc344a0efc2e0004842cef49002667ae6c224a0a1c1e0ed22c18425ca412a7e7f40e) (.step 19 (.sum 14 6 0x81d886460994223061404) (.step 19 (.sum 13 4 0x83930e1868826) (.step 19 (.sum 14 11 0x1072215905230e0c3430b90263088c1e503b404) (.step 19 (.sum 16 11 0x4072806e285c185a2056444c24386434242e0c2c2826) (.sum 12 2 0x876826)))))) (.sum 34 15 0x1b49e1076a9e6c81c86922806e00000518818af88560c57c41483491444a54f3650e0d8db2434062beb0b818af8c2c3f37a10887e6f4418161ee10304fc30408)) (.sum 15 10 0x103e407610b8416882b0852289850d0a171400)) (.step 44 (.step 51 (.sum 32 14 0x3666407cb1c24072ef490066000034620ecfb85c58de8058000060544a0e68521b33244c58e124366a7c3434425ca41258de2410768aa40e) (.step 52 (.step 69 (.step 63 (.sum 16 8 0x108a807e08682460105c085a1052242c) (.sum 16 9 0x807e207228681064245e085a1436240e6404)) (.sum 31 13 0x1da0608a000028c420d04168c57cc2c00002054315ef0a4e03850d0d23fa110d23fc1c2c3dc8240d5dd040f3942074fc30408)) (.sum 31 13 0x3b40c0723b3ec0d01abb81980000a3104efe85c3b3f00b000008150c57bc291da0643634db6868587b9048f3942075671e408))) (.step 53 (.step 51 (.sum 31 15 0xe68601f1da060393b3f406a9f8600cc00005188c57d42c00002054315ed0a473431130ed0321b373e7434767e4844ecfc9078b0f72093b43240e) (.step 52 (.step 77 (.step 63 (.sum 15 5 0x89a80fc518042a0c2c) (.sum 16 9 0x807e207228681064245e085a1436240e6404)) (.sum 32 13 0x58e1209a06af4068000034621229c85c58e0c056a646f852a82a34340d63042c522d0422522d041e425ca4126206640eef490408)) (.sum 32 14 0x1da060724efe706a18af6868733eb86600000c6218af8858000010540ed034360d36dc34364efc22364efc1e01993c1225d8e40c9b203c08))) (.step 61 (.sum 13 5 0x107cc3d3131868c0e) (.step 20 (.sum 31 13 0x5672407a000340e4ecfc01a80000a31228f785c767e00ad4fba21480006a1b380d44343b3f28613f0c00a0b0f72091e72640e) (.step 20 (.step 68 (.sum 14 6 0x822086a217085a50f0828) (.step 55 (.sum 32 14 0x768140886206607ab01a806e000014622290485c3b40a05618b05852580d444c3b40a43a901b54341da064303b3f0028161ee4124fc30408) (.sum 32 14 0xfcde807a0001a0726922806e3b3f006a00001462228f785c3b3f005653ee88523491444a0000d436037c04341d9f9430587b840c4fc30408))) (.sum 32 14 0xfcde807a0001a0723b3f006a000014623cd8185c3b3f005639a5e8520000d436380d44341d9f94303491402834914024587b840c4fc30408))))))))) (.step 41 (.step 44 (.sum 33 14 0x25a5900f8474d306400001a3103b3ee170767e40b067ae285433d6e42925a591128767d8858b1c244202c70920c109729049de9208107450e402) (.sum 31 14 0x1e72603e04049064000028c4368061606d00c2a0da018523ce4c894000090b92901211000184202c3dc834768110627e1820410a70402)) (.step 10 (.step 44 (.sum 33 14 0x363cb80f889a9d06400001a3103b3ee170767e40b00000605433d6e429363cb9128767d8858b1c244202c70920c425ca0051de9208113b66c402) (.sum 31 13 0x6922807c3446e0c800005188c57c42c18af885269228894000090b9d9f8211000184203b40883161ee00527e1820469228402)) (.step 44 (.sum 34 13 0xaaef807c00001d1888a40a85c33d720160cf61c056451f661485577c44a4cbaad0d0cf62a42e67af900504b1f44124fb8e10322e550408) (.sum 31 14 0x1e70c03e04023064000028c4367d2160000d02b0da0e8523ce18894000390c12901211161ee41a3b3f0830000680527e1820410a3a402)))))) (.step 61 (.step 44 (.step 59 (.step 18 (.sum 31 13 0x5230407a768180ec000051889e00c2e00002058000040a8e03850d18af7812315ef41a278038200cc9d03b68022054fc30408) (.sum 31 13 0x41c7987a3b40c0ec00003188b1be42e00001058000020a8701c30d0c57bc1218af7c1a2c6f98200664f039b40120527e18408)) (.step 41 (.sum 32 13 0x8c9ce07af04780763f4390640000146227e8b85a097658580976585427e8b8521e72842eeea344207751a418161ee4124fc30408) (.sum 32 13 0xab0f407a767e007620d130640000146218af885a18af885818af88520000242eb1be842058df4418161ee4121e72640e4fc30408))) (.step 59 (.step 18 (.sum 31 13 0x5230407a768180ec000051889e01c2e00002058000040a8e03850d18af7812315ef41a278038200cc9d03b68022054fc30408) (.sum 31 13 0x41c7987a3b40c0ec00003188b1bec2e00001058000020a8701c30d0c57bc1218af7c1a2c6f98200664f039b40120527e18408)) (.step 41 (.sum 32 13 0x8c9ce07af04780763f439064000014621e72605a097658580976585427e8b8521e72842eeea344207751a418161ee4124fc30408) (.sum 32 12 0xab0f407a767e007620d130640000146218af885818af88520000242eb1be842058df4418161ee4121e72640e4fc30408)))) (.step 41 (.step 72 (.step 19 (.sum 33 13 0xa942b87a00001e31062b82170c57ac0a8acccb8525347da1a1283f30b8c57ac859172a80261da18a110768630609ad82824833e5c0e) (.step 19 (.sum 14 9 0x1090619105a414942ea09b4227063404) (.step 19 (.step 56 (.step 21 (.sum 12 2 0x87a82a) (.step 21 (.sum 31 12 0x4250f0f44000e1c000006311da0505a3b40a0a4701c30d07681a1868e0582abba1d8442c3dd0680cc8e0727e18408) (.step 18 (.sum 12 3 0x87082a824) (.step 57 (.sum 13 4 0x83930e1868826) (.step 63 (.sum 32 14 0xed03007e000014623b40c46013c0185c2ba350542ba33052380e143425e7742c05bbe02a05bbe41e161ee412235d6c100919340e4fc30408) (.sum 15 11 0x101f8839287010c8517882e0c365054a090a073404)))))) (.sum 32 12 0xdc9e207a315f10700000146204efe85c00002054380e14340000242c1da060260332741204efac104bb1c40c4fc30408)) (.step 19 (.step 18 (.sum 33 12 0x12311da050168ed0280a4701c24341da06218184a5609b8953b0497743a42226b31e0d0199190390943c8149f860408) (.sum 15 10 0x42e085410a430b0c1310242834503a2057404)) (.step 19 (.step 78 (.sum 13 3 0x4271890826) (.sum 13 3 0x4271120c46)) (.sum 14 6 0x224085a2148c2ec099400)))))) (.sum 33 12 0x315eb048775f521e8000058c418b0485a0c58242916b0b50d03161385c62c0b42218b02e0c01ff5f0497a7dc818c7678408)) (.step 43 (.step 44 (.step 51 (.sum 31 13 0x1b33407a9f8600cc00005188c57c42d18af8858315f10a469ba50d000012173b3f04223b3f0830587b9048f3932070000c400) (.step 55 (.step 70 (.sum 13 4 0x84630e1868c00) (.step 59 (.step 19 (.sum 12 2 0x866826) (.step 19 (.sum 15 5 0x407610b88098a110c1c) (.step 19 (.step 56 (.step 57 (.sum 13 4 0x83930e1868826) (.step 63 (.sum 32 14 0xed03007e000014623b40c4600848585c0a4878580000205427169852380e143405dec42c16ef842216ef841e161ee412310334104fc30408) (.sum 17 11 0x201f840e4507008320917810b428581429050d8e81d5404))) (.sum 31 13 0x5826d07a62be60e0976581b80000a3104efe85c000040ac000081509765a264afac4343b40c04c587b9048277e6084fc30408)) (.step 19 (.sum 15 8 0x10b441608292026284430712076404) (.step 19 (.step 57 (.step 54 (.step 65 (.sum 15 10 0x1041406e10b44159226144048684098a110c1c) (.sum 13 3 0x42090d8c3e)) (.sum 31 13 0x58ded076767ce0e462be61b0000063118afa85c000020a862be2148ecf9e1c39a6443465f0981cb0f710313f0c2041a799c04)) (.sum 31 14 0x2c13683d3b40c0724bb2c0dc00005188277f42e00002056000040a84bb2d130ed0321b2d5a643462be604c587b9048277e6084fc30408)) (.sum 12 2 0x876826)))))) (.sum 34 14 0x854ee0231637a00760357a01b85bc4506400000d1884a0e985a1283a61604a0e985201abd11310a9dc4360000190b8425ca412188199038ef490408))) (.sum 34 13 0x2f69b807a6c79601b830c8906400000d1880ecfe85c0b1bc616067ae1852363cb11280000642e0ecfc10b10972840c3bd24102058e0c400))) (.step 19 (.sum 31 12 0x366680f400005188c57c42c18af885234dd2868000090ba7e180133b3f04223b3f0830587b9048f3932070000c400) (.step 19 (.step 70 (.sum 13 4 0x84630e1868c00) (.sum 13 4 0x846219186c826)) (.step 19 (.step 56 (.step 57 (.sum 13 4 0x83930e1868826) (.step 63 (.sum 32 14 0xed03007e000014623b40c4601290d05c0a4878580000205427169852380e143405dec42c16ef842216ef841e161ee412310334104fc30408) (.sum 17 11 0x201f840e4507008320917840b828581429050d8e81d5404))) (.sum 32 12 0xdc9fa07a315f30700000146204efe85c0000205600002054380e14341da060260332341204efcc104bb2c40c4fc30408)) (.step 19 (.sum 15 8 0x10b841608292026284430712076404) (.step 19 (.step 55 (.step 70 (.sum 13 4 0x84630e1868c00) (.step 59 (.step 57 (.step 54 (.step 65 (.sum 15 10 0x1041406e10b44159226144048684098a110c1c) (.sum 13 3 0x42090d8c3e)) (.sum 31 13 0x58ded076767ce0e462be61b0000063118afa85c000020a862be2148ecf9e1c39a64434161ee8249fa370393f0c20446b75c04)) (.sum 31 14 0x2c13683d3b40c0724bb2c0dc00005188277f42e00002056000040a84bb2d130ed0321b2d5a643462be604c587b9048277e6084fc30408)) (.sum 34 13 0x2153b808c58de801d80d5e806e16f114190000034621283a61604a0e985201abd11310a9dc4360000190b8425ca412188199038ef490408))) (.sum 34 13 0x2f69b807a6c79601b830c8906400000d1883b3f005c0b1bc616067ae1852363cb11280000642e0ecfc10b10972840c3bd24102058e0c400)) (.step 55 (.step 70 (.sum 13 4 0x84630e1868c00) (.sum 34 13 0x2153b808c0357a01b85bc4506400000d1884a0e98581283a614806af444c42a7710d80000642e58de80098425ca412188199038ef490408)) (.sum 32 12 0xfcde807a6922806e0000146218af885818af88523491444a037cd4340000242e767e0026587b840c4fc3040858df4400)))))))) (.step 20 (.sum 33 13 0xa942b87a00001e31062b82170941eb0acacccb8525347da1a1283f30b8c57ac859172a80281da18a110768630609ad82824833e5c0e) (.step 20 (.step 19 (.sum 33 13 0xa942b87a00001e31062b82170941eb0acacccb8525347da1a1283f30b8c57ac859172a80261da18a110768630609ad82824833e5c0e) (.step 19 (.sum 31 13 0x2441087a16f080c800003188c57c42d18af8856315f10a462be70b98af58134efe94224efe9830066470492ecb20627e18408) (.step 19 (.step 56 (.step 57 (.sum 13 4 0x83930e1868826) (.step 69 (.step 63 (.sum 17 9 0x208a803f081c088c0085a1029090b068441c1c) (.step 21 (.sum 12 2 0x87a82a) (.step 21 (.sum 14 8 0x222907041690564148c30c0ab422) (.step 18 (.sum 12 3 0x87082a824) (.sum 15 11 0x101f8839287010c8517882e0c365054a090a073404))))) (.sum 32 12 0x1da0608aa162407a0000146204efe85c0000205404efa852380e143404efcc2c2c6f68280d11c4122434840c4fc30408))) (.sum 32 12 0xdc9e207a315f10700000146204efe85c00002054380e14340000242c1da060260332741204efac104bb1c40c4fc30408)) (.step 19 (.sum 12 2 0x828826) (.step 19 (.step 52 (.step 72 (.step 78 (.sum 13 3 0x4271890826) (.sum 13 3 0x4271120c46)) (.sum 32 13 0x315f1090ab3cb07a18b0b8680000146218b0785a000020541a6db4340000242c3b40c4221da06418033274124bb1c40c4fc30408)) (.step 57 (.sum 31 13 0x733f987a277da0e49dfd21a000006310ecfc05c315f10ac62be21484efb61c25e67434315f385c066470492ecb20627e18408) (.sum 32 13 0xe67d707a3b40c07204efa8680000146204efe85c000020541da064361a6db4340000242c315f1026033274124bb1c40c4fc30408))) (.sum 32 12 0x733f987a00000c6218af885a18af885618af88521c070c3418af9c2e9dfd202601991c1225d9640c27e18408451f2c00)))))) (.step 52 (.step 55 (.step 72 (.step 78 (.sum 14 5 0x209c21a144840a0c1c) (.sum 13 3 0x4271120c46)) (.sum 31 14 0x18af884826c5a07a4bb1c0dc62c2e1a00000a3118b0785a000040a84bb1d1316ad121a0000242c7681884476819060b0f72094fc30408)) (.sum 32 14 0xc19dc07acbe1206e4a0fc8684b82e0640000146218b0785a00002054315f105265f0944a315f342c3b40c4221da06418587b840c4fc30408)) (.step 18 (.sum 31 13 0x733f987a000018c43b408168768102b0ed02052380e18683b40d0b84efb4143b3fc02462c0b844066470492ecb20627e18408) (.sum 31 13 0x733f987a3b3fc0d000003188767e02e0ed020561da040a4701c30d07681a1709df682813bed048066470492ecb20627e18408))))))))))))
  h (by decide +kernel)
private theorem zLc {a q o k p v r i l j w c:ℤ}
    (site:zc3 a k p v r i l j) (strong:wz4 a k v r q i l)
    (hq:0<=q) (ho:0<=o) (size:a<=2*o+2) (qo:q%2=0) (oo:o%2=0)
    (u1:min (o+2*r) (q+2*(p-k))<=v-k) (u2:min (v-k) (q+2*(p-k))<=o+2*r)
    (u3:min (v-k) (o+2*r)<=q+2*(p-k))
    (v1:min k (2*a+4*r)<=q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)<=k)
    (v3:min (q+(v-k)) k<=2*a+4*r)
    (credit:j=0\/j=1/\4-3*l<=k/\4-3*l<=p/\4<=v+max 0 (-(a+2*r)))
    (ck:2*c=k) (cs:(c+r)%2=0) (eq:2*w=r+k-p) (de:w%2=0):
    0<=161795*a-229601*(a%2)+2*o+202225*v+13091*p+80894*r-326704*i+1000032*l-362424*j:=by
 unfold zc3 at site
 unfold wz4 at strong
 dsimp only at site strong
 obtain ⟨a0,pl,kl,ek,ev,ll,ii,il,jj,lj,pj,ch,fj,v0,reg,fr,kr,ap,rp⟩:=site
 obtain ⟨⟨_,fq⟩,_,fl⟩:=strong
 by_contra! bad
 have f0:0 <= a:=by clear*-a0;omega
 have f1:0 <= l:=by clear*-ll;omega
 have f2:0 <= (1)+(-l):=by clear*-ll;omega
 have f3:0 <= i:=by clear*-ii;omega
 have f4:0 <= (-i)+l:=by clear*-il;omega
 have f5:0 <= j:=by clear*-jj;omega
 have f6:0 <= (1)+(-l)+(-j):=by clear*-ll jj lj;omega
 have f7:0 <= p+(3)*l:=by clear*-pl;omega
 have f8:0 <= k+(2)*l:=by clear*-kl;omega
 have f9:0 <= p+(3)*l+(-4)*j:=by clear*-pj;omega
 have f10:(0 <= (-j)\/0 <= (-4)+k+(3)*l):=by clear*-credit;omega
 have f11:0 <= a+(2)*v+(-i)+(8)*l+(-8)*j:=by clear*-ch;omega
 have f12:0 <= a+(2)*l+(-(a%2))+(-2)*(max 0 (-(a+2*r))):=by clear*-fj;omega
 have f13:0 <= v+(4)*l+(-4)*j+(max 0 (-(a+2*r))):=by clear*-v0;omega
 have f14:0 <= (4)+k+(-2)*(max 0 (-(a+2*r))):=by clear*-kr;omega
 have f15:0 <= (1)+q+(-(max 0 (-(a+2*r)))):=by clear*-fq;omega
 have f16:0 <= (max 0 (-(a+2*r))):=by clear * -;omega
 have f17:0 <= a+(2)*r+(max 0 (-(a+2*r))):=by clear * -;omega
 have f18:(0 <= (-(max 0 (-(a+2*r))))\/0 <= (-a)+(-2)*r+(-(max 0 (-(a+2*r))))):=by clear * -;omega
 have f19:(0 <= (-i)\/(0 <= (-a)\/(0 <= (-2)+a\/(0 <= (-5)+(-v)\/(0 <= (3)+v\/0 <= r))))):=by clear*-reg ii;omega
 have f20:(0 <= (-i)\/(0 <= (4)+v\/0 <= (2)+v+(max 0 (-(a+2*r))))):=by clear*-fr ii;omega
 have f21:(0 <= (-l)\/(0 <= (-(max 0 (-(a+2*r))))\/0 <= (3)+v+(max 0 (-(a+2*r))))):=by clear*-fl ll;omega
 have f22:0 <= q:=by clear*-hq;omega
 have f23:0 <= o:=by clear*-ho;omega
 have f24:0 <= (2)+(-a)+(2)*o:=by clear*-size;omega
 have f25:0 <= (a%2):=by clear * -;omega
 have f26:0 <= (1)+(-(a%2)):=by clear * -;omega
 have f27:0 <= a+(-(a%2))+(-2)*(a/2):=by clear * -;omega
 have f28:0 <= (-a)+(a%2)+(2)*(a/2):=by clear * -;omega
 have f29:0 <= k+(-2)*c:=by clear*-ck;omega
 have f30:0 <= (-k)+(2)*c:=by clear*-ck;omega
 have f31:0 <= q+(-2)*(q/2):=by clear*-qo;omega
 have f32:0 <= (-q)+(2)*(q/2):=by clear*-qo;omega
 have f33:0 <= o+(-2)*(o/2):=by clear*-oo;omega
 have f34:0 <= (-o)+(2)*(o/2):=by clear*-oo;omega
 have f35:0 <= v+(-2)*(v/2):=by clear*-ev;omega
 have f36:0 <= (-v)+(2)*(v/2):=by clear*-ev;omega
 have f37:0 <= p+(-(a%2))+(-2)*(p/2):=by clear*-ap;omega
 have f38:0 <= (-p)+(a%2)+(2)*(p/2):=by clear*-ap;omega
 have f39:0 <= r+(-(a%2))+(-2)*(r/2):=by clear*-ap rp;omega
 have f40:0 <= (-r)+(a%2)+(2)*(r/2):=by clear*-ap rp;omega
 have f41:(0 <= (-o)+(-k)+v+(-2)*r\/0 <= (-q)+k+(-2)*p+v):=by clear*-u1;omega
 have f42:(0 <= o+k+(-v)+(2)*r\/0 <= (-q)+o+(2)*k+(-2)*p+(2)*r):=by clear*-u2;omega
 have f43:(0 <= q+(-k)+(2)*p+(-v)\/0 <= q+(-o)+(-2)*k+(2)*p+(-2)*r):=by clear*-u3;omega
 have f44:(0 <= q+(-2)*k+v\/0 <= (-2)*a+q+(-k)+v+(-4)*r):=by clear*-v1;omega
 have f45:(0 <= (-q)+(2)*k+(-v)\/0 <= (-2)*a+k+(-4)*r):=by clear*-v2;omega
 have f46:(0 <= (2)*a+(-q)+k+(-v)+(4)*r\/0 <= (2)*a+(-k)+(4)*r):=by clear*-v3;omega
 have f47:0 <= k+(-p)+r+(-4)*((r+k-p)/4):=by clear*-eq de;omega
 have f48:0 <= (-k)+p+(-r)+(4)*((r+k-p)/4):=by clear*-eq de;omega
 have f49:0 <= (-1)+(-161795)*a+(-2)*o+(-13091)*p+(-202225)*v+(-80894)*r+(326704)*i+(-1000032)*l+(362424)*j+(229601)*(a%2):=by clear*-bad;omega
 have f50:(0 <= (-(a%2))\/0 <= (-1)+(a%2)):=by clear * -;omega
 have f51:(0 <= (-i)\/0 <= (-1)+i):=by clear * -;omega
 have f52:(0 <= (-2)+(-k)\/0 <= (1)+k):=by clear * -;omega
 have f53:(0 <= (-q)\/0 <= (-1)+q):=by clear * -;omega
 have f54:(0 <= (1)+(-q)\/0 <= (-2)+q):=by clear * -;omega
 have f55:(0 <= (-2)+(-(p/2))\/0 <= (1)+(p/2)):=by clear * -;omega
 have f56:(0 <= (-4)+(-v)\/0 <= (3)+v):=by clear * -;omega
 have f57:(0 <= (-(a/2))\/0 <= (-1)+(a/2)):=by clear * -;omega
 have f58:(0 <= (-3)+(-p)\/0 <= (2)+p):=by clear * -;omega
 have f59:(0 <= (-1)+(-r)\/0 <= r):=by clear * -;omega
 have f60:(0 <= (-1)+(-k)\/0 <= k):=by clear * -;omega
 have f61:(0 <= (-l)\/0 <= (-1)+l):=by clear * -;omega
 have f62:(0 <= (-1)+(-(p/2))\/0 <= (p/2)):=by clear * -;omega
 have f63:(0 <= (-1)+(-((r+k-p)/4))\/0 <= ((r+k-p)/4)):=by clear * -;omega
 have f64:(0 <= (-2)+(-(r/2))\/0 <= (1)+(r/2)):=by clear * -;omega
 have f65:(0 <= (-(q/2))\/0 <= (-1)+(q/2)):=by clear * -;omega
 have f66:(0 <= (-1)+(-(r/2))\/0 <= (r/2)):=by clear * -;omega
 have f67:(0 <= (-2)+(-r)\/0 <= (1)+r):=by clear * -;omega
 have f68:(0 <= (-1)+(-c)\/0 <= c):=by clear * -;omega
 have f69:(0 <= (3)+(-a)\/0 <= (-4)+a):=by clear * -;omega
 have f70:(0 <= (-1)+(-(a/2))\/0 <= (a/2)):=by clear * -;omega
 have f71:(0 <= (-((r+k-p)/4))\/0 <= (-1)+((r+k-p)/4)):=by clear * -;omega
 have f72:(0 <= (-3)+(-v)\/0 <= (2)+v):=by clear * -;omega
 have f73:(0 <= (-(o/2))\/0 <= (-1)+(o/2)):=by clear * -;omega
 have f74:(0 <= (2)+(-r)\/0 <= (-3)+r):=by clear * -;omega
 have f75:(0 <= (-c)\/0 <= (-1)+c):=by clear * -;omega
 have f76:(0 <= (-o)\/0 <= (-1)+o):=by clear * -;omega
 have f77:(0 <= (2)+(-o)\/0 <= (-3)+o):=by clear * -;omega
 have f78:(0 <= (-2)+(-(v/2))\/0 <= (1)+(v/2)):=by clear * -;omega
 exact cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf a) (.leaf l)) (.branch 3 (.leaf i) (.branch 4 (.leaf j) (.leaf p)))) (.branch 7 (.branch 6 (.leaf k) (.leaf v)) (.branch 8 (.leaf (a%2)) (.branch 9 (.leaf (max 0 (-(a+2*r)))) (.leaf q))))) (.branch 15 (.branch 12 (.branch 11 (.leaf r) (.leaf o)) (.branch 13 (.leaf (a/2)) (.branch 14 (.leaf c) (.leaf (q/2))))) (.branch 17 (.branch 16 (.leaf (o/2)) (.leaf (v/2))) (.branch 18 (.leaf (p/2)) (.branch 19 (.leaf (r/2)) (.leaf ((r+k-p)/4))))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,f10⟩,⟨f11,⟨f12,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18⟩⟩⟩⟩⟩,⟨⟨⟨⟨f19,f20⟩,⟨f21,⟨f22,f23⟩⟩⟩,⟨⟨f24,f25⟩,⟨f26,⟨f27,f28⟩⟩⟩⟩,⟨⟨⟨f29,f30⟩,⟨f31,⟨f32,f33⟩⟩⟩,⟨⟨f34,f35⟩,⟨f36,⟨f37,f38⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f39,f40⟩,⟨f41,⟨f42,f43⟩⟩⟩,⟨⟨f44,f45⟩,⟨f46,⟨f47,f48⟩⟩⟩⟩,⟨⟨⟨f49,f50⟩,⟨f51,⟨f52,f53⟩⟩⟩,⟨⟨f54,f55⟩,⟨f56,⟨f57,f58⟩⟩⟩⟩⟩,⟨⟨⟨⟨f59,f60⟩,⟨f61,⟨f62,f63⟩⟩⟩,⟨⟨f64,f65⟩,⟨f66,⟨f67,f68⟩⟩⟩⟩,⟨⟨⟨f69,f70⟩,⟨f71,⟨f72,f73⟩⟩⟩,⟨⟨f74,f75⟩,⟨f76,⟨f77,f78⟩⟩⟩⟩⟩⟩⟩
end SquareF
theorem xby {g D c:E} (cs:c^2=d.k) (ds:D^2=d.Q*d.o)
    (qd:rationalDerivative d.Q=0) (gl:g^2=d.lam)
    (link:rationalDerivative (c*d.R)=rationalDerivative D*d.R^2+
      g*d.R^2*rationalDerivative (d.a*d.R))
    (bridge:rationalDerivative (d.a*d.P)*d.R=rationalDerivative (d.a*d.R)*d.P)
    (dn:rationalDerivative (d.a*d.P)≠0)
    {x:L} {i l j:ℤ} (s:d.Site x i l)
    (credit:j=0\/j=1/\4-3*l<=atX x d.k/\4-3*l<=atX x d.P/\
     4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
    (lj:l=0\/j=0)
    (hi:wz4 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) i l):
    -5*atX x d.V-28*l+4*i+20*j<=2*atX x (rationalDerivative (d.a*d.P)):=by
 have lo:=s.lo;have il:=s.sub;have one:=s.one;have p:=s.ht;have ha:=s.ha
 have hv:=s.hv;have vv:=s.ev;have v0:=s.v0;have fj:=s.fj
 have base:=ugV x (wg3 (mul_ne_zero d.an d.pn)) (by rw[uh8];exact wg3 dn)
 rw[uh8,map_mul,ord_mul x (wg3 d.an) (wg3 d.pn)] at base
 let m:=4*j-4*l-atX x d.V
 by_cases mp:0<m
 swap
 ·unfold m at mp
  clear*-mp lj lo il one p ha hv vv base credit
  unfold atX at *
  rcases credit with z|⟨z,_,pt,_⟩<;>omega
 let r:=atX x d.R
 let f:=max 0 (-(atX x d.a+2*r))
 obtain ⟨⟨hk,hq⟩,ii,li⟩:=hi
 have strong:m+l+i<=f:=by
  unfold m at *
  unfold f r
  clear*-mp credit lj lo il v0 one ii li
  rcases credit with z|⟨z,_,_,hh⟩<;>omega
 have even:m%2=0:=by unfold m;omega
 have aa:2*m+2*i<=atX x d.a:=by unfold f at strong;unfold r at strong;clear*-fj strong;omega
 have rr:2*r<= -3*m-3*i-l:=by
  unfold f at strong
  clear*-aa lo one strong mp
  omega
 have cN:c≠0:=by intro z;apply d.kn;rw[<-cs,z,zero_pow (by decide)]
 have dN:D≠0:=by intro z;apply mul_ne_zero d.qn d.onz;rw[<-ds,z,zero_pow (by decide)]
 have gN:g≠0:=by intro z;apply d.ln;rw[<-gl,z,zero_pow (by decide)]
 have qr:=wgE x d.qn qd
 have oe:=wgE x d.onz d.od
 have qo:m<=atX x d.Q/\m<=atX x d.o:=by
  have keep:=s.keep71
  unfold f r at strong
  change atX x d.Q%2=0 at qr
  change atX x d.o%2=0 at oe
  clear*-aa keep hq strong qr oe lo one even
  omega
 have dh:m<=ord x (ext D):=by
  have h:=congrArg (fun y=>ord x (ext y)) ds
  rw[map_pow,map_mul,ord_pow x (wg3 dN),ord_mul x (wg3 d.qn) (wg3 d.onz)] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold atX at qo
  omega
 have ch: -1<=ord x (ext c):=by
  have h:=congrArg (fun y=>ord x (ext y)) cs
  rw[map_pow,ord_pow x (wg3 cN)] at h
  norm_num only [Nat.cast_ofNat] at h
  have lb:=s.hk
  unfold atX at lb
  omega
 have gn:ord x (ext g)=0:=by
  have h:=congrArg (fun y=>ord x (ext y)) gl
  rw[map_pow,ord_pow x (wg3 gN),d.lo] at h
  omega
 have rN:rationalDerivative (d.a*d.R)≠0:=by
  intro z;apply mul_ne_zero dn d.rn;rw[bridge,z,zero_mul]
 have id:g*d.R^2*rationalDerivative (d.a*d.R)=rationalDerivative (c*d.R)+rationalDerivative D*d.R^2:=by
  rw[link,add_comm (rationalDerivative D*d.R^2),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have lhs:=wg3 (mul_ne_zero (mul_ne_zero gN (pow_ne_zero 2 d.rn)) rN)
 have res:m+2*r<=ord x (ext (g*d.R^2*rationalDerivative (d.a*d.R))):=by
  rw[id,map_add]
  rw[<-min_self (m+2*r)]
  apply uhn x (by rw[<-map_add,<-id];exact lhs)
  ·by_cases z:rationalDerivative (c*d.R)=0
   ·left;rw[z,map_zero]
   right
   have h:=ugV x (wg3 (mul_ne_zero cN d.rn)) (by rw[uh8];exact wg3 z)
   rw[uh8,map_mul,ord_mul x (wg3 cN) (wg3 d.rn)] at h
   clear*-ch h rr mp even one lo
   unfold r at *
   unfold atX at *
   omega
  ·by_cases z:rationalDerivative D=0
   ·left;rw[z,zero_mul,map_zero]
   right
   have h:=ugV x (wg3 dN) (by rw[uh8];exact wg3 z)
   rw[uh8] at h
   rw[map_mul,map_pow,ord_mul x (wg3 z) (pow_ne_zero _ (wg3 d.rn)),ord_pow x (wg3 d.rn)]
   norm_num only [Nat.cast_ofNat]
   unfold r at *
   unfold atX at *
   clear*-h dh even
   omega
 rw[map_mul,map_mul,map_pow,ord_mul x (mul_ne_zero (wg3 gN) (pow_ne_zero _ (wg3 d.rn))) (wg3 rN),
   ord_mul x (wg3 gN) (pow_ne_zero _ (wg3 d.rn)),ord_pow x (wg3 d.rn),gn] at res
 norm_num only [Nat.cast_ofNat] at res
 have h:=congrArg (fun y=>ord x (ext y)) bridge
 rw[map_mul,map_mul,ord_mul x (wg3 dn) (wg3 d.rn),ord_mul x (wg3 rN) (wg3 d.pn)] at h
 clear*-h res rr p il lo one
 unfold m r at *
 unfold atX at *
 omega
end Data
set_option maxRecDepth 4900
set_option maxHeartbeats 3200000
def zGE (a o k p v r l i j z T t ε:ℤ):Prop:=
 0<=2*(294*a-851*z+2*o+2*k+2360*v+2*p+2*r+10032*l-9014*j)+718*(k-2*r)\/
 0<=4*(a-z-k+2*p+4*l-2*j)+max (t+4*ε-a-2097156-4*T) 15\/
 0<=161795*a-229601*z+2*o+202225*v+13091*p+80894*r-326704*i+1000032*l-362424*j
theorem zTX (D:ubN) (x:L):ucY D x=0\/uk3 D x=0:=by
 by_cases l:x∈uxJ D
 ·right
  unfold uk3
  apply if_neg
  intro z
  obtain ⟨i,hi,ei⟩:=Finset.mem_map.mp l
  obtain ⟨j,hj,ej⟩:=Finset.mem_map.mp z
  have eq:=BinaryIRSProfile.domain.injective ((jK).injective (ei.trans ej.symm))
  have il:D.k i<2:=(Finset.mem_filter.mp hi).2
  have jj:D.k j=3:=(Finset.mem_filter.mp hj).2
  rw[eq] at il
  omega
 exact .inl (if_neg l)
namespace Data
variable (d:Data) (D:ubN)
 (sites:∀x:L,Site d x (uem D x) (ucY D x))
 (cap:∀i,D.k i<=3)
 (credits:∀x:L,uk3 D x=0\/uk3 D x=1/\
     4-3*ucY D x<=atX x d.k/\4-3*ucY D x<=atX x d.P/\
     4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
 (extra:∀x:L,wz4 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) (uem D x) (ucY D x))
 (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
 (fl:rationalDerivative (d.R*d.T)=0)
 {g:E} (gl:g^2=d.lam) (gd:rationalDerivative g=0)
include sites cap credits extra kd qd fl gl gd
set_option maxHeartbeats 2700000
theorem jir (np:rationalDerivative (d.a*d.P)≠0):
 -5*spatialDegree d.V-28*((D.n0+D.n1:ℕ):ℤ)+4*(D.n1:ℤ)+20*(D.n3:ℤ)<=2*spatialDegree (rationalDerivative (d.a*d.P)):=by
 obtain ⟨e,he⟩:=(uh9 (d.Q*d.o)).mp (by rw[ugO,qd,d.od];ring)
 obtain ⟨c,hc⟩:=(uh9 d.k).mp kd
 obtain ⟨link,bridge⟩:=d.zVC gl qd gd kd fl he.symm hc.symm
 let s:=ui8 D∪(uqV D∪(support (ext d.V)∪support (ext (rationalDerivative (d.a*d.P)))))
 have oi:=urE D s Finset.subset_union_left
 have ol:=umP D s
 have sj:=u8w D cap s (Finset.subset_union_left.trans Finset.subset_union_right)
 have sv:=ujZ _ d.vn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inl h)))
 have sp:=ujZ _ np s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr h)))
 have ch:=Finset.sum_le_sum (s:=s) (fun x _=>d.xby hc.symm he.symm qd gl link bridge np
      (sites x) (credits x) (zTX D x) (extra x))
 simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,sp,sv,oi,sj] at ch
 linarith only[ch,ol]
set_option maxHeartbeats 9000000 in
theorem jqz {H:E} (hn:H≠0) (norm:H/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (t ε:ℤ) (hd:spatialDegree H<=t+4194300+4*ε)
    (ad:d.a=planeMap (D.gj 2))
    (np:rationalDerivative (d.a*d.P)=0):
    zGE (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k) (spatialDegree d.P) (spatialDegree d.V)
       (spatialDegree d.R) ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (uby.denominator (D.gj 2)).natDegree
       (spatialDegree d.T) t ε:=by
 obtain ⟨e,he⟩:=(uh9 (d.Q*d.o)).mp (by rw[ugO,qd,d.od];ring)
 obtain ⟨c,hc⟩:=(uh9 d.k).mp kd
 have cn:c≠0:=by intro z;apply d.kn;rw[hc,z,zero_pow (by decide)]
 obtain ⟨link,bridge⟩:=d.zVC gl qd gd kd fl he.symm hc.symm
 rw[np,zero_mul] at bridge
 have arn:rationalDerivative (d.a*d.R)=0:=(mul_eq_zero.mp bridge.symm).resolve_right d.pn
 rw[arn,mul_zero,add_zero] at link
 have wr:rationalDerivative (d.R/d.T)=0:=by rw[uv7 _ _ d.tn,<-ugO,fl,zero_div]
 obtain ⟨w,hw⟩:=(uh9 _).mp wr
 have wn:w≠0:=by intro z;apply div_ne_zero d.rn d.tn;rw[hw,z,zero_pow (by decide)]
 let s:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.k)∪
      (support (ext d.P)∪(support (ext d.V)∪(support (ext d.R)∪(support (ext (rationalDerivative e))∪
      (support (ext (rationalDerivative w))∪support (ext d.o))))))))))
 have oi:=urE D s Finset.subset_union_left
 have ol:=umP D s
 have sj:=u8w D cap s (Finset.subset_union_left.trans Finset.subset_union_right)
 have cover:((D.gj 2).map jK).roots.toFinset ⊆ s:=by
  intro x h;simp only [s,Finset.mem_union];exact .inr (.inr (.inl h))
 have odd:(∑ x∈s,ord x (ext d.a)%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[ad,unq jK (D.gj 2) D.ucc s cover,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro x _;rw[ucj];simp only [Nat.cast_ofNat,Int.natCast_emod]<;>omega
 have sa:=ujZ _ d.an s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inl h))))
 have so:=ujZ _ d.onz s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))))
 have sk:=ujZ _ d.kn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inl h)))))
 have sP:=ujZ _ d.pn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inl h))))))
 have sV:=ujZ _ d.vn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
 have sR:=ujZ _ d.rn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
 have ck (x:L):2*atX x c=atX x d.k:=by
  unfold atX;rw[hc,map_pow,ord_pow x (wg3 cn)];norm_num
 have fr:rationalDerivative (d.R*d.P)=0:=by
  rw[P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kd,fl];ring
 have site (x:L):zc3 (atX x d.a) (atX x d.k) (atX x d.P) (atX x d.V)
    (atX x d.R) (uem D x) (ucY D x) (uk3 D x):=by
  have u:=sites x
  have p1:=wgE x (mul_ne_zero d.an d.pn) np
  have p2:=wgE x (mul_ne_zero d.rn d.pn) fr
  rw[map_mul,ord_mul x (wg3 d.an) (wg3 d.pn)] at p1
  rw[map_mul,ord_mul x (wg3 d.rn) (wg3 d.pn),add_comm] at p2
  obtain ⟨⟨kr,_⟩,uu,_⟩:=extra x
  have jj:=credits x
  have lj:=zTX D x
  refine ⟨u.ha,u.ht,u.hk,u.ek,u.ev,u.lo,u.one,u.sub,?_,lj,?_,?_,u.fj,?_,u.reg,uu,kr,p1,p2⟩
  ·exact jj.imp_right And.left
  ·have ht:=u.ht;clear*-ht jj;omega
  ·have hv:=u.hv;have fj:=u.fj;have ll:=u.lo;have il:=u.sub;clear*-hv fj ll il jj lj;omega
  ·have v0:=u.v0;have ll:=u.lo;clear*-v0 ll jj;omega
 unfold zGE
 by_cases dn:rationalDerivative e≠0
 ·left
  have se:=ujZ _ dn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
  have ch:=Finset.sum_le_sum (s:=s) (fun x _=>by
   have ss:=sites x
   have ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.wkn x
   have ⟨e0,e1,e2⟩:=d.eAt75 hc.symm he.symm link dn ss
   exact SquareE.zLO (site x) (extra x) ss.hq ss.ho ss.keep71 (wgE x d.qn qd)
    (wgE x d.onz d.od) u1 u2 u3 v1 v2 v3 (credits x) (ck x) e0 e1 e2)
  simp only[atX,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,odd,sa,sk,sP,sV,sR,oi,sj,se,so] at ch
  linarith only[ch,ol,d.jmG hc.symm link dn]
 right
 have dn0:=not_ne_iff.mp dn
 rw[dn0,zero_mul] at link
 have cs (x:L):(atX x c+atX x d.R)%2=0:=by
  have hh:=wgE x (mul_ne_zero cn d.rn) link
  rw[map_mul,ord_mul x (wg3 cn) (wg3 d.rn)] at hh
  exact hh
 have we (x:L):2*atX x w=atX x d.R+atX x d.k-atX x d.P:=by
  have h:=congrArg (fun y=>ord x (ext y)) hw
  rw[map_div₀,map_pow,ord_pow x (wg3 wn),ord_div x (wg3 d.rn) (wg3 d.tn)] at h
  unfold atX
  rw[Data.P,map_mul,ord_mul x (wg3 d.kn) (wg3 d.tn)]
  norm_num only[Nat.cast_ofNat] at h
  clear*-h
  omega
 by_cases wd:rationalDerivative w≠0
 ·left
  have sw:=ujZ _ wd s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
  have ch:=Finset.sum_le_sum (s:=s) (fun x _=>FZj (site x) (ck x) (cs x) (we x)
      (show atX x w-atX x w%2<=atX x (rationalDerivative w) from by
       unfold atX
       rw[<-uh8]
       apply ugV x (wg3 wn)
       rw[uh8]
       exact wg3 wd))
  simp only[atX,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,odd,sa,sk,sP,sV,sR,oi,sj,sw] at ch
  have wg:=d.xCj norm hn hw.symm wd
  clear*-ch ol wg hd
  omega
 right
 have ch:=Finset.sum_le_sum (s:=s) (fun x _=>by
  have ss:=sites x
  have ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.wkn x
  exact SquareF.zLc (site x) (extra x) ss.hq ss.ho ss.keep71 (wgE x d.qn qd)
   (wgE x d.onz d.od) u1 u2 u3 v1 v2 v3 (credits x)
   (ck x) (cs x) (we x) (wgE x wn (not_ne_iff.mp wd)))
 simp only[atX,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,odd,sa,sk,sP,sV,sR,oi,sj,so] at ch
 linarith only[ch,ol]
end Data
set_option maxRecDepth 4900
set_option maxHeartbeats 3200000
def zB3 (a o k u r T b l i j z t ε:ℤ):Prop:=
 let p:=k+T
 let v:=k+u
 zGE a o k p v r l i j z T t ε\/
 ((2*k-4*r<=2*(t+o)/\b<=2*t/\7+2*o<=2*t)->
   (-5*v-28*l+4*i+20*j+2*r<=2*p+t+o/\¬ zWP a o p v r l i j (t+o)))
namespace Data
variable (d:Data) (D:ubN)
 (sites:∀x:L,Site d x (uem D x) (ucY D x))
 (cap:∀i,D.k i<=3)
 (credits:∀x:L,uk3 D x=0\/uk3 D x=1/\
     4-3*ucY D x<=atX x d.k/\4-3*ucY D x<=atX x d.P/\
     4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
 (extra:∀x:L,wz4 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) (uem D x) (ucY D x))
 (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
 (fl:rationalDerivative (d.R*d.T)=0)
 {g:E} (gl:g^2=d.lam) (gd:rationalDerivative g=0)
include sites cap credits extra kd qd fl gl gd
set_option maxHeartbeats 3200000
theorem jpr {b H:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2) (bn:b≠0)
    (hn:H≠0) (norm:H/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
    (t ε:ℤ) (hd:spatialDegree H<=t+4194300+4*ε) (ad:d.a=planeMap (D.gj 2)):
    zB3 (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k) (spatialDegree d.u)
     (spatialDegree d.R) (spatialDegree d.T) (spatialDegree b) ((D.n0+D.n1:ℕ):ℤ)
     D.n1 D.n3 (uby.denominator (D.gj 2)).natDegree t ε:=by
 unfold zB3
 dsimp only
 have dp:spatialDegree d.P=spatialDegree d.k+spatialDegree d.T:=uc8 d.kn d.tn
 have dv:spatialDegree d.V=spatialDegree d.k+spatialDegree d.u:=uc8 d.kn d.un
 rw[<-dp,<-dv]
 by_cases np:rationalDerivative (d.a*d.P)=0
 ·exact .inl (d.jqz D sites cap credits extra kd qd fl gl gd hn norm t ε hd ad np)
 right
 rintro ⟨h1,h2,h3⟩
 have up (h:rationalDerivative (d.a*d.P)≠0):
     2*spatialDegree (rationalDerivative (d.a*d.P))+2*spatialDegree d.R<=2*spatialDegree d.P+(t+spatialDegree d.o):=by
  have H1:=d.xaF bg bn gl qd gd kd fl h
  clear*-h1 h2 h3 H1
  omega
 have lo:=d.jir D sites cap credits extra kd qd fl gl gd
 refine ⟨by linarith only [lo np,up np],?_⟩
 intro gt
 apply np
 apply jaf d D sites cap credits (fun x=>(extra x).1.1) kd qd fl gl (t+spatialDegree d.o)
 ·simpa only [Nat.cast_add] using gt
 ·exact up
 ·exact lo
end Data
set_option maxRecDepth 4900
set_option maxHeartbeats 3200000
theorem uCZr {D:ubN}
  (s:ubh D) (p0:s.P0≠0)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:rationalOdd (udN D)≠0)
  (qd:q.derivative=0) (prod:umN D q=0)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap:∀i,D.k i<=3) (Rn:R≠0)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  Bound ((D.gj 2).natDegree) (spatialDegree (rationalOdd (udN D)))
    (spatialDegree (udG p q r)) (spatialDegree (ud5 s q r))
    (spatialDegree R) (spatialDegree T) (D.n0+D.n1) D.n1 (spatialDegree (udN D)) (uby.denominator (D.gj 2)).natDegree D.n3
    (((D.W_F:ℤ)-5242874)+4*max 0 (spatialDegree (planeValue s)-wY)-
      ((D.gj 2).natDegree:ℤ)-2097156-4*spatialDegree T)/\
    (zhi ((D.W_F:ℤ)-5242874) (D.gj 2).natDegree (spatialDegree (udG p q r))
       (spatialDegree T) ((D.n0+D.n1:ℕ):ℤ) (max 0 (spatialDegree (planeValue s)-wY))->
     zB3 (D.gj 2).natDegree (spatialDegree (rationalOdd (udN D)))
      (spatialDegree (udG p q r)) (spatialDegree (ud5 s q r))
      (spatialDegree R) (spatialDegree T) (spatialDegree (udN D))
      ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (uby.denominator (D.gj 2)).natDegree
      ((D.W_F:ℤ)-5242874) (max 0 (spatialDegree (planeValue s)-wY))):=by
 have bn:D.gj 1≠0:=fun z=>p0 (uAVd s z)
 have bN:udN D≠0:=div_ne_zero (nz _ (mul_ne_zero D.ucc bn)) Mn
 let k:=udG p q r
 let u:=ud5 s q r
 let Q:=planeMap q
 let a:=planeMap (D.gj 2)
 let o:=rationalOdd (udN D)
 let lam:=planeMap (C (Ndom.coeff 1))
 have kn:k≠0:=ukF s p q r p2 q2 r2
 have un:u≠0:=ukT s p0 q r q2 r2
 have qN:Q≠0:=nz _ qn
 have an:a≠0:=nz _ D.ucc
 have ln:lam≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have ld:spatialDegree lam=0:=by unfold lam;rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 have qd':rationalDerivative Q=0:=by unfold Q;rw[ufU,qd,map_zero]
 have od:rationalDerivative o=0:=by
  change rationalDerivative (Q*o)=0 at prod
  rw[ugO,qd',zero_mul,zero_add] at prod
  exact (mul_eq_zero.mp prod).resolve_left qN
 obtain ⟨comp,_,kd⟩:=u4w s p q r p2 q2 r2 R T norm
 have kd':rationalDerivative k=0:=by
  change rationalDerivative k=umN D q*R^2 at kd
  rw[kd,prod,zero_mul]
 have rel:u=o*R^2+Q*T^2:=by
  unfold u ud5
  rw[add_comm (planeMap r),comp,mul_comm ((planeMap Ndom)^2),mul_div_cancel_right₀ _ (pow_ne_zero _ Mn)]
 have ud:rationalDerivative u=0:=by
  rw[rel,ufR,ugO,ugO,od,qd',
   uhJ,uhJ]
  ring
 let d:Data:=⟨a,Q,o,k,u,R,T,lam,an,qN,On,kn,un,Rn,Tn,ln,fun x=>uiZ x _,ld,
  rel,utn s p q r p2 q2 r2 R T norm,od⟩
 have vd:rationalDerivative d.V=0:=by
  change rationalDerivative (k*u)=0
  rw[ugO,kd',ud,mul_zero,zero_mul,zero_add]
 obtain ⟨γ,γ4,lin⟩:=u0r s p q p2 q2 R T norm
 have gn:γ≠0:=by
  intro eq;apply ue4.2.1;rw[<-γ4,eq,zero_pow (by decide)]
 have gl:(planeMap (C γ)^2)^2=lam:=by
  unfold lam
  rw[<-γ4,map_pow,map_pow];ring
 have sites (x:L):Data.Site d x (uem D x) (ucY D x)/\
    (uk3 D x=0\/uk3 D x=1/\
     4-3*ucY D x<=Data.atX x d.k/\4-3*ucY D x<=Data.atX x d.P/\
     4<=Data.atX x d.V+max 0 (-(Data.atX x d.a+2*Data.atX x d.R))):=by
  let i:=uem D x
  let l:=ucY D x
  let A:=ord x (ext a)
  let J:=ord x (ext (ukS s p q))
  let B:=ord x (ext R)
  let Zk:=ord x (ext k)
  let U:=ord x (ext u)
  have ja:J=A+2*B:=by
   have h:ukS s p q=a*(planeMap (C γ)*R)^2:=by
    unfold ukS
    rw[lin,mul_assoc,mul_comm (planeMap Ndom),mul_div_cancel_right₀ _ Mn]
   have nn:=wg3 (nz _ (C_ne_zero.mpr gn))
   unfold J A B
   rw[h,map_mul,map_pow,map_mul,ord_mul x (wg3 an) (pow_ne_zero _ (mul_ne_zero nn (wg3 Rn))),
    ord_pow x (mul_ne_zero nn (wg3 Rn)),ord_mul x nn (wg3 Rn),uiZ]
   simp
  have fj:2*max 0 (-J)<=A-A%2+2*l:=uAef s bn p q r qn p2 q2 r2 On qd prod R T norm cap x
  have v0: -4*l<=Zk+max 0 (-J)+U:=(uAis s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x).1
  have t0:max 0 (-ord x (ext T))+4*uk3 D x<=Zk+3*l:=
   u7t s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
  have lo:l=0\/l=1:=by unfold l ucY;split<;>simp
  have io:i=0\/i=1:=by unfold i uem;split<;>simp
  have il:i<=l:=(u0v D x).2
  have ha:0<=A:=by unfold A a;rw[ucj];positivity
  have hq:0<=ord x (ext Q):=by unfold Q;rw[ucj];positivity
  have th:0<=uk3 D x:=by unfold uk3;split<;>omega
  have ek:Zk%2=0:=wgE x kn kd'
  have one (h:i=1):1<=2*Zk+2*U+8+A/\(A=1-> Zk+U= -4-> Zk= -2):=by
   have l1:l=1:=by clear*-il h lo;omega
   exact uAvF s p0 p q r qn p2 q2 r2 x l1 h R T norm cap (by change 2*max 0 (-J)<=A+2;clear*-fj l1;omega)
  constructor
  swap
  ·by_cases tr:x∈uqV D
   ·have tr1:uk3 D x=1:=if_pos tr
    have trb:4<=Zk+max 0 (-J)+U:=uAsC s p0 bn p q r qn p2 q2 r2 cap primitive x tr
    refine .inr ⟨tr1,?_,?_,?_⟩
    ·change 4-3*l<=Zk;clear*-t0 tr1;omega
    ·rw[d.atP];change 4-3*l<=Zk+ord x (ext T);clear*-t0 tr1;omega
    ·rw[d.atV];change 4<=Zk+U+max 0 (-(A+2*B));clear*-ja trb;omega
   exact .inl (if_neg tr)
  refine ⟨lo,io,il,ha,hq,(uBAL bn On od x).1,(uBAL bn On od x).2,ek,wgE x d.vn vd,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·change -2*l<=Zk;clear*-lo ek t0 th;omega
  ·rw[d.atP];change -3*l<=Zk+ord x (ext T);clear*-t0 th;omega
  ·rw[d.atV];change i<=2*(Zk+U)+8*l+A
   rcases io with i0|i1
   ·rcases lo with l0|l1
    ·clear*-i0 l0 fj v0;omega
    by_cases jp:J<0
    ·have h: -3<=Zk+(-J)+U:=uA9j s p0 p q r qn p2 q2 r2 x l1 jp
     clear*-i0 l1 h fj;omega
    clear*-i0 l1 v0 ha jp;omega
   have h:=(one i1).1
   clear*-h i1 il;omega
  ·rw[ja] at fj;exact fj
  ·rw[d.atV];change -4*l<=Zk+U+max 0 (-(A+2*B));clear*-ja v0;omega
  ·rw[d.atV];intro i1 a1 v4
   exact uDG4 (s:=s) γ gn lin qn r p2 q2 r2 Rn x i1 a1 ((one i1).2 a1 v4)
  ·have deriv:rationalDerivative (ext (planeMap (D.gj 2*D.gj 1)))=(ext Q)^2:=by
    rw[uh8,ufU,<-q2,map_pow,map_pow]
   have qq:=ugV x (wg3 (nz _ (mul_ne_zero D.ucc bn))) (deriv.symm ▸ pow_ne_zero 2 (wg3 qN))
   rw[deriv,ord_pow x (wg3 qN),map_mul,map_mul,ord_mul x (wg3 an) (wg3 (nz _ bn)),ucj x (D.gj 1)] at qq
   change A-A%2<=2*ord x (ext Q)
   unfold A
   clear*-qq
   omega
  ·intro h
   rw[d.atV]
   change A+2*B< -1->A+2*B-2<=Zk+U
   have hi:Zk+U< -4-> -2<=Zk+U+max 0 (-J):=(qzo s p0 p q r qn p2 q2 r2 R T norm x).2 h
   rw[ja] at hi
   clear*-hi
   omega
 let M:=planeMap Ndom
 let H:=(D.f1.map planeMap).eval (planeValue s)
 have mn:M≠0:=Mn
 have md:rationalDerivative M=planeMap (C (Ndom.coeff 1)):=by
  dsimp only[M]
  rw[ufU,ue4.1]
 have mDn:rationalDerivative M≠0:=md.symm ▸ nz _ (C_ne_zero.mpr ue4.2.1)
 have mU:ord (0:K) (rationalDerivative M)=0:=by rw[md,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
 have HN:H≠0:=(u4a (0:K) an mn Tn mDn mU norm).1
 have h:=uA9p s HN
 change spatialDegree H<= ((D.W_F:ℤ)-5242874)+4194300+4*max 0 (spatialDegree (planeValue s)-wY) at h
 let X₀:=(d.R/d.T)^4+M
 have he:H = (a*M^3*d.T^4)*X₀:=by
  have e:=(div_eq_iff an).mp norm
  change H=((M^3*d.R^4+M^4*d.T^4)*a) at e
  unfold X₀
  rw[e,div_pow]
  have tt:d.T^4≠0:=pow_ne_zero _ d.tn
  calc
   _ = a*M^3*(d.R^4+M*d.T^4):=by ring
   _ = a*M^3*(d.R^4/d.T^4*d.T^4+M*d.T^4):=by rw[div_mul_cancel₀ _ tt]
   _ = _:=by ring
 have xn:X₀≠0:=by intro z;apply HN;rw[he,z,mul_zero]
 have e:=congrArg spatialDegree he
 have aa:spatialDegree a=((D.gj 2).natDegree:ℤ):=spatialDegree_algebraMap _
 have mm:spatialDegree M=2097152:=by unfold M;rw[spatialDegree_algebraMap,udu];rfl
 rw[uc8 (mul_ne_zero (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 d.tn)) xn,
  uc8 (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 d.tn),uc8 an (pow_ne_zero 3 mn),udA mn,udA d.tn,aa,mm] at e
 have top:spatialDegree X₀<=((D.W_F:ℤ)-5242874)+4*max 0 (spatialDegree (planeValue s)-wY)-
      ((D.gj 2).natDegree:ℤ)-2097156-4*spatialDegree T:=by
  change spatialDegree H=(((D.gj 2).natDegree:ℤ)+3*2097152+4*spatialDegree T)+spatialDegree X₀ at e
  clear*-h e
  omega
 have ht:=d.uCMF D rfl (fun x=>(sites x).1) cap (fun x=>(sites x).2) (uAit q q2) bN gl kd' vd qd' xn top
 change Bound (spatialDegree (planeMap (D.gj 2))) _ _ _ _ _ _ _ _ _ _ _ at ht
 rw[spatialDegree_algebraMap] at ht
 refine ⟨ht,?_⟩
 intro g
 have fl:rationalDerivative (d.R*d.T)=0:=by
  apply VbM d D (fun x=>(sites x).1) kd' norm HN
  rw[Data.P,uc8 d.kn d.tn]
  change 4*(spatialDegree (udG p q r)+spatialDegree T+4*((D.n0+D.n1:ℕ):ℤ)+spatialDegree (planeMap (D.gj 2)))+
    max (spatialDegree H-spatialDegree (planeMap (D.gj 2))-6291456) (7+4*spatialDegree T)<0
  rw[spatialDegree_algebraMap]
  unfold zhi at g
  clear*-g h
  omega
 have extra (x:L):Data.wz4 (Data.atX x d.a) (Data.atX x d.k) (Data.atX x d.V) (Data.atX x d.R)
       (Data.atX x d.Q) (uem D x) (ucY D x):=by
  let i:=uem D x
  let l:=ucY D x
  let A:=ord x (ext a)
  let J:=ord x (ext (ukS s p q))
  let B:=ord x (ext R)
  let Zk:=ord x (ext k)
  let U:=ord x (ext u)
  have ja:J=A+2*B:=by
   have h:ukS s p q=a*(planeMap (C γ)*R)^2:=by
    unfold ukS
    rw[lin,mul_assoc,mul_comm (planeMap Ndom),mul_div_cancel_right₀ _ Mn]
   have nn:=wg3 (nz _ (C_ne_zero.mpr gn))
   unfold J A B
   rw[h,map_mul,map_pow,map_mul,ord_mul x (wg3 an) (pow_ne_zero _ (mul_ne_zero nn (wg3 Rn))),
    ord_pow x (mul_ne_zero nn (wg3 Rn)),ord_mul x nn (wg3 Rn),uiZ]
   simp
  have hi:=qzo s p0 p q r qn p2 q2 r2 R T norm x
  unfold Data.wz4
  dsimp only
  rw[d.atV]
  change ((2*max 0 (-(A+2*B))<=Zk+4/\max 0 (-(A+2*B))<=1+ord x (ext Q))/\
    (uem D x=1->Zk+U< -4-> -2<=Zk+U+max 0 (-(A+2*B)))/\
    (ucY D x=1->0<max 0 (-(A+2*B))-> -3<=Zk+U+max 0 (-(A+2*B))))
  rw[<-ja]
  refine ⟨hi.1,hi.2,?_⟩
  intro lo lt
  have jn:J<0:=by clear*-lt;omega
  have ge: -3<=Zk+ -J+U:=uA9j s p0 p q r qn p2 q2 r2 x lo jn
  clear*-ge
  omega
 have lim:=d.jpr D (fun x=>(sites x).1) cap (fun x=>(sites x).2) extra kd' qd' fl gl (uhJ _)
    (uAit q q2) bN HN norm ((D.W_F:ℤ)-5242874) (max 0 (spatialDegree (planeValue s)-wY)) h rfl
 change zB3 (spatialDegree (planeMap (D.gj 2))) _ _ _ _ _ _ _ _ _ _ _ _ at lim
 rw[spatialDegree_algebraMap] at lim
 exact lim
end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open ucP
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 770000
attribute [local irreducible] Ndom
set_option maxRecDepth 4900
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "G" =>FractionRing L[X]
local notation "I" =>BinaryIRSProfile.Index
local notation "jK" =>(algebraMap K L)
local notation "ext" =>(extend jK)
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem ujZ (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=spatialDegree u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z =>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
private theorem uAvD {F:Type*} [Field F] [CharP F 2] (p:F[X]) (pn:p≠0):
  ((uby.denominator p).natDegree:ℤ)<=(p.natDegree:ℤ):=by
 have dv:uby.denominator p∣p:=by
  let g:=EuclideanDomain.gcd p p.derivative
  have gd:g∣p:=EuclideanDomain.gcd_dvd_left _ _
  have gn:=ne_zero_of_dvd_ne_zero pn gd
  exact ⟨g,by rw[mul_comm];exact (EuclideanDomain.mul_div_cancel' gn gd).symm⟩
 exact Int.ofNat_le.mpr (Polynomial.natDegree_le_of_dvd dv pn)
private theorem uCED (D:ubN)
  (aCap:((D.gj 2).natDegree:ℤ)<=(D.W_F:ℤ)-5242874)
  (gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<333107001+1053*(D.n3:ℤ))
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=317720000+1197*(D.n3:ℤ))
  (pr:293214*1000000<=1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)
    -1153087*(D.n3:ℤ)-81240*((uby.denominator (D.gj 2)).natDegree:ℤ)):
  ujH D:=by
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
 have za:z<=((D.gj 2).natDegree:ℤ):=uAvD _ D.ucc
 change ((D.gj 2).natDegree:ℤ)<=t at aCap
 unfold ujH
 by_cases heavy73:296831*1000000<=1000000*t+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*z+22780*(ucu.nativeExceptional D:ℤ)
 ·iterate 9 right
  exact Or.inl (Or.inl heavy73)
 push Not at heavy73
 by_cases pr7:295336*1000000<=1000000*t+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-1146553*(D.n3:ℤ)-75293*z+144*(ucu.nativeExceptional D:ℤ)
 ·iterate 7 right
  exact .inl pr7
 push Not at pr7
 by_cases pr10:294648*1000000<=1000000*t+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*z+31034*(ucu.nativeExceptional D:ℤ)
 ·iterate 9 right
  left
  iterate 1 right
  exact .inl pr10
 push Not at pr10
 by_cases pr16:294870*1000000<=1000000*t+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-1143624*(D.n3:ℤ)-74742*z+147*(ucu.nativeExceptional D:ℤ)
 ·iterate 9 right
  left
  iterate 7 right
  exact .inl pr16
 push Not at pr16
 iterate 16 right
 left
 refine ⟨?_,pr⟩
 intro actual73
 change 1000*t+1360*l<333107001+1053*(D.n3:ℤ) at gateI
 have lval:l=(D.n0:ℤ)+D.n1:=by simp[l]
 have n0:0<=(D.n0:ℤ):=by positivity
 have n1:0<=(D.n1:ℤ):=by positivity
 have n3:0<=(D.n3:ℤ):=by positivity
 change 0<=1788184254-t-3288*z-2770*(D.n0:ℤ)-2770*(D.n1:ℤ)-66*(D.n3:ℤ)-2770*(ucu.nativeExceptional D:ℤ)
 linarith only[pr7,pr10,pr16,pr,n0,n3]
set_option maxHeartbeats 24000000 in
open uxW in
private theorem uCEO (t a k e φ ε z v l n0 n1 ρ T u b ex:ℤ)
  (same:4*ρ=2097152+4*T) (loss:(1048576+φ)-e= -u)
  (bc:b<=2*t-2) (ep:0<=ex)
  (y:1000000*t+2316888*n0+1158323*n1-1124016*v-98910*z+129*ex<286085*1000000)
  (x5:1000000*t+2284487*n0+1142110*n1-1125920*v-108072*z+117*ex<284085*1000000)
  (x8:1000000*t+2276421*n0+1138094*n1-1113172*v-105408*z+125*ex<284151*1000000)
  (x18:1000000*t+2418879*n0+1209322*n1-1118652*v-76475*z+30003*ex<294169*1000000)
  (x10:1000000*t+2434298*n0+1217079*n1-1122903*v-74742*z+31034*ex<294648*1000000)
  (x11:1000000*t+2137647*n0+1068663*n1-1070781*v-129025*z+104*ex<278562*1000000)
  (x16:1000000*t+2446384*n0+1223102*n1-1143624*v-74742*z+147*ex<294870*1000000)
  (x19:1000000*t+2336795*n0+1168273*n1-1114047*v-90374*z+119*ex<288268*1000000)
  (flat:zhi t a k T l ε->zB3 a φ k u ρ T b l n1 v z t ε)
  (bd:Bound a φ k u ρ T l n1 b z v (t+4*ε-a-2097156-4*T))
  (p:l=n0+n1) (n0p:0<= n0) (n1p:0<= n1) (vp:0<= v) (zp:0<= z)
  (za:z<=a) (aCap:a<= t) (ecap:0<=ε) (kcap:k+ε+5<=2*t)
  (phiCap:2*φ+ε+3<=2*t) (Rlo:524288+4*v<=ρ+k+3*l)
  (pole:2*a+4*ρ<= max k e)
  (cmp:e<=φ+t-4\/e<=2*φ+2*ε-2)
  (comb:2097152+2*φ+8*v+z<=2*e+2*k+8*l+a)
  (more:2097152+2*φ+8*v+n1<=2*e+2*k+8*l+a):
  293214*1000000<=1000000*t+2438450*n0+1219161*n1-1153087*v-81240*z\/
   (ex+3*v<=282503-> ut2.qEj t n0 n1 v ex z):=by
 rcases le_max_iff.mp pole with h|h
 ·rcases cmp with h1|h1<;>(left;linarith)
 rcases cmp with h1|h1
 ·(left;linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more])
 unfold Bound at bd
 dsimp only at bd
 rcases bd with w|(w|⟨w,fg,live⟩)|⟨eq,qdw,(⟨w,bill⟩|w)|w⟩
 ·(left;linarith only[p,n0p,n1p,zp,aCap,kcap,phiCap,Rlo,h,h1,comb,w,same,loss])
 ·(left;linarith only[p,n0p,n1p,vp,zp,za,aCap,kcap,phiCap,Rlo,h,h1,comb,more,w,same,loss])
 ·by_cases ok:293214*1000000<=1000000*t+2438450*n0+1219161*n1-1153087*v-81240*z
  ·exact .inl ok
  right
  intro ec
  have neg:=lt_of_not_ge ok
  have gl:zhi t a k T l ε:=by
   unfold zhi
   rcases max_choice (t+4*ε-a-2097156) (7+4*T) with mx|mx <;>
    rw[mx]<;>linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18]
  have lt:=flat gl
  unfold zB3 at lt
  dsimp only at lt
  rcases lt with hit|hit
  ·unfold zGE at hit
   rcases hit with e75|w75|f75
   ·exfalso;linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x19,e75]
   ·exfalso
    rcases max_choice (t+4*ε-a-2097156-4*T) 15 with mx|mx <;>
     rw[mx] at w75<;>linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,w75]
   ·exfalso;linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x11,f75]
  obtain ⟨ap,ng⟩:=hit ⟨by linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18],by linarith only[bc],by linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18]⟩
  unfold zWP at ng
  dsimp only at ng
  by_cases mid:2*a+4*(k+T)-2*ρ+8*l+4*(k+T+3*l)+4*(l-n1)-24*v+(k+u+4*l-4*v)<2*ρ+2*a-(t+φ)
  ·exfalso
   apply ng
   refine ⟨?_,?_,mid,?_,?_⟩ <;>linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x16,x19,ap,mid]
  have ge75:=le_of_not_gt mid
  have high:ut2.zoi t n0 n1 v:=by
   have lo:212000<=t:=by linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x10,x11,x16,x19,ap,ge75,fg]
   unfold ut2.zoi
   by_cases hi:t<224100
   ·exact .inl ⟨lo,by linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x10,x11,x16,x19,ap,ge75,fg,hi]⟩
   right
   have lo:=le_of_not_gt hi
   by_cases hi:t<231900
   ·exact .inl ⟨lo,by linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x10,x11,x16,x19,ap,ge75,fg,hi]⟩
   right
   have lo:=le_of_not_gt hi
   by_cases hi:t<237200
   ·exact .inl ⟨lo,by linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x10,x11,x16,x19,ap,ge75,fg,hi]⟩
   right
   have lo:=le_of_not_gt hi
   by_cases hi:t<241000
   ·exact .inl ⟨lo,by linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x10,x11,x16,x19,ap,ge75,fg,hi]⟩
   right
   have lo:=le_of_not_gt hi
   by_cases hi:t<243800
   ·exact .inl ⟨lo,by linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x10,x11,x16,x19,ap,ge75,fg,hi]⟩
   right
   have lo:=le_of_not_gt hi
   by_cases hi:t<245900
   ·exact .inl ⟨lo,by linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x10,x11,x16,x19,ap,ge75,fg,hi]⟩
   right
   have lo:=le_of_not_gt hi
   exact ⟨lo,by linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x10,x11,x16,x19,ap,ge75,fg]⟩
  unfold ut2.qEj
  unfold K5I at live
  dsimp only at live
  rcases live with (g|g)|(g|g|g|g)|g|(g|g)|g
  ·exfalso;linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x10,x11,x16,x19,ap,ge75,fg,g]
  ·exfalso;linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x10,x11,x16,x19,ap,ge75,fg,g]
  ·refine ⟨high,?_,?_,?_,?_,?_,?_,?_⟩<;>linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x10,x11,x16,x19,ap,ge75,fg,g]
  ·exfalso;linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x10,x11,x16,x19,ap,ge75,fg,g]
  ·exfalso;linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x10,x11,x16,x19,ap,ge75,fg,g]
  ·refine ⟨high,?_,?_,?_,?_,?_,?_,?_⟩<;>linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x10,x11,x16,x19,ap,ge75,fg,g]
  ·refine ⟨high,?_,?_,?_,?_,?_,?_,?_⟩<;>linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x10,x11,x16,x19,ap,ge75,fg,g]
  ·exfalso;linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x10,x11,x16,x19,ap,ge75,fg,g]
  ·exfalso;linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x10,x11,x16,x19,ap,ge75,fg,g]
  ·exfalso;linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,w,same,loss,bc,ec,neg,x5,x8,x18,x10,x11,x16,x19,ap,ge75,fg,g]
 ·(left;linarith only[p,n0p,n1p,vp,zp,za,aCap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,eq,qdw,same,loss,bc,w,bill])
 ·rcases le_max_iff.mp w with r1|r1
  ·rcases le_max_iff.mp r1 with r2|r2
   ·(left;linarith only[p,n0p,n1p,vp,zp,za,aCap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,eq,qdw,same,loss,bc,r2])
   (left;linarith only[p,n0p,n1p,vp,zp,za,aCap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,eq,qdw,same,loss,bc,r2])
  (left;linarith only[p,n0p,n1p,vp,zp,za,aCap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,eq,qdw,same,loss,bc,r1])
 ·rcases le_max_iff.mp w with b1|b1
  ·rcases le_max_iff.mp b1 with b2|b2
   ·(left;linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,eq,qdw,same,loss,bc,b2])
   (left;linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,eq,qdw,same,loss,bc,b2])
  (left;linarith only[p,n0p,n1p,vp,zp,za,aCap,ecap,kcap,phiCap,Rlo,h,h1,comb,more,y,ep,eq,qdw,same,loss,bc,b1])
theorem uCEK {D:ubN}
  (s:ubh D) (p0:s.P0≠0)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:rationalOdd (udN D)≠0)
  (qd:q.derivative=0) (prod:umN D q=0)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<527182)
  (gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<333107001+1053*(D.n3:ℤ))
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=317720000+1197*(D.n3:ℤ))
  (cap: ∀ i,D.k i<=3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  ujH D:=by
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let a:ℤ:=(D.gj 2).natDegree
 let Kd:=udG p q r
 let k:=spatialDegree Kd
 let E₀:=planeMap q*ud5 s q r
 let e:=spatialDegree E₀
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 let φ:=spatialDegree (rationalOdd (udN D))
 let ρ:=spatialDegree R
 have bn:D.gj 1≠0:=fun z=>p0 (uAVd s z)
 have w0:5242874<= D.W_F:=by
  have h:=D.hWF_lo
  change 5242875<= D.W_F+1 at h
  omega
 have w:(wY:ℤ)=1048575:=by decide
 have qdeg:=utm bn q qn q2 width On
 have uN:=ukT s p0 q r q2 r2
 have kN:Kd≠0:=ukF s p q r p2 q2 r2
 have EN:E₀≠0:=mul_ne_zero (nz _ qn) uN
 have phiCap:2*φ+ε+3<=2*t:=by
  have u:=u2V s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold t
  omega
 have kcap:k+ε+5<=2*t:=by
  have h:=u4z s kN p2 q2 r2
  change k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at h
  unfold t
  omega
 have aCap:a<= t:=by
  have e:=D.uh3 2
  change (D.gj 2).natDegree<= D.W_F+1-5242875 at e
  unfold a t
  omega
 have ⟨Rn,same,Rlo⟩:=uxW.uCEF s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
 have Rlo':524288+4*(D.n3:ℤ)<=ρ+k+3*l:=Rlo
 have loss:(1048576+φ)-e= -spatialDegree (ud5 s q r):=by
  unfold e E₀
  rw[uc8 (nz _ qn) uN,spatialDegree_algebraMap,qdeg]
  ring
 have rcap:=uAGm s r r2
 have cmp:=uAGp s q r qn uN qdeg rcap
 have polar:=uCaS s p q r p2 q2 r2 R T Rn norm
 let u:=ud5 s q r
 let a₀:=planeMap (D.gj 2)
 let lead:=((D.gj 2).map jK).roots.toFinset
 let set:=(support (ext Kd) ∪ support (ext u)) ∪
   (support (ext a₀) ∪ (lead ∪ (uqV D∪ui8 D)))
 have ks:=ujZ Kd kN set (Finset.subset_union_left.trans Finset.subset_union_left)
 have us:=ujZ u uN set (Finset.subset_union_right.trans Finset.subset_union_left)
 have ca:support (ext a₀)⊆set:=Finset.subset_union_left.trans Finset.subset_union_right
 have co:lead ∪ (uqV D∪ui8 D)⊆set:=Finset.subset_union_right.trans Finset.subset_union_right
 have three:=u8w D cap set ((Finset.subset_union_left.trans Finset.subset_union_right).trans co)
 have one:=urE D set ((Finset.subset_union_right.trans Finset.subset_union_right).trans co)
 have slots:=umP D set
 have asum:=ujZ a₀ (nz _ D.ucc) set ca
 have asum':(∑ x∈set,ord x (ext a₀))=((D.gj 2).natDegree:ℤ):=by
  dsimp only[a₀] at asum
  rw[spatialDegree_algebraMap] at asum
  exact asum
 let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext a₀)%2
 have osum:(∑ x∈set,odd x)=z:=by
  have h:=unq jK (D.gj 2) D.ucc set
   (Finset.subset_union_left.trans co)
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,a₀]
  rw[ucj];omega
 have row (x:L) (_:x∈set):
   8*uk3 D x+odd x<=2*ord x (ext Kd)+2*ord x (ext u)+
    8*ucY D x+ord x (ext a₀):=by
  let J:=ext (ukS s p q)
  let i:=ucY D x
  have al:2*max 0 (-ord x J)<= ord x (ext a₀)-odd x+2*i:=
   uAef s bn p q r qn p2 q2 r2 On qd prod R T norm cap x
  have aa:0<= ord x (ext a₀):=by unfold a₀;rw[ucj];positivity
  have ii:i=0\/i=1:=by unfold i ucY;split<;>simp
  change 8*uk3 D x+odd x<=2*ord x (ext Kd)+2*ord x (ext u)+8*i+ord x (ext a₀)
  by_cases tr:x∈uqV D
  ·have ht:uk3 D x=1:=if_pos tr
   have h:4<= ord x (ext Kd)+max 0 (-ord x J)+ord x (ext u):=
    uAsC s p0 bn p q r qn p2 q2 r2 cap primitive x tr
   clear*-al ii ht h
   omega
  have ht:uk3 D x=0:=if_neg tr
  have h: -4*i<= ord x (ext Kd)+max 0 (-ord x J)+ord x (ext u):=
   (uAis s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x).1
  rcases ii with i0|i1
  ·clear*-al h i0 ht
   omega
  by_cases jp:ord x J<0
  ·have h': -3<= ord x (ext Kd)+(-ord x J)+ord x (ext u):=
    uA9j s p0 p q r qn p2 q2 r2 x i1 jp
   clear*-al h' i1 jp ht
   omega
  ·clear*-h aa ht jp i1
   unfold odd at *
   omega
 have row1 (x:L) (hx:x∈set):
   8*uk3 D x+uem D x<=2*ord x (ext Kd)+2*ord x (ext u)+
    8*ucY D x+ord x (ext a₀):=by
  by_cases is1:uem D x=1
  swap
  ·have h:=row x hx
   unfold odd at h
   clear*-h is1
   have z:uem D x=0:=by
    unfold uem at is1 ⊢
    by_cases v:x∈ui8 D
    ·rw[if_pos v] at is1;exact (is1 rfl).elim
    exact if_neg v
   omega
  have i:ucY D x=1:=by
   have h:=(u0v D x).2
   rw[is1] at h
   clear*-h
   unfold ucY at h ⊢
   by_cases v:x∈uxJ D
   ·exact if_pos v
   rw[if_neg v] at h;omega
  have zero:uk3 D x=0:=by
   clear*-is1
   unfold uem at is1
   unfold uk3
   split
   ·rename_i tr
    obtain ⟨j,hj,ej⟩:=Finset.mem_map.mp tr
    obtain ⟨h,hh,eh⟩:=Finset.mem_map.mp (show x∈ui8 D from by by_contra h;rw[if_neg h] at is1;omega)
    have eq:=BinaryIRSProfile.domain.injective ((jK).injective (ej.trans eh.symm))
    have t:D.k j=3:=(Finset.mem_filter.mp hj).2
    have s1:D.k h=1:=(Finset.mem_filter.mp hh).2
    rw[eq] at t
    omega
   rfl
  have al:=uAef s bn p q r qn p2 q2 r2 On qd prod R T norm cap x
  have v:=(uxW.uAvF s p0 p q r qn p2 q2 r2 x i is1 R T norm cap (by clear*-al i;dsimp only at al;omega)).1
  rw[zero,is1,i]
  exact (by simpa only [mul_zero,zero_add,mul_one,Kd,u,a₀] using v)
 have sum1:=Finset.sum_le_sum row1
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,ks,us,asum',one,three] at sum1
 change 8*(D.n3:ℤ)+(D.n1:ℤ)<=2*k+2*spatialDegree u+8*(∑ x∈set,ucY D x)+a at sum1
 have summed:=Finset.sum_le_sum row
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,ks,us,asum',osum,three] at summed
 change 8*(D.n3:ℤ)+z<=2*k+2*spatialDegree u+8*(∑ x∈set,ucY D x)+a at summed
 have combo:2097152+2*φ+8*(D.n3:ℤ)+z<=2*e+2*k+8*l+a:=by
  change (∑ x∈set,ucY D x)<=l at slots
  change (1048576+φ)-e= -spatialDegree u at loss
  linarith only[summed,slots,loss]
 have combo1:2097152+2*φ+8*(D.n3:ℤ)+D.n1<=2*e+2*k+8*l+a:=by
  change (∑ x∈set,ucY D x)<=l at slots
  change (1048576+φ)-e= -spatialDegree u at loss
  linarith only[sum1,slots,loss]
 by_contra no
 have y:1000000*t+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-1124016*(D.n3:ℤ)-98910*z+
    129*(ucu.nativeExceptional D:ℤ)<286085*1000000:=by
  apply lt_of_not_ge;intro bad;apply no
  unfold ujH
  iterate 6 right
  exact .inl bad
 have x5:1000000*t+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-1125920*(D.n3:ℤ)-108072*z+117*(ucu.nativeExceptional D:ℤ)<284085*1000000:=by
  apply lt_of_not_ge;intro bad;apply no
  unfold ujH
  iterate 5 right
  exact .inl bad
 have x8:1000000*t+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-1113172*(D.n3:ℤ)-105408*z+125*(ucu.nativeExceptional D:ℤ)<284151*1000000:=by
  apply lt_of_not_ge;intro bad;apply no
  unfold ujH
  iterate 8 right
  exact .inl bad
 have x18:1000000*t+2418879*(D.n0:ℤ)+1209322*(D.n1:ℤ)-1118652*(D.n3:ℤ)-76475*z+30003*(ucu.nativeExceptional D:ℤ)<294169*1000000:=by
  apply lt_of_not_ge;intro bad;apply no
  unfold ujH
  iterate 9 right
  left
  iterate 9 right
  exact .inl bad
 have x10:1000000*t+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*z+31034*(ucu.nativeExceptional D:ℤ)<294648*1000000:=by
  apply lt_of_not_ge;intro bad;apply no
  unfold ujH
  iterate 9 right
  left
  iterate 1 right
  exact .inl bad
 have x11:1000000*t+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-1070781*(D.n3:ℤ)-129025*z+104*(ucu.nativeExceptional D:ℤ)<278562*1000000:=by
  apply lt_of_not_ge;intro bad;apply no
  unfold ujH
  iterate 9 right
  left
  iterate 2 right
  exact .inl bad
 have x16:1000000*t+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-1143624*(D.n3:ℤ)-74742*z+147*(ucu.nativeExceptional D:ℤ)<294870*1000000:=by
  apply lt_of_not_ge;intro bad;apply no
  unfold ujH
  iterate 9 right
  left
  iterate 7 right
  exact .inl bad
 have x19:1000000*t+2336795*(D.n0:ℤ)+1168273*(D.n1:ℤ)-1114047*(D.n3:ℤ)-90374*z+119*(ucu.nativeExceptional D:ℤ)<288268*1000000:=by
  apply lt_of_not_ge;intro bad;apply no
  unfold ujH
  iterate 9 right
  left
  iterate 10 right
  exact bad
 obtain ⟨bound,gate75⟩:=uxW.uCZr s p0 p q r qn p2 q2 r2 On qd prod R T Tn norm cap Rn primitive
 have lval:l=(D.n0:ℤ)+D.n1:=by simp[l]
 rw[<-lval] at bound
 have pr:=uCEO t a k e φ ε z D.n3 l D.n0 D.n1 ρ _ _ _ _ same loss
  (uAGe bn) (by exact Int.ofNat_nonneg _) y x5 x8 x18 x10 x11 x16 x19 gate75 bound lval
  (by positivity) (by positivity) (by positivity) (by unfold z;positivity)
  (uAvD _ D.ucc) aCap (le_max_left _ _) kcap phiCap Rlo' polar cmp combo combo1
 rcases pr with pr|ridge
 ·exact no (uCED D aCap gateI short39 pr)
 apply no
 unfold ujH
 iterate 16 right
 right
 exact ridge
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ujB
open Polynomial ubl ubY ubQ ucb
open ucB ucP ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
section GenericOddOrder
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" =>FractionRing F[X]
local notation "ι" =>(algebraMap F[X] E)
theorem uBTe (x:F) {f:E} (fn:f≠0) (hodd:ord x f % 2≠0):
  rationalOdd f≠0/\ord x (rationalOdd f)=ord x f/2:=by
 let U:=rationalOdd f
 let ev:=rationalEven f
 have un:U≠0:=by
  intro z
  have hf:f=ev^2:=by
   have h:=utC f
   change f=ev^2+ι (Polynomial.X:F[X])*U^2 at h
   rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero] at h
   exact h
  have evn:ev≠0:=fun e=>fn (by rw[hf,e,zero_pow (by decide:(2:ℕ)≠0)])
  have ho:ord x f=2*ord x ev:=by rw[hf,ord_pow x evn 2];norm_num
  omega
 refine ⟨un,?_⟩
 let s:F:=(frobeniusEquiv F 2).symm x
 have hs:s^2=x:=by
  have h:=frobenius_apply_frobeniusEquiv_symm F 2 x
  rw[frobenius_def] at h
  exact h
 let E₁:E:=ev+ι (Polynomial.C s)*U
 let Xx:F[X]:=Polynomial.X-Polynomial.C x
 have hXx_ne:Xx≠0:=Polynomial.X_sub_C_ne_zero x
 have hXx_ord:ord x (ι Xx)=1:=by
  rw[ord_algebraMap]
  change (Polynomial.rootMultiplicity x (Polynomial.X-Polynomial.C x):ℤ)=1
  rw[Polynomial.rootMultiplicity_X_sub_C]
  simp
 have hιXx_ne:ι Xx≠0:=fun z=>hXx_ne
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 let T₁:E:=ι Xx*U^2
 have hT₁_ne:T₁≠0:=mul_ne_zero hιXx_ne (pow_ne_zero 2 un)
 have hT₁_ord:ord x T₁=1+2*ord x U:=by
  rw[ord_mul x hιXx_ne (pow_ne_zero 2 un),hXx_ord,ord_pow x un 2];norm_num
 have hX_split:(Polynomial.X:F[X])=Xx+Polynomial.C s^2:=by
  dsimp only[Xx]
  rw[<- Polynomial.C_pow,hs]
  ring
 have hf_eq:f=E₁^2+T₁:=by
  have h:=utC f
  change f=ev^2+ι (Polynomial.X:F[X])*U^2 at h
  rw[hX_split,map_add,map_pow] at h
  have hsq:E₁^2=ev^2+(ι (Polynomial.C s))^2*U^2:=by
   dsimp only[E₁]
   rw[add_pow_char _ _ 2,mul_pow]
  dsimp only[T₁]
  linear_combination h-hsq
 change ord x U=ord x f/2
 by_cases hE:E₁=0
 ·have hft:f=T₁:=by rw[hf_eq,hE,zero_pow (by decide:(2:ℕ)≠0),zero_add]
  rw[hft,hT₁_ord]
  omega
 ·have hE2_ne:E₁^2≠0:=pow_ne_zero 2 hE
  have hE2_ord:ord x (E₁^2)=2*ord x E₁:=by rw[ord_pow x hE 2];norm_num
  rcases lt_or_gt_of_ne (show ord x (E₁^2)≠ord x T₁ by omega) with hlt | hgt
  ·have ha:=(uiJ x hE2_ne hT₁_ne hlt).2
   rw[<- hf_eq,hE2_ord] at ha
   omega
  ·have ha:=(uiJ x hT₁_ne hE2_ne hgt).2
   rw[add_comm,<- hf_eq,hT₁_ord] at ha
   omega
theorem uBTf (x:F) {f V P Q yn yd nu gamma G:E}
  (fn:f≠0) (pn:P≠0) (qn:Q≠0) (gn:gamma≠0) (Gn:G≠0)
  (g0:ord x gamma=0) (dy:0<=ord x yd)
  (Peq:P=rationalOdd f*yn^2+V*yd^2)
  (Qeq:Q=gamma^2*V+nu^2*rationalOdd f)
  (Geq:G=gamma*yn+nu*yd)
  (hodd:ord x f % 2≠0):
  min (ord x P) (ord x Q)<=ord x f/2+2*ord x G:=by
 obtain ⟨un,hu⟩:=uBTe x fn hodd
 have hid:rationalOdd f*G^2=gamma^2*P+yd^2*Q:=by
  rw[Peq,Qeq,Geq,add_pow_char _ _ 2,mul_pow,mul_pow]
  linear_combination -(gamma^2*V*yd^2)*CharTwo.two_eq_zero (R:=E)
 have hUG_ne:rationalOdd f*G^2≠0:=mul_ne_zero un (pow_ne_zero 2 Gn)
 have h1:gamma^2*P=0\/ord x P<=ord x (gamma^2*P):=by
  right
  rw[ord_mul x (pow_ne_zero 2 gn) pn,ord_pow x gn,g0]
  omega
 have h2:yd^2*Q=0\/ord x Q<=ord x (yd^2*Q):=by
  by_cases hyn:yd=0
  ·left;rw[hyn,zero_pow (by decide:(2:ℕ)≠0),zero_mul]
  ·right
   rw[ord_mul x (pow_ne_zero 2 hyn) qn,ord_pow x hyn]
   omega
 have hlo:=uhn x (hid ▸ hUG_ne) h1 h2
 rw[<- hid,ord_mul x un (pow_ne_zero 2 Gn),ord_pow x Gn,hu] at hlo
 exact hlo
end GenericOddOrder
section Scalar311
end Scalar311
section NativeGlobal311
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "G" =>FractionRing L[X]
local notation "I" =>BinaryIRSProfile.Index
local notation "jK" =>(algebraMap K L)
local notation "ext" =>(extend jK)
local notation (priority:=high) "X" =>Polynomial.X
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
theorem uCaP {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (qn:q≠0) (Cn:A.discriminant≠0) (x:L)
  (hodd:ord x (ext A.layer.next) % 2≠0):
  min (ord x (ext A.P)) (ord x (ext A.Q)) <=
   ord x (ext A.layer.next)/2+2*ord x (ext (planeMap A.G)):=by
 let V:=rationalEven A.layer.next+planeMap (C A.eta)*planeMap (X:K[X])*rationalOdd A.layer.next
 let f:=ext A.layer.next
 let v:=ext V
 let γ:=ext (planeMap (C A.gamma))
 let y:=ext (planeMap A.layer.num)
 let d:=ext (planeMap A.layer.den)
 let nu:=ext (planeMap A.nu)
 let g:=ext (planeMap A.G)
 have fn:f≠0:=(_root_.map_ne_zero ext).mpr A.layer.next_ne
 obtain ⟨pn,Qn,_,_,_,_⟩:=A.uAtW Cn x
 have gn:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
 have go:ord x γ=0:=uiZ x _
 have dy:0<=ord x d:=by rw[ucj];positivity
 have qN:ext (planeMap q)≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have hGdef:A.G=C A.gamma*A.layer.num+A.nu*A.layer.den:=by
  unfold NativeAlphaData.G alphaG;exact add_comm _ _
 have Gn:g≠0:=by
  intro z
  have hq:ext (planeMap q)=f*g^2:=by
   have hw:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
   simpa only [f,g,map_mul,map_pow] using congrArg ext hw
  rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at hq
  exact qN hq
 have Peq:ext A.P=rationalOdd f*y^2+v*d^2:=by
  have h:A.P=rationalOdd A.layer.next*(planeMap A.layer.num)^2+V*(planeMap A.layer.den)^2:=
   uAVt _ _ _ _
  rw[h,map_add,map_mul,map_mul,map_pow,map_pow]
  change ext (rationalOdd A.layer.next)*y^2+v*d^2=_
  rw[<- uts]
 have Qeq:ext A.Q=γ^2*v+nu^2*rationalOdd f:=by
  have h:A.Q=(planeMap (C A.gamma))^2*V+(planeMap A.nu)^2*rationalOdd A.layer.next:=
   uADl A.loc A.layer.next
  rw[h,map_add,map_mul,map_mul,map_pow,map_pow]
  change γ^2*v+nu^2*ext (rationalOdd A.layer.next)=_
  rw[<- uts]
 have Geq:g=γ*y+nu*d:=by
  simpa only [g,γ,y,nu,d,map_add,map_mul] using congrArg (fun u=>ext (planeMap u)) hGdef
 exact uBTf x fn pn Qn gn Gn go dy Peq Qeq Geq hodd
end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.ujB
namespace ProximityPrize.SubmissionBinaryLower.uxZ
open Polynomial ubl ubY ubQ ucb
open ucB ucP ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
section NativeGlobal311
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "G" =>FractionRing L[X]
local notation "I" =>BinaryIRSProfile.Index
local notation "jK" =>(algebraMap K L)
local notation "ext" =>(extend jK)
local notation (priority:=high) "X" =>Polynomial.X
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z =>pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z =>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
private theorem uBOQ {a b Q M k u V:G} (x:L) (e m i c:ℤ)
  (bn:b≠0) (me:ord x M=e) (site:i=0\/i=1) (cs:c=0\/c=1)
  (a0:0<= ord x a) (bH: -i<= ord x b-e)
  (ab:ord x a+ord x b=ord x M+2*ord x Q)
  (m0:0<= m) (mC:m+4*c<=2*ord x Q)
  (kC:2*((m+1)/2)-2*i+4*c<= ord x k)
  (uC: -ord x u<= max 0 (2*m-ord x Q)+2*i)
  (deep:0< m-> V≠0/\ord x V=e-i-m)
  (bd:rationalDerivative (b*V)=0\/2*(e-i)<= ord x (rationalDerivative (b*V))):
  6*c<= ord x k+ord x u+ord x Q+4*i/\
   5*c+ord x a%2<= ord x k+ord x u+ord x Q+5*i/\
   6*c<= ord x u+3*ord x Q+2*i/\
   5*c+ord x a%2<= ord x u+3*ord x Q+3*i:=by
 have h:6*c<= ord x k+ord x u+ord x Q+4*i:=by
  clear*-mC kC uC m0 cs;omega
 have h₃:6*c<= ord x u+3*ord x Q+2*i:=by
  clear*-mC uC m0 cs;omega
 have impossible (ii:i=0) (ao:ord x a%2=1) (mm:m=2*ord x Q) (mp:0< m):False:=by
  obtain ⟨vn,vo⟩:=deep mp
  have bv:ord x (b*V)=2*e-ord x a:=by
   rw[ord_mul x bn vn]
   linarith only[ii,mm,vo,ab,me]
  obtain ⟨nd,od⟩:=uq2 x (mul_ne_zero bn vn)
   (by clear*-ao bv;omega)
  have cb:=bd.resolve_left nd
  clear*-cb od ii a0 bv;omega
 have outside:¬ (i=0/\ord x a%2=1/\m=2*ord x Q/\0< m):=fun h =>impossible h.1 h.2.1 h.2.2.1 h.2.2.2
 refine ⟨h,?_,h₃,?_⟩
 ·clear*-mC kC uC m0 cs site h ab me a0 bH outside;omega
 ·clear*-mC uC m0 cs site h₃ ab me a0 bH outside;omega
private theorem zmX {a b Q M k u V:G} (x:L) (e m i c:ℤ)
  (an:a≠0) (bn:b≠0) (qn:Q≠0)
  (site:i=0\/i=1) (cs:c=0\/c=1) (ec:c=0/\e=i\/e=1/\i=0)
  (me:ord x M=e) (bH:e-i+2*c<=ord x b)
  (ab:ord x a+ord x b=ord x M+2*ord x Q)
  (m0:0<=m) (mC:m+4*c<=2*ord x Q)
  (kC:2*((m+1)/2)-2*i+4*c<=ord x k)
  (uC:-ord x u<= max 0 (2*m-ord x Q)+2*i)
  (deep:0<m->V≠0/\ord x V=e-i-m)
  (identity:Q^2*V=a*rationalDerivative (b*V)+b*rationalDerivative (a*V))
  (ad:rationalDerivative (a*V)=0\/2*c<=ord x (rationalDerivative (a*V)))
  (bd:rationalDerivative (b*V)=0\/2*(e-i)+2*c<=ord x (rationalDerivative (b*V))):
  let delta:=ord x u+3*ord x Q+2*i-6*c
  4*c-2*i<=ord x k/\2*c<=ord x Q/\ord x a<=2*ord x Q+i-2*c/\
  (2*ord x Q<=delta+4*c\/2*ord x Q-ord x a<=delta/2+c\/ord x a<=delta/2):=by
 dsimp only
 refine ⟨by omega,by omega,by omega,?_⟩
 let delta:=ord x u+3*ord x Q+2*i-6*c
 by_cases small:2*ord x Q<=delta+4*c
 ·exact Or.inl small
 right
 have dp:0<=delta:=by unfold delta;clear*-m0 mC uC cs;omega
 have mpos:0<m:=by unfold delta at small;clear*-small uC m0 mC cs;omega
 have mlo:2*ord x Q-3*c-delta/2<=m:=by
  unfold delta at small ⊢
  clear*-small uC m0 mC cs
  omega
 obtain ⟨vn,vo⟩:=deep mpos
 have qv:Q^2*V≠0:=mul_ne_zero (pow_ne_zero _ qn) vn
 have low:min (ord x a+2*(e-i)+2*c) (ord x b+2*c)<=ord x (Q^2*V):=by
  by_cases az:rationalDerivative (a*V)=0
  ·have bz:rationalDerivative (b*V)≠0:=by
    intro bz
    rw[identity,az,bz,mul_zero,mul_zero,zero_add] at qv
    exact qv rfl
   rw[identity,az,mul_zero,add_zero,ord_mul x an bz]
   exact (min_le_left _ _).trans (by linarith only[bd.resolve_left bz])
  by_cases bz:rationalDerivative (b*V)=0
  ·rw[identity,bz,mul_zero,zero_add,ord_mul x bn az]
   exact (min_le_right _ _).trans (by linarith only[ad.resolve_left az])
  have tri:=ulG x (mul_ne_zero an bz) (mul_ne_zero bn az) (identity ▸ qv)
  rw[ord_mul x an bz,ord_mul x bn az] at tri
  rw[identity]
  exact (min_le_min (by linarith only[bd.resolve_left bz]) (by linarith only[ad.resolve_left az])).trans tri
 rw[ord_mul x (pow_ne_zero _ qn) vn,ord_pow x qn,vo] at low
 have mm:=min_choice (ord x a+2*(e-i)+2*c) (ord x b+2*c)
 change 2*ord x Q-ord x a<=delta/2+c\/ord x a<=delta/2
 rcases mm with mm|mm<;>rw[mm] at low<;>rcases ec with hc|hc<;>omega
theorem zR1 {D:ubN} {s:ubh D} {p q r:K[X]}
  (d:NativeNonzeroSquareData s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (cap:∀ i,D.k i<=3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  let k:=ext (udG p q r)
  let u:=ext (ud5 s q r)
  let Q:=ext (planeMap q)
  let a:=ext (planeMap (D.gj 2))
  let i:=ucY D x
  let c:=udQ D x
  (6*c<= ord x k+ord x u+ord x Q+4*i/\
   5*c+ord x a%2<= ord x k+ord x u+ord x Q+5*i/\
   6*c<= ord x u+3*ord x Q+2*i/\
   5*c+ord x a%2<= ord x u+3*ord x Q+3*i)/\
  (let delta:=ord x u+3*ord x Q+2*i-6*c
   4*c-2*i<=ord x k/\2*c<=ord x Q/\ord x a<=2*ord x Q+i-2*c/\
   (2*ord x Q<=delta+4*c\/2*ord x Q-ord x a<=delta/2+c\/ord x a<=delta/2)):=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let M:=ext (planeMap Ndom)
 let v:=ext (planeValue s)
 let P₀:=ext (planeMap p)
 let Q₀:=ext (planeMap q)
 let B₀:=ext (planeMap r)
 let k:=ext (udG p q r)
 let u:=ext (ud5 s q r)
 let i₀:=ucY D x
 let c₀:=udQ D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have qN:Q₀≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
 have uN:u≠0:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r q2 r2)
 let l:=ext (planeMap (C (Ndom.coeff 1)))
 have ln:l≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have lc:ord x l=0:=uiZ x _
 have ab:l*(a*b)=M*Q₀^2:=by
  simpa only [l,a,b,M,Q₀,map_mul,map_pow] using congrArg (fun z =>ext (planeMap z)) d.q_square
 have abOrd:=congrArg (ord x) ab
 rw[ord_mul x ln (mul_ne_zero aN bN),lc,zero_add,ord_mul x aN bN,
  ord_mul x mN (pow_ne_zero 2 qN),ord_pow x qN] at abOrd
 change ord x a+ord x b=ord x M+2*ord x Q₀ at abOrd
 have cs:c₀=0\/c₀=1:=by unfold c₀ udQ;split<;>simp
 have det:M ^ 2*k=P₀ ^ 2+Q₀*B₀:=by
  have h:(planeMap Ndom) ^ 2*udG p q r=(planeMap p) ^ 2+planeMap q*planeMap r:=by
   unfold udG
   rw[mul_comm ((planeMap Ndom) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P₀,Q₀,B₀,map_mul,map_pow,map_add] using congrArg ext h
 have quo:M ^ 2*u=B₀+Q₀*v ^ 2:=by
  have h:(planeMap Ndom) ^ 2*ud5 s q r=planeMap r+planeMap q*(planeValue s) ^ 2:=by
   unfold ud5
   rw[mul_comm ((planeMap Ndom) ^ 2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,u,B₀,Q₀,v,map_mul,map_pow,map_add] using congrArg ext h
 have poll (p:K[X]):0<=ord x (ext (planeMap p)):=by rw[ucj];positivity
 have a0:0<=ord x a:=poll _
 have b0:0<=ord x b:=poll _
 let shiftedV (y:K):=ext (planeValue s+planeMap (C y))
 have did (y:K):Q₀^2*shiftedV y =
     a*rationalDerivative (b*shiftedV y)+b*rationalDerivative (a*shiftedV y):=by
  simpa only [Q₀,a,b,shiftedV,map_mul,map_add,map_pow,<- uh8] using
    congrArg ext (uAiy s q q2 y)
 let shiftedP (y:K):=ext (planeMap (p+q*C y))
 let shiftedR (y:K):=ext (planeMap (r+q*(C y) ^ 2))
 have off (e:ℤ) (me:ord x M=e) (low:i₀=e) (site:e=0\/e=1) (credit:c₀=0):
   (6*c₀<= ord x k+ord x u+ord x Q₀+4*i₀/\
   5*c₀+ord x a%2<= ord x k+ord x u+ord x Q₀+5*i₀/\
   6*c₀<= ord x u+3*ord x Q₀+2*i₀/\
   5*c₀+ord x a%2<= ord x u+3*ord x Q₀+3*i₀)/\
   (let delta:=ord x u+3*ord x Q₀+2*i₀-6*c₀
    4*c₀-2*i₀<=ord x k/\2*c₀<=ord x Q₀/\ord x a<=2*ord x Q₀+i₀-2*c₀/\
    (2*ord x Q₀<=delta+4*c₀\/2*ord x Q₀-ord x a<=delta/2+c₀\/ord x a<=delta/2)):=by
  have Pv:0<=ord x (P₀ ^ 2*v):=umt s 2 0 p p2 x
  have Qv:0<=ord x (Q₀ ^ 2*v):=umt s 2 1 q q2 x
  have Bv:0<=ord x (B₀ ^ 2*v):=umt s 1 0 r r2 x
  obtain ⟨m,m0,mC,kC,uC,_,_,deep⟩:=uAZb (p:=P₀) (q:=Q₀) (r:=B₀) (V:=v)
   (M:=M) (k:=k) (U:=u) x qN mN kN uN det quo e me (poll _) (poll _) (poll _) Pv Qv Bv
  have bd:=u1m s 1 x
  have ad:=u1m s 2 x
  have hd:=did 0
  rw[show shiftedV 0=v from by simp[shiftedV,v]] at hd
  rw[credit,low]
  refine ⟨uBOQ (a:=a) (Q:=Q₀) (k:=k) (u:=u) (V:=v) x e m e 0
   bN me site (Or.inl rfl) a0 (by linarith only[b0]) abOrd m0
   (by simpa using mC) (by simpa using kC) uC
   (by simpa only [sub_self,zero_sub] using deep) (Or.inr (by rw[sub_self,mul_zero];exact bd)),?_⟩
  exact zmX x e m e 0 aN bN qN site (Or.inl rfl) (Or.inl ⟨rfl,rfl⟩)
   me (by simpa using b0) abOrd m0 (by simpa using mC) (by simpa using kC) uC (by simpa only [sub_self,zero_sub] using deep) hd
   (Or.inr (by simpa only [mul_zero] using ad)) (Or.inr (by simpa only [sub_self,mul_zero,zero_add] using bd))
 by_cases loc:∃ j:I,x=jK (BinaryIRSProfile.domain j)
 ·obtain ⟨j,ix⟩:=loc
  have me:ord x M=1:=ulo x ⟨j,ix⟩
  have cr:=upg D j x ix
  by_cases hi:2<=D.k j
  ·have low:i₀=0:=by
    unfold i₀ ucY
    apply if_neg
    intro hx
    obtain ⟨i,mi,h⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain i)=x at h
    have ij:=BinaryIRSProfile.domain.injective ((jK).injective (h.trans ix))
    have bad:=(Finset.mem_filter.mp mi).2
    rw[ij] at bad;omega
   let y:=D.y j
   let yy:=ext (planeMap (C y))
   have vY:shiftedV y=v+yy:=by simp only[shiftedV,v,yy,map_add]
   have pY:shiftedP y=P₀+Q₀*yy:=by simp only[shiftedP,P₀,Q₀,yy,map_add,map_mul]
   have rY:shiftedR y=B₀+Q₀*yy ^ 2:=by simp only[shiftedR,B₀,Q₀,yy,map_add,map_mul,map_pow]
   obtain ⟨_,e₂,e₃⟩:=uuy Q₀ P₀ B₀ v yy
   have dY:M ^ 2*k=(shiftedP y) ^ 2+Q₀*shiftedR y:=by rw[pY,rY,e₂];exact det
   have uY:M ^ 2*u=shiftedR y+Q₀*(shiftedV y) ^ 2:=by rw[vY,rY,e₃];exact quo
   have credit:c₀=(if D.k j=3 then 1 else 0):=cr
   have c0:0 <= c₀:=by rw[credit];split<;>omega
   have co:=uADj s j hi (cap j) (primitive j) bn p q r qn p2 q2 r2 x ix
   have co':(shiftedP y=0\/1+2*c₀<=ord x (shiftedP y))/\2*c₀<=ord x Q₀/\
     (shiftedR y=0\/2+2*c₀<=ord x (shiftedR y))/\
     (shiftedV y≠0-> ord x (shiftedV y)<=0->
      (shiftedP y=0\/3+4*c₀<=2*ord x (shiftedP y)+ord x (shiftedV y))/\
      1+4*c₀<=2*ord x Q₀+ord x (shiftedV y)/\
       (shiftedR y=0\/5+4*c₀<=2*ord x (shiftedR y)+ord x (shiftedV y))):=by
    rw[credit];exact co
   obtain ⟨pC,qC,rC,mix⟩:=co'
   obtain ⟨m,m0,mC,kC,uC,_,_,deep⟩:=uADn (p:=shiftedP y) (q:=Q₀)
    (r:=shiftedR y) (V:=shiftedV y) (M:=M) (k:=k) (U:=u)
    x qN mN kN uN dY uY me c₀ c0 pC qC rC mix
   have b1:1<=ord x b:=by
    dsimp only[b]
    rw[ix,ucj,<- eq_rootMultiplicity_map (jK).injective]
    have d:=(rootMultiplicity_pos bn).mpr (upT j hi)
    omega
   obtain ⟨ad,bd⟩:=u4x s j (cap j)
   have ad':rationalDerivative (a*shiftedV y)=0\/2*c₀<=ord x (rationalDerivative (a*shiftedV y)):=by
    dsimp only[a,shiftedV]
    rw[<- map_mul,uh8,ix]
    have d:(2:ℤ)*c₀<=↑(2*D.k j-4:ℕ):=by rw[credit];split<;>omega
    exact uqD _ _ _ (ad.imp_right (d.trans ·))
   have bd':rationalDerivative (b*shiftedV y)=0\/2+2*c₀<=ord x (rationalDerivative (b*shiftedV y)):=by
    dsimp only[b,shiftedV]
    rw[<- map_mul,uh8,ix]
    have d:(2:ℤ)+2*c₀<=↑(2*D.k j-2:ℕ):=by rw[credit];split<;>omega
    exact uqD _ _ _ (bd.imp_right (d.trans ·))
   have b3:1+2*c₀<=ord x b:=by
    dsimp only[b]
    rw[ix,ucj,<- eq_rootMultiplicity_map (jK).injective]
    have h:2*D.k j-3<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain j):=
     (le_rootMultiplicity_iff bn).mpr (ujA.ul2 j)
    rw[credit];split<;>omega
   refine ⟨uBOQ (a:=a) (Q:=Q₀) (k:=k) (u:=u) (V:=shiftedV y) x 1 m i₀ c₀
    bN me (Or.inl low) cs a0 (by rw[low];linarith only[b1]) abOrd m0 mC
    (by simpa only [low,mul_zero,sub_zero] using kC)
    (by simpa only [low,mul_zero,add_zero] using uC)
    (by simpa only [low,sub_zero] using deep) (by rw[low];exact bd'.imp_right (by omega)),?_⟩
   exact zmX x 1 m i₀ c₀ aN bN qN (Or.inl low) cs (Or.inr ⟨rfl,low⟩) me
    (by rw[low];simpa using b3) abOrd m0 mC
    (by simpa only[low,mul_zero,sub_zero] using kC)
    (by simpa only[low,mul_zero,add_zero] using uC)
    (by simpa only[low,sub_zero] using deep) (did y)
    ad' (by rw[low];simpa using bd')
  ·have low:i₀=1:=by
    unfold i₀ ucY
    apply if_pos
    exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   have credit:c₀=0:=by rw[show c₀=udQ D x from rfl,cr,if_neg (by omega)]
   exact off 1 me low (Or.inr rfl) credit
 ·have me:ord x M=0:=usX x loc
  have low:i₀=0:=by
   unfold i₀ ucY
   apply if_neg
   intro h
   obtain ⟨i,_,e⟩:=Finset.mem_map.mp h
   exact loc ⟨i,e.symm⟩
  exact off 0 me low (Or.inl rfl) (u6F D x loc)
theorem uBOR {D:ubN} {s:ubh D} {p q r:K[X]}
  (d:NativeNonzeroSquareData s p q r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (cap:∀ i,D.k i<=3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  let k:=ext (udG p q r)
  let u:=ext (ud5 s q r)
  let Q:=ext (planeMap q)
  let a:=ext (planeMap (D.gj 2))
  let i:=ucY D x
  let c:=udQ D x
  6*c<= ord x k+ord x u+ord x Q+4*i/\
   5*c+ord x a%2<= ord x k+ord x u+ord x Q+5*i/\
   6*c<= ord x u+3*ord x Q+2*i/\
   5*c+ord x a%2<= ord x u+3*ord x Q+3*i:=by
 exact (zR1 d p0 bn qn p2 q2 r2 cap primitive x).1
end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.uxZ
end
