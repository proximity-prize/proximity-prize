import ProximityPrize.SubmissionBinaryLower.SquareH3P0
import ProximityPrize.SubmissionBinaryLower.SquareH3P1
import ProximityPrize.SubmissionBinaryLower.SquareH3P2
import ProximityPrize.SubmissionBinaryLower.SquareH3P3
import ProximityPrize.SubmissionBinaryLower.SquareH3P4
import ProximityPrize.SubmissionBinaryLower.SquareH3P5
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
theorem alwaysFlat {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2] (v:FractionRing F[X]):
 rationalDerivative (rationalDerivative v)=0:=by
 obtain ⟨p,q,hq,eq⟩:=IsFractionRing.div_surjective F[X] v
 have z:algebraMap F[X] (FractionRing F[X]) q≠0:=by
  intro h;apply nonZeroDivisors.ne_zero hq
  exact (IsFractionRing.injective F[X] (FractionRing F[X])) (by simpa using h)
 rw[<-eq,uv8 _ _ z,uv7 _ _ (pow_ne_zero 2 z),uhJ,ufU,uby.ukK]
 simp
end ProximityPrize.SubmissionBinaryLower.ubQ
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
 4*spatialDegree (rationalDerivative d.root)<=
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
 8*spatialDegree (rationalDerivative y₀)-4*spatialDegree d.o<=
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
  0<=-a+o-2*p+2*v-4*i+16*l+2*j+h+a%2+2*(max (dd-dd%2) (min (bb-bb%2) (xx-xx%2))-dd):=by
 have subh:k+2*o+2*v<=h\/2*a+4*p<=h\/2*a+2*p+o+2*r+v<=h:=by clear*-ak am;omega
 have jn:0<=j:=by clear*-credit;omega
 suffices (a/2+v/2)%2<=-(a/2)+o/2-p+v-2*i+8*l+h/2\/
  ((a/2+v/2)%2<=-(a/2)-o/2-v-2*i+8*l+2*(h/2)/\
   (a/2+v/2)%2<=a-a/2-o/2-v-2*i+8*l+2*p+h/2) by
  clear*-this ev oEven he jn
  dsimp only
  omega
 rcases subh with g|g|g
 ·clear*-g one ab aj hk fj hq qord ai al v0 ht ek keep71 ho lo sub hv ev he oEven ha
  by_contra! no
  have nt:-(a/2)+o/2-p+v-2*i+8*l+h/2<=0:=by clear*-no;omega
  have ny:-(a/2)-o/2-v-2*i+8*l+2*(h/2)<=0\/a-a/2-o/2-v-2*i+8*l+2*p+h/2<=0:=by clear*-no;omega
  suffices a/2=0/\v/2=-2*l/\0<=-(a/2)-o/2-v-2*i+8*l+2*(h/2) by
   clear*-this no ha ev oEven he sub lo ht g
   rcases lo with rfl|rfl<;>omega
  clear no
  rw[min_le_iff] at ai al
  have small:a<=3:=by rcases lo with rfl|rfl<;>omega
  have vl:-4*l<=v:=by clear*-small hv ev one;omega
  by_cases gg:k=-2*l<;>rcases lo with rfl|rfl<;>by_cases g1:a<=1<;>omega
 ·clear*-g ht ev ho ha lo sub hv he oEven
  rcases lo with rfl|rfl<;>omega
 ·clear*-g one ho ek fj v0 ab aj oEven ht hk keep71 hq ha lo sub hv he ev
  by_contra! no
  have nt:-(a/2)+o/2-p+v-2*i+8*l+h/2<=0:=by clear*-no;omega
  have ny:-(a/2)-o/2-v-2*i+8*l+2*(h/2)<=0\/a-a/2-o/2-v-2*i+8*l+2*p+h/2<=0:=by clear*-no;omega
  suffices a/2=0/\v/2=-2*l/\0<=-(a/2)+o/2-p+v-2*i+8*l+h/2 by
   clear*-this no ha ev oEven he sub lo ht g
   rcases lo with rfl|rfl<;>omega
  clear no
  rw[min_le_iff] at ab aj
  have small:a<=3:=by rcases lo with rfl|rfl<;>omega
  have vl:-4*l<=v:=by clear*-small hv ev one;omega
  by_cases gg:k=-2*l<;>rcases lo with rfl|rfl<;>by_cases g1:a<=1<;>omega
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
 have rare:a=3/\p=0/\r=-2:=by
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
 (reg:i=1->a=1->v=-4->0<=r)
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
 have pat:(a=1/\r=1/\(v=4/\l=0\/v=0/\l=0\/v=-4/\l=1))\/(a=3/\r=-1/\v=-4/\l=1):=by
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
 (reg:i=1->a=1->v=-4->0<=r)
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
 (p:a≠0->spatialDegree a<=i) (q:b≠0->spatialDegree b<=j)
 (r:c≠0->spatialDegree c<=k):
 spatialDegree (a+b+c)<=i\/spatialDegree (a+b+c)<=j\/spatialDegree (a+b+c)<=k:=by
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
  linear_combination key+(d.k+d.lam*d.a^2*d.R^4)*CharTwo.two_eq_zero (R:=E)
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
open SquareH3
namespace Data
variable (d:Data)
def wz4 (a k v r q i l:ℤ):Prop:=
 let f:=max 0 (-(a+2*r))
 (2*f<=k+4/\f<=1+q)/\
 (i=1->v< -4->-2<=v+f)/\(l=1->0<f->-3<=v+f)
theorem TriProof (a b c:ℤ) (hh:min a b<=c/\min c b<=a/\min c a<=b):PlaceWP.tri a b c:=by
 unfold PlaceWP.tri
 omega
theorem Dpar (x:L) {v:E} (dn:rationalDerivative v≠0):
 atX x (rationalDerivative v)%2=0:=wgE x dn (alwaysFlat v)
theorem Dodd (x:L) {v:E} (vn:v≠0) (o:atX x v%2=1):
 atX x (rationalDerivative v)=atX x v-1:=by
 have h:=(uq2 x (wg3 vn) o).2
 rw[uh8] at h
 exact h
theorem Dmin (x:L) {v u:E} (vn:v≠0) (un:u≠0) (eq:rationalDerivative v=rationalDerivative u)
 (nz:rationalDerivative v≠0):
 atX x v-1<=atX x (rationalDerivative v)/\atX x u-1<=atX x (rationalDerivative v):=by
 have p:=zls x vn nz
 have q:=zls x un (by rwa[<-eq])
 rw[<-eq] at q;omega
theorem GEzero (x:L) (a₀ y₀ z₀ X₀ u₀:E) (an:a₀≠0) (yn:y₀≠0) (zn:z₀≠0) (xn:X₀≠0) (un:u₀≠0)
 (eq:X₀=a₀*z₀^4+y₀*(y₀+z₀^2)) (uu:u₀=y₀+z₀^2) (dn:rationalDerivative a₀≠0):
 atX x X₀-1<=atX x (rationalDerivative a₀)+4*atX x z₀\/
 (atX x y₀-1<=atX x (rationalDerivative a₀)+2*atX x z₀/\
  atX x u₀-1<=atX x (rationalDerivative a₀)+2*atX x z₀):=by
 have e:=HRoots.chain rationalDerivative ufR ugO y₀ z₀ a₀ X₀ eq
 have k:rationalDerivative a₀*z₀^4=rationalDerivative X₀+rationalDerivative y₀*z₀^2:=by
  rw[e,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have au:rationalDerivative y₀=rationalDerivative u₀:=by rw[uu,ufR,uhJ,add_zero]
 have f:=mul_ne_zero dn (pow_ne_zero 4 zn)
 have lo:min (atX x X₀-1) (max (atX x y₀-1) (atX x u₀-1)+2*atX x z₀)<=atX x (rationalDerivative a₀*z₀^4):=by
  unfold atX
  rw[k,map_add]
  apply uhn x (by rw[<-map_add,<-k];exact wg3 f)
  ·by_cases z:rationalDerivative X₀=0
   ·left;rw[z,map_zero]
   right
   have h:=zls x xn z
   unfold atX at h;omega
  ·by_cases z:rationalDerivative y₀=0
   ·left;rw[z,zero_mul,map_zero]
   right
   have h:=Dmin x yn un au z
   rw[map_mul,map_pow,ord_mul x (wg3 z) (pow_ne_zero _ (wg3 zn)),ord_pow x (wg3 zn)]
   norm_num only [Nat.cast_ofNat];unfold atX at h;omega
 rw[zln x dn (pow_ne_zero _ zn),zlp x zn] at lo
 norm_num only [Nat.cast_ofNat] at lo
 omega
theorem GEone (x:L) (a₀ y₀ z₀ X₀ u₀:E) (yn:y₀≠0) (zn:z₀≠0) (xn:X₀≠0) (un:u₀≠0)
 (eq:X₀=a₀*z₀^4+y₀*(y₀+z₀^2)) (uu:u₀=y₀+z₀^2) (df:rationalDerivative a₀=0) (dn:rationalDerivative y₀≠0):
 atX x y₀-1<=atX x (rationalDerivative y₀)/\atX x u₀-1<=atX x (rationalDerivative y₀)/\
 atX x X₀-1<=atX x (rationalDerivative y₀)+2*atX x z₀:=by
 have e:=HRoots.chain rationalDerivative ufR ugO y₀ z₀ a₀ X₀ eq
 rw[df,zero_mul,zero_add] at e
 have c:=Dmin x yn un (by rw[uu,ufR,uhJ,add_zero]) dn
 have q:=zls x xn (by rw[e];exact mul_ne_zero dn (pow_ne_zero 2 zn))
 rw[e,zln x dn (pow_ne_zero _ zn),zlp x zn] at q
 norm_num only [Nat.cast_ofNat] at q
 omega
theorem flatQuot {z w:E} (nz:w≠0) (f:rationalDerivative z=0) (g:rationalDerivative w=0):
 rationalDerivative (z/w)=0:=by rw[uv7 _ _ nz,f,g];simp
theorem roots {g c e w:E} (gd:rationalDerivative g=0)
 (kd:rationalDerivative d.k=0) (fl:rationalDerivative (d.R*d.T)=0)
 (ap:rationalDerivative (d.a*d.P)=0) (cr:rationalDerivative (c*d.R)=0)
 (ef:rationalDerivative e=0) (wf:rationalDerivative w=0) :
 (∃a₀,g*d.a*d.T/d.o=a₀^2)/\(∃x₀,c/(d.T*d.o)=x₀^2)/\
 (∃y₀,e/d.o=y₀^2)/\(∃z₀,w=z₀^2):=by
 have atF:rationalDerivative (d.a*d.T)=0:=by
  have t:=flatQuot d.kn ap kd
  rw[show d.a*d.P/d.k=d.a*d.T by unfold P;have nn:=d.kn;field_simp] at t
  exact t
 have ctF:rationalDerivative (c/d.T)=0:=by
  have t:=flatQuot (mul_ne_zero d.rn d.tn) cr fl
  rw[show c*d.R/(d.R*d.T)=c/d.T by have nn:=d.rn;have nt:=d.tn;field_simp] at t
  exact t
 refine ⟨(uh9 _).mp (flatQuot d.onz ?_ d.od),(uh9 _).mp ?_,
  (uh9 _).mp (flatQuot d.onz ef d.od),(uh9 _).mp wf⟩
 ·rw[mul_assoc,ugO,gd,atF];ring
 ·rw[show c/(d.T*d.o)=c/d.T/d.o by ring];exact flatQuot d.onz ctF d.od
theorem plusBound {a b:E} (n:a+b≠0) (u:ℤ) (p:a≠0->spatialDegree a<=u)
 (q:b≠0->spatialDegree b<=u):spatialDegree (a+b)<=u:=by
 by_cases h:a=0
 ·rw[h,zero_add] at n ⊢;exact q n
 by_cases z:b=0
 ·rw[z,add_zero] at n ⊢;exact p n
 exact (ukm n).trans (max_le (p h) (q z))
theorem alphaBound {a₀ x₀ y₀ z₀:E} (zn:z₀≠0)
 (eq:x₀=a₀*z₀^4+y₀*(y₀+z₀^2)) (dn:rationalDerivative a₀≠0)
 (zdeg:spatialDegree z₀=131072) (limit:ℤ)
 (growth:4*spatialDegree x₀-4<=limit+1048576)
 (bill:rationalDerivative y₀≠0->4*spatialDegree (rationalDerivative y₀)<=limit):
 4*spatialDegree (rationalDerivative a₀)<=limit-1048576:=by
 have e:=HRoots.chain rationalDerivative ufR ugO y₀ z₀ a₀ x₀ eq
 have k:rationalDerivative a₀*z₀^4=rationalDerivative x₀+rationalDerivative y₀*z₀^2:=by
  rw[e,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have hn:=mul_ne_zero dn (pow_ne_zero 4 zn)
 have z:=plusBound (k ▸ hn:rationalDerivative x₀+rationalDerivative y₀*z₀^2≠0)
  ((limit+1048576)/4) (fun b=>by have j:=ujh x₀ b;omega) (fun b=>by
   have yy:=left_ne_zero_of_mul b
   rw[uc8 yy (pow_ne_zero _ zn),udA zn,zdeg]
   have h:=bill yy;norm_num;omega)
 rw[<-k,uc8 dn (pow_ne_zero _ zn),udA zn,zdeg] at z
 norm_num only [Nat.cast_ofNat] at z
 omega
theorem liveBill {dd hh mm rr:E} (dn:dd≠0) (hn:hh≠0)
 (df:rationalDerivative dd≠0) (mf:rationalDerivative mm=0)
 (am:hh=1/dd+mm*dd+rr*dd) (limit:ℤ)
 (hhcap:rationalDerivative hh≠0->4*spatialDegree (rationalDerivative hh)+4*spatialDegree dd-4*spatialDegree hh<=limit)
 (rrcap:rationalDerivative rr≠0->4*spatialDegree (rationalDerivative rr)+8*spatialDegree dd-4*spatialDegree hh<=limit):
 4*spatialDegree (rationalDerivative dd)<=limit:=by
 have e:=HRoots.live rationalDerivative ufR ugO dd hh mm rr dn mf am
 have ne:=mul_ne_zero hn df
 rw[e] at ne
 have h:=plusBound (left_ne_zero_of_mul ne) ((limit+4*spatialDegree hh-4*spatialDegree dd)/4)
  (fun nn=>by have h:=hhcap nn;omega) (fun nn=>by
   have rr':=left_ne_zero_of_mul nn
   rw[uc8 rr' dn];have p:=rrcap rr';omega)
 have t:=congrArg spatialDegree e
 rw[uc8 hn df,uc8 (left_ne_zero_of_mul ne) dn] at t
 omega
theorem bill8 (z:E) (df:rationalDerivative z≠0) (low high:K[X])
 (dec:Ndom=low+high^16) (size:low.natDegree<16)
 (lim:ℤ) (lim0:15<=lim) (nz:z^8+planeMap Ndom≠0)
 (price:spatialDegree (z^8+planeMap Ndom)<=lim) :
 8*spatialDegree (rationalDerivative z)<=lim:=by
 let w:=z+(planeMap high)^2
 have diff:rationalDerivative w=rationalDerivative z:=by unfold w;rw[ufR,uhJ,add_zero]
 have wn:w≠0:=by
  intro u
  have zz:rationalDerivative (0:E)=0:=by rw[<-map_zero (algebraMap K[X] E),ufU,derivative_zero,map_zero]
  apply df;rw[<-diff,u,zz]
 have eq:w^8=z^8+planeMap Ndom+planeMap low:=by
  have fr:(z+(planeMap high)^2)^8=z^8+((planeMap high)^2)^8:=by
   rw[show (8:ℕ)=2^3 by decide,add_pow_char_pow _ _ 2 3]
  unfold w
  rw[fr,<-pow_mul,dec,map_add,map_pow,add_assoc,add_comm (planeMap low),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have h:=plusBound (eq ▸ pow_ne_zero 8 wn:z^8+planeMap Ndom+planeMap low≠0) lim (fun _=>price)
  (fun _=>by rw[spatialDegree_algebraMap];omega)
 rw[<-eq,udA wn] at h
 have u:=ujh w (by rwa[diff])
 rw[diff] at u
 norm_num only [Nat.cast_ofNat] at h;omega
theorem bill16 (z:E) (df:rationalDerivative z≠0) (low high:K[X])
 (dec:Ndom=low+high^32) (size:low.natDegree<32)
 (lim:ℤ) (lim0:31<=lim) (nz:z^16+planeMap Ndom≠0)
 (price:spatialDegree (z^16+planeMap Ndom)<=lim) :
 16*spatialDegree (rationalDerivative z)<=lim:=by
 let w:=z+(planeMap high)^2
 have diff:rationalDerivative w=rationalDerivative z:=by unfold w;rw[ufR,uhJ,add_zero]
 have wn:w≠0:=by
  intro u
  have zz:rationalDerivative (0:E)=0:=by rw[<-map_zero (algebraMap K[X] E),ufU,derivative_zero,map_zero]
  apply df;rw[<-diff,u,zz]
 have eq:w^16=z^16+planeMap Ndom+planeMap low:=by
  have fr:(z+(planeMap high)^2)^16=z^16+((planeMap high)^2)^16:=by
   rw[show (16:ℕ)=2^4 by decide,add_pow_char_pow _ _ 2 4]
  unfold w
  rw[fr,<-pow_mul,dec,map_add,map_pow,add_assoc,add_comm (planeMap low),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have h:=plusBound (eq ▸ pow_ne_zero 16 wn:z^16+planeMap Ndom+planeMap low≠0) lim (fun _=>price)
  (fun _=>by rw[spatialDegree_algebraMap];omega)
 rw[<-eq,udA wn] at h
 have u:=ujh w (by rwa[diff])
 rw[diff] at u
 norm_num only [Nat.cast_ofNat] at h;omega
section
open ub2 ucn ubi udk uef uby ueD
theorem denomOrder (D:ubN) (x:L) (bn:D.gj 1≠0):
 atX x (planeMap (D.gj 2))-ucY D x<=atX x (planeMap (D.gj 2*D.gj 1)/planeMap Ndom):=by
 have vn:=vnode jK x
 have nv:=vnn jK x (D.gj 1)
 have div:v4 jK x Ndom<=v4 jK x (D.gj 1)+ucY D x:=by
  by_cases z:0<v4 jK x Ndom
  ·rw[uAXz] at z
   obtain ⟨j,hj,hx⟩:=vloc jK x z
   by_cases hj:D.k j<2
   ·have low:ucY D x=1:=by
     apply if_pos
     exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,hx.symm⟩
    omega
   have e:(Polynomial.X-C (BinaryIRSProfile.domain j))∣D.gj 1:=by
    simpa only [pow_one] using (pow_dvd_pow (Polynomial.X-C (BinaryIRSProfile.domain j)) (by omega:1<=2*D.k j-3)).trans
     (ujA.ul2 (D:=D) j)
   have b1:0<v4 jK x (D.gj 1):=by
    apply (vroot _ _ bn).mpr
    rw[hx,veval,show (D.gj 1).eval _=0 from dvd_iff_isRoot.mp e,map_zero]
   unfold ucY;split <;> omega
  unfold ucY;split <;> omega
 rw[zlq x (nz _ (mul_ne_zero D.ucc bn)) Mn,map_mul,zln x (nz _ D.ucc) (nz _ bn)]
 unfold atX
 rw[ucj,ucj,ucj]
 change v4 jK x (D.gj 2)-ucY D x<=v4 jK x (D.gj 2)+v4 jK x (D.gj 1)-v4 jK x Ndom
 omega
theorem hit (D:ubN) (x:L) (bn:D.gj 1≠0) (ad:d.a=planeMap (D.gj 2))
 (bg:d.Q^2=d.lam*(planeMap (D.gj 2*D.gj 1)/planeMap Ndom)+planeMap Ndom*d.o^2)
 (ha:atX x d.a>ucY D x+2*atX x d.Q):atX x d.o<=atX x d.Q:=by
 have h:=denomOrder D x bn
 rw[ad] at ha
 have n:0<=atX x (planeMap Ndom):=by unfold atX;rw[ucj];positivity
 have k:=zlK x (pow_ne_zero 2 d.qn) bg
 rw[zlp x d.qn,zln x d.ln (div_ne_zero (nz _ (mul_ne_zero D.ucc bn)) Mn),show atX x d.lam=0 from d.lo x,
  zln x Mn (pow_ne_zero _ d.onz),zlp x d.onz] at k
 norm_num only [Nat.cast_ofNat,zero_add] at k
 clear * - ha h n k
 omega
end
theorem triTo {x y z:ℤ} (h:PlaceWP.tri x y z):Bridge0.Tri x y z:=by
 unfold PlaceWP.tri at h
 unfold Bridge0.Tri
 omega
structure HSite (a o k p v r q l i j f M:ℤ):Prop where
 h0:0<=l
 h1:l<=1
 h2:0<=i
 h3:i<=l
 h4:0<=j
 h5:j<=1
 h6:l+j<=1
 h7:0<=a
 h8:0<=o
 h9:0<=q
 h10:a<=2*o+2
 h11:f=a % 2
 h12:k % 2=0
 h13:v % 2=0
 h14:o % 2=0
 h15:q % 2=0
 h16:4*j-2*l<=k
 h17:4*j-3*l<=p
 h18:i+8*j<=2*v+8*l+a
 h19:2*M<=a-f+2*l
 h20:4*j-4*l<=v+M
 h21:i=1->a=1->v=-4->0<=r
 h22:a-f<=2*q
 h23:i=1->a+2*r < -1->a+2*r-2<=v
 h24:PlaceWP.tri (o+2*r) (q+2*(p-k)) (v-k)
 h25:PlaceWP.tri k (2*a+4*r) (q+v-k)
 h26:2*M<=k+4
 h27:M<=1+q
 h28:i=1->v < -4->-2<=v+M
 h29:l=1->0 < M->-3<=v+M
 h30:(p+r) % 2=0
 h31:M=max 0 (-(a+2*r))
theorem baseSite (D:ubN) (x:L) (qd:rationalDerivative d.Q=0)
 (fl:rationalDerivative (d.R*d.T)=0)
 (hh:Site d x (uem D x) (ucY D x))
 (cr:uk3 D x=0\/uk3 D x=1/\4-3*ucY D x<=atX x d.k/\4-3*ucY D x<=atX x d.P/\
  4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
 (e:wz4 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R)
  (atX x d.Q) (uem D x) (ucY D x)):
 HSite (atX x d.a) (atX x d.o) (atX x d.k) (atX x d.P) (atX x d.V) (atX x d.R) (atX x d.Q)
  (ucY D x) (uem D x) (uk3 D x) (atX x d.a % 2) (max 0 (-(atX x d.a+2*atX x d.R))):=by
 have tri:=d.wkn x
 have xl:=zTX D x
 have par:(atX x d.P+atX x d.R) % 2=0:=by
  have z:=wgE x (mul_ne_zero d.rn d.tn) fl
  change atX x (d.R*d.T) % 2=0 at z
  rw[zln x d.rn d.tn] at z
  rw[d.atP]
  have hh1:=hh.ek
  clear * - z hh1
  omega
 have lo:=hh.lo
 have on:=hh.one
 have sub:=hh.sub
 have f:=hh.fj
 have hv:=hh.hv
 have hk:=hh.hk
 have ht:=hh.ht
 have v0:=hh.v0
 refine ⟨?_,?_,?_,hh.sub,?_,?_,?_,hh.ha,hh.ho,hh.hq,hh.keep71,rfl,hh.ek,hh.ev,
  wgE x d.onz d.od,wgE x d.qn qd,?_,?_,?_,hh.fj,?_,hh.reg,hh.qord,hh.neg,
  TriProof _ _ _ tri.uord,?_,e.1.1,e.1.2,e.2.1,e.2.2,par,rfl⟩
 ·clear * - lo;omega
 ·clear * - lo;omega
 ·clear * - on;omega
 ·clear * - cr;omega
 ·clear * - cr;omega
 ·clear * - cr xl lo;omega
 ·clear * - cr xl hk;omega
 ·clear * - cr ht;omega
 ·clear * - cr xl lo on sub f hv
  rcases cr with h|⟨h,_,_,_⟩ <;> omega
 ·clear * - cr v0 lo;omega
 ·simpa only [add_sub_assoc] using TriProof _ _ _ tri.keyord
theorem liveFlat (kd:rationalDerivative d.k=0) (vd:rationalDerivative d.V=0)
 (zf:rationalDerivative (d.R*d.P/d.V)=0):rationalDerivative (d.R*d.T)=0:=by
 have s:=congrArg rationalDerivative (div_mul_cancel₀ (d.R*d.P) d.vn)
 rw[ugO,zf,vd,zero_mul,mul_zero,add_zero] at s
 rw[show d.R*d.P=d.k*(d.R*d.T) by unfold P;ring,ugO,kd,zero_mul,zero_add] at s
 exact (mul_eq_zero.mp s.symm).resolve_left d.kn
theorem HSite.use0 {a o k p v r q l i j f M:ℤ} (hs:HSite a o k p v r q l i j f M) (w h y α χ D:ℤ)
 (h32:(a+p) % 2=0)
 (h33:4*w=r+k-p)
 (h34:4*h=v+k-2*p-o)
 (h35:4*y=q-o)
 (h36:2*α=a+p-k-o)
 (h37:4*χ=3*k-2*p-2*o)
 (h38:D % 2=0)
 (h39: α-1<=D)
 (h40: χ-1<=D+4*w\/(y-1<=D+2*w/\h-1<=D+2*w))
 : 0<=-a+2*o+2*k-2*p+2*v+6*l-6*j+f+4*D:=by
 exact Bridge0.site a o k p v r q l i j f M w h y α χ D
  hs.h0 hs.h1 hs.h2 hs.h3 hs.h4 hs.h5 hs.h6 hs.h7 hs.h8 hs.h9 hs.h10 hs.h11 hs.h12 hs.h13 hs.h14 hs.h15 hs.h16 hs.h17 hs.h18 hs.h19 hs.h20 hs.h21 hs.h22 hs.h23 (triTo hs.h24) (triTo hs.h25) hs.h26 hs.h27 hs.h28 hs.h29 hs.h30 hs.h31
  h32 h33 h34 h35 h36 h37 h38 h39 h40
theorem HSite.use1 {a o k p v r q l i j f M:ℤ} (hs:HSite a o k p v r q l i j f M) (w h y α χ D:ℤ)
 (h32:(a+p) % 2=0)
 (h33:4*w=r+k-p)
 (h34:4*h=v+k-2*p-o)
 (h35:4*y=q-o)
 (h36:2*α=a+p-k-o)
 (h37:4*χ=3*k-2*p-2*o)
 (h38:D % 2=0)
 (h39: α % 2=0)
 (h40:y-1<=D)
 (h41:h-1<=D)
 (h42: χ-1<=D+2*w)
 : 0<=a+o+3*v+r+13*l-4*i-8*j-f+2*D:=by
 exact Bridge1.site a o k p v r q l i j f M w h y α χ D
  hs.h0 hs.h1 hs.h2 hs.h3 hs.h4 hs.h5 hs.h6 hs.h7 hs.h8 hs.h9 hs.h10 hs.h11 hs.h12 hs.h13 hs.h14 hs.h15 hs.h16 hs.h17 hs.h18 hs.h19 hs.h20 hs.h21 hs.h22 hs.h23 (triTo hs.h24) (triTo hs.h25) hs.h26 hs.h27 hs.h28 hs.h29 hs.h30 hs.h31
  h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42
theorem HSite.use2 {a o k p v r q l i j f M:ℤ} (hs:HSite a o k p v r q l i j f M) (w h y α χ D:ℤ)
 (h32:(a+p) % 2=0)
 (h33:4*w=r+k-p)
 (h34:4*h=v+k-2*p-o)
 (h35:4*y=q-o)
 (h36:2*α=a+p-k-o)
 (h37:4*χ=3*k-2*p-2*o)
 (h38:D % 2=0)
 (h39: α % 2=0)
 (h40:y % 2=0)
 (h41:h % 2=0)
 (h42: χ % 2=0)
 (hw0:D<=w) (hw1:w<=D+1)
 : 0<=a+o-k+2*p+4*l-3*j-f+4*D:=by
 exact Bridge2.site a o k p v r q l i j f M w h y α χ D
  hs.h0 hs.h1 hs.h2 hs.h3 hs.h4 hs.h5 hs.h6 hs.h7 hs.h8 hs.h9 hs.h10 hs.h11 hs.h12 hs.h13 hs.h14 hs.h15 hs.h16 hs.h17 hs.h18 hs.h19 hs.h20 hs.h21 hs.h22 hs.h23 (triTo hs.h24) (triTo hs.h25) hs.h26 hs.h27 hs.h28 hs.h29 hs.h30 hs.h31
  h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 hw0 hw1
theorem HSite.use3 {a o k p v r q l i j f M:ℤ} (hs:HSite a o k p v r q l i j f M) (w h y α χ D:ℤ)
 (h32:(a+p) % 2=0)
 (h33:4*w=r+k-p)
 (h34:4*h=v+k-2*p-o)
 (h35:4*y=q-o)
 (h36:2*α=a+p-k-o)
 (h37:4*χ=3*k-2*p-2*o)
 (h38:D % 2=0)
 (h39: α % 2=0)
 (h40:y % 2=0)
 (h41:h % 2=0)
 (h42: χ % 2=0)
 (h43:w % 2=0)
 : 0<=2*a+2*v+r+8*l-6*i-f:=by
 exact Bridge3.site a o k p v r q l i j f M w h y α χ D
  hs.h0 hs.h1 hs.h2 hs.h3 hs.h4 hs.h5 hs.h6 hs.h7 hs.h8 hs.h9 hs.h10 hs.h11 hs.h12 hs.h13 hs.h14 hs.h15 hs.h16 hs.h17 hs.h18 hs.h19 hs.h20 hs.h21 hs.h22 hs.h23 (triTo hs.h24) (triTo hs.h25) hs.h26 hs.h27 hs.h28 hs.h29 hs.h30 hs.h31
  h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43
theorem HSite.use4 {a o k p v r q l i j f M:ℤ} (hs:HSite a o k p v r q l i j f M) (C D:ℤ)
 (h32:C % 2=0)
 (h33:D % 2=0)
 (h34:o+v+2*p-C-2<=2*D)
 (h35:k+2*o+2*v<=C\/2*a+4*p<=C\/2*a+2*p+o+2*r+v<=C)
 (h36:2*a+8*p-C-o-3*v-2<=2*D\/4*p-o-3*v-2<=2*D)
 : 0<=-8*(a-f)-28*p+10*v+r+123*l-28*i-54*j+14*(C+D):=by
 exact Bridge4.site a o k p v r q l i j f M C D
  hs.h0 hs.h1 hs.h2 hs.h3 hs.h4 hs.h5 hs.h6 hs.h7 hs.h8 hs.h9 hs.h10 hs.h11 hs.h12 hs.h13 hs.h14 hs.h15 hs.h16 hs.h17 hs.h18 hs.h19 hs.h20 hs.h21 hs.h22 hs.h23 (triTo hs.h24) (triTo hs.h25) hs.h26 hs.h27 hs.h28 hs.h29 hs.h30 hs.h31
  h32 h33 h34 h35 h36
theorem HSite.use5 {a o k p v r q l i j f M:ℤ} (hs:HSite a o k p v r q l i j f M) (C D B db:ℤ)
 (h32:D % 2=0)
 (h33:(o+v+2*p-C) % 4=0)
 (h34:2*db=4*p-o-3*v)
 (h35:db-1<=D)
 (h36:2*a+8*p-C-o-3*v-2<=2*D)
 (h37:o+q-2<=2*D+2*o+6*v-8*p)
 (h38:k+v+o-2*p-2<=2*D+2*o+6*v-8*p)
 (h39:PlaceWP.tri (2*p) (o+2*r+v) B)
 (h40:PlaceWP.tri (2*o+4*v) (2*a+6*p) (C+B))
 (h41:a > l+2*q->o<=q)
 (h42:db % 2=1->D=db-1)
 : 0<=a-f+o-7*p+7*v+r+8*l-2*i-8*j+2*D:=by
 exact Bridge5.site a o k p v r q l i j f M C D B db
  hs.h0 hs.h1 hs.h2 hs.h3 hs.h4 hs.h5 hs.h6 hs.h7 hs.h8 hs.h9 hs.h10 hs.h11 hs.h12 hs.h13 hs.h14 hs.h15 hs.h16 hs.h17 hs.h18 hs.h19 hs.h20 hs.h21 hs.h22 hs.h23 (triTo hs.h24) (triTo hs.h25) hs.h26 hs.h27 hs.h28 hs.h29 hs.h30 hs.h31
  h32 h33 h34 h35 h36 h37 h38 (triTo h39) (triTo h40) h41 h42
abbrev HS (d:Data) (x:L) (i l j:ℤ):=
 HSite (atX x d.a) (atX x d.o) (atX x d.k) (atX x d.P) (atX x d.V) (atX x d.R) (atX x d.Q)
  l i j (atX x d.a%2) (max 0 (-(atX x d.a+2*atX x d.R)))
theorem numTri (x:L) (dn:d.den≠0) (hn:d.aux≠0) :
 PlaceWP.tri (2*atX x d.o+4*atX x d.V) (2*atX x d.a+6*atX x d.P)
  (atX x d.aux+atX x d.den):=by
 have t:=zlw x (mul_ne_zero hn dn)
  (mul_ne_zero (pow_ne_zero 2 d.onz) (pow_ne_zero 4 d.vn))
  (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero 2 d.an)) (pow_ne_zero 6 d.pn)) d.cancel.symm
 rw[zln x hn dn,zln x (pow_ne_zero _ d.onz) (pow_ne_zero _ d.vn),
  zln x (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn),
  zln x d.ln (pow_ne_zero _ d.an),zlp x d.onz,zlp x d.vn,zlp x d.an,zlp x d.pn,
  show atX x d.lam=0 from d.lo x] at t
 norm_num only [Nat.cast_ofNat,zero_add] at t
 exact TriProof _ _ _ t
theorem live25 (x:L) (i l j:ℤ) (hs:HS d x i l j)
 (dn:d.den≠0) (hn:d.aux≠0) (ae:rationalDerivative d.aux=0)
 (dd xx bb:E) (ddn:dd≠0) (xxn:xx≠0) (bbn:bb≠0)
 (df:rationalDerivative dd≠0) (rel:rationalDerivative (xx+bb)=rationalDerivative dd)
 (ed:2*atX x dd=atX x d.o+atX x d.V+2*atX x d.P-atX x d.aux)
 (ex:2*atX x xx=2*atX x d.a+8*atX x d.P-atX x d.aux-atX x d.o-3*atX x d.V)
 (eb:2*atX x bb=4*atX x d.P-atX x d.o-3*atX x d.V):
 0<=-8*(atX x d.a-atX x d.a%2)-28*atX x d.P+10*atX x d.V+atX x d.R+123*l-28*i-54*j+
  14*(atX x d.aux+atX x (rationalDerivative dd)):=by
 refine hs.use4 _ _ (wgE x hn ae) (Dpar x df) ?_ ?_ ?_
 ·have h:=zls x ddn df
  clear * - h ed
  omega
 ·obtain ⟨⟨t,_,_⟩,⟨u,_,_⟩⟩:=d.zlD x dn hn
  clear * - t u
  omega
 ·have h:=zlv x xxn bbn (by rwa[rel])
  rw[rel] at h
  clear * - h ex eb
  omega
theorem liveSix (D:ubN) (x:L) (hs:HS d x (uem D x) (ucY D x) (uk3 D x))
 (bn:D.gj 1≠0) (ad:d.a=planeMap (D.gj 2))
 (bg:d.Q^2=d.lam*(planeMap (D.gj 2*D.gj 1)/planeMap Ndom)+planeMap Ndom*d.o^2)
 (dn:d.den≠0) (hn:d.aux≠0)
 (dd hh mm rr xx bb ww:E) (ddn:dd≠0) (hhn:hh≠0) (rrn:rr≠0) (xxn:xx≠0) (bbn:bb≠0)
 (am:hh=1/dd+mm*dd+rr*dd) (mf:rationalDerivative mm=0) (df:rationalDerivative dd=0)
 (cross:rr*xx=mm*dd) (xb:rationalDerivative xx=rationalDerivative bb) (xf:rationalDerivative xx≠0)
 (w2:hh^2=d.Q*d.o+d.o^2*ww^2) (wf:rationalDerivative ww=0)
 (ed:2*atX x dd=atX x d.o+atX x d.V+2*atX x d.P-atX x d.aux)
 (ex:2*atX x xx=2*atX x d.a+8*atX x d.P-atX x d.aux-atX x d.o-3*atX x d.V)
 (eb:2*atX x bb=4*atX x d.P-atX x d.o-3*atX x d.V)
 (er:atX x rr=atX x d.a+atX x d.V-atX x d.P)
 (eh:2*atX x hh=atX x d.k+atX x d.V+atX x d.o-2*atX x d.P):
 0<=atX x d.a-atX x d.a%2+atX x d.o-7*atX x d.P+7*atX x d.V+atX x d.R+
  8*ucY D x-2*uem D x-8*uk3 D x+2*atX x (rationalDerivative bb):=by
 obtain ⟨h₁,h₂⟩:=HRoots.ddFlat rationalDerivative ufR ugO dd hh mm rr xx ddn am mf df cross
 have rn:=left_ne_zero_of_mul (h₂ ▸ mul_ne_zero xf rrn:rationalDerivative rr*xx≠0)
 have hp:rationalDerivative hh≠0:=by rw[h₁];exact mul_ne_zero rn ddn
 have val:atX x (rationalDerivative hh)=atX x (rationalDerivative bb)+atX x d.o+3*atX x d.V-4*atX x d.P:=by
  have t:=congrArg (atX x) h₂
  rw[zln x xf rrn,zln x rn xxn,xb] at t
  rw[h₁,zln x rn ddn]
  clear * - ed ex er t
  omega
 have bf:rationalDerivative bb≠0:=by rwa[<-xb]
 refine hs.use5 (atX x d.aux) _ (atX x d.den) (atX x bb) (Dpar x bf) ?_ eb ?_ ?_ ?_ ?_
  (TriProof _ _ _ (d.zlD x dn hn).denord) (d.numTri x dn hn) (d.hit D x bn ad bg) (Dodd x bbn)
 ·have h:atX x dd%2=0:=wgE x ddn df
  clear * - ed h
  omega
 ·have h:=zls x bbn bf
  clear * - h
  omega
 ·have h:=zls x xxn xf
  rw[xb] at h
  clear * - h ex
  omega
 ·let y:=hh+d.o*ww
  have sy:y^2=d.Q*d.o:=by
   unfold y
   rw[add_pow_char _ _ 2,mul_pow,w2,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have yn:y≠0:=by
   intro z;apply mul_ne_zero d.qn d.onz;rw[<-sy,z,zero_pow (by decide)]
  have dy:rationalDerivative y=rationalDerivative hh:=by
   unfold y;rw[ufR,ugO,d.od,wf];ring
  have hv:=zls x yn (by rwa[dy])
  rw[dy,val] at hv
  have ey:=congrArg (atX x) sy
  rw[zlp x yn,zln x d.qn d.onz] at ey
  norm_num only [Nat.cast_ofNat] at ey
  clear * - ey hv
  omega
 ·have h:=zls x hhn hp
  rw[val] at h
  clear * - eh h
  omega
theorem gelocal (x:L) (i l j:ℤ) (hs:HS d x i l j)
 (g c a₀ x₀ y₀ z₀:E) (gl:g^2=d.lam) (cs:c^2=d.k)
 (yy:y₀^4=d.Q/d.o) (zz:z₀^4=d.R/d.T)
 (aa:a₀^2=g*d.a*d.T/d.o) (xx:x₀^2=c/(d.T*d.o)) :
 let A:=atX x d.a
 let O:=atX x d.o
 let P:=atX x d.P
 let V:=atX x d.V
 let R:=atX x d.R
 let k:=atX x d.k
 (rationalDerivative a₀≠0->
  0<=-A+2*O+2*k-2*P+2*V+6*l-6*j+A%2+4*atX x (rationalDerivative a₀))/\
 (rationalDerivative a₀=0->rationalDerivative y₀≠0->
  0<=A+O+3*V+R+13*l-4*i-8*j-A%2+2*atX x (rationalDerivative y₀))/\
 (rationalDerivative a₀=0->rationalDerivative y₀=0->rationalDerivative z₀≠0->
  0<=A+O-k+2*P+4*l-3*j-A%2+4*atX x (rationalDerivative z₀))/\
 (rationalDerivative a₀=0->rationalDerivative y₀=0->rationalDerivative z₀=0->
  0<=2*A+2*V+R+8*l-6*i-A%2):=by
 dsimp only
 have gn:g≠0:=by intro h;apply d.ln;rw[<-gl,h,zero_pow (by decide)]
 have cn:c≠0:=by intro h;apply d.kn;rw[<-cs,h,zero_pow (by decide)]
 have yn:y₀≠0:=by intro h;apply div_ne_zero d.qn d.onz;rw[<-yy,h,zero_pow (by decide)]
 have zn:z₀≠0:=by intro h;apply div_ne_zero d.rn d.tn;rw[<-zz,h,zero_pow (by decide)]
 have an:a₀≠0:=by
  intro h;apply div_ne_zero (mul_ne_zero (mul_ne_zero gn d.an) d.tn) d.onz
  rw[<-aa,h,zero_pow (by decide)]
 have xn:x₀≠0:=by
  intro h;apply div_ne_zero cn (mul_ne_zero d.tn d.onz)
  rw[<-xx,h,zero_pow (by decide)]
 let u₀:=y₀+z₀^2
 have uu:u₀^4=d.u/(d.o*d.T^2):=by
  unfold u₀
  have frob:(y₀+z₀^2)^4=y₀^4+(z₀^2)^4:=add_pow_char_pow _ _ 2 2
  rw[frob,yy,show (z₀^2)^4=(z₀^4)^2 by ring,zz,d.rel]
  have no:=d.onz;have nt:=d.tn;field_simp;ring
 have un:u₀≠0:=by
  intro h;apply div_ne_zero d.un (mul_ne_zero d.onz (pow_ne_zero 2 d.tn))
  rw[<-uu,h,zero_pow (by decide)]
 have eq:=HRoots.squares d.o g d.a d.k d.u d.Q d.R d.T y₀ z₀ a₀ x₀ c d.onz d.tn
  (by rw[gl];exact d.key) d.rel cs yy zz aa xx
 have eg:=congrArg (atX x) gl
 have ec:=congrArg (atX x) cs
 have ez:=congrArg (atX x) zz
 have ey:=congrArg (atX x) yy
 have eu:=congrArg (atX x) uu
 have ea:=congrArg (atX x) aa
 have ex:=congrArg (atX x) xx
 rw[zlp x gn,show atX x d.lam=0 from d.lo x] at eg
 rw[zlp x cn] at ec
 rw[zlp x zn,zlq x d.rn d.tn] at ez
 rw[zlp x yn,zlq x d.qn d.onz] at ey
 rw[zlp x un,zlq x d.un (mul_ne_zero d.onz (pow_ne_zero 2 d.tn)),
  zln x d.onz (pow_ne_zero _ d.tn),zlp x d.tn] at eu
 rw[zlp x an,zlq x (mul_ne_zero (mul_ne_zero gn d.an) d.tn) d.onz,
  zln x (mul_ne_zero gn d.an) d.tn,zln x gn d.an] at ea
 rw[zlp x xn,zlq x cn (mul_ne_zero d.tn d.onz),zln x d.tn d.onz] at ex
 norm_num only [Nat.cast_ofNat] at eg ec ez ey eu ea ex
 have ep:=d.atP x
 have ev:=d.atV x
 have ak:=hs.h12;have ao:=hs.h14
 have h32:(atX x d.a+atX x d.P)%2=0:=by clear * - ea eg ep ak ao;omega
 have h33:4*atX x z₀=atX x d.R+atX x d.k-atX x d.P:=by clear * - ez ep;omega
 have h34:4*atX x u₀=atX x d.V+atX x d.k-2*atX x d.P-atX x d.o:=by clear * - eu ep ev;omega
 have h36:2*atX x a₀=atX x d.a+atX x d.P-atX x d.k-atX x d.o:=by clear * - ea eg ep;omega
 have h37:4*atX x x₀=3*atX x d.k-2*atX x d.P-2*atX x d.o:=by clear * - ex ec ep;omega
 refine ⟨?_,?_,?_⟩
 ·intro dn
  refine hs.use0 _ _ _ _ _ _ h32 h33 h34 ey h36 h37 (Dpar x dn) ?_
   (GEzero x a₀ y₀ z₀ x₀ u₀ an yn zn xn un eq rfl dn)
  have h:=zls x an dn
  clear * - h;omega
 ·intro da dy
  obtain ⟨b₁,b₂,b₃⟩:=GEone x a₀ y₀ z₀ x₀ u₀ yn zn xn un eq rfl da dy
  exact hs.use1 _ _ _ _ _ _ h32 h33 h34 ey h36 h37 (Dpar x dy) (wgE x an da) b₁ b₂ b₃
 have rest (da:rationalDerivative a₀=0) (dy:rationalDerivative y₀=0):
  atX x a₀%2=0/\atX x y₀%2=0/\atX x u₀%2=0/\atX x x₀%2=0:=by
  have e:=HRoots.chain rationalDerivative ufR ugO y₀ z₀ a₀ x₀ eq
  exact ⟨wgE x an da,wgE x yn dy,wgE x un (by unfold u₀;rw[ufR,dy,uhJ,zero_add]),
   wgE x xn (by rw[e,da,dy,zero_mul,zero_mul,zero_add])⟩
 constructor
 ·intro da dy dz
  obtain ⟨h₁,h₂,h₃,h₄⟩:=rest da dy
  have le:=zls x zn dz
  have t:=hs.use2 _ _ _ _ _ (atX x z₀-atX x z₀%2) h32 h33 h34 ey h36 h37
   (by clear * -;omega) h₁ h₂ h₃ h₄ (by clear * -;omega) (by clear * -;omega)
  clear * - t le
  omega
 ·intro da dy dz
  obtain ⟨h₁,h₂,h₃,h₄⟩:=rest da dy
  exact hs.use3 _ _ _ _ _ 0 h32 h33 h34 ey h36 h37 rfl h₁ h₂ h₃ h₄ (wgE x zn dz)
theorem liveOrders (x:L) (aa io uv gg ss:E) (hn:d.aux≠0)
 (aan:aa≠0) (ion:io≠0) (uvn:uv≠0) (ggn:gg≠0) (ssn:ss≠0)
 (aj:aa^2=d.lam*d.a^2) (ab:io^2=d.o) (ai:uv^2=d.V) (al:gg^2=d.k*d.V) (ak:ss^2=d.aux*d.V):
 let hh:=gg*io/d.P
 let dd:=io*d.V*d.P/ss
 let bb:=d.P^2/(io*uv^3)
 let xx:=aa*d.P^4/(ss*io*d.V)
 let mm:=aa^2*d.P^2/(d.o*d.V)
 let rr:=aa*d.V/d.P
 2*atX x dd=atX x d.o+atX x d.V+2*atX x d.P-atX x d.aux/\
 2*atX x xx=2*atX x d.a+8*atX x d.P-atX x d.aux-atX x d.o-3*atX x d.V/\
 2*atX x bb=4*atX x d.P-atX x d.o-3*atX x d.V/\
 atX x rr=atX x d.a+atX x d.V-atX x d.P/\
 2*atX x hh=atX x d.k+atX x d.V+atX x d.o-2*atX x d.P/\
 rr*xx=mm*dd:=by
 intro hh dd bb xx mm rr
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
 norm_num only[Nat.cast_ofNat,zero_add] at oaa oio ouv ogg oss ohh odd obb oxx orr
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 ·clear * - odd oio oss;omega
 ·clear * - oxx oaa oio oss;omega
 ·clear * - obb oio ouv;omega
 ·clear * - orr oaa;omega
 ·clear * - ohh ogg oio;omega
 ·unfold rr xx mm dd
  rw[<-ab]
  have v:=d.vn;have p:=d.pn
  field_simp <;> ring
theorem rrGrowth (g:E) (gl:g^2=d.lam) (gd:rationalDerivative g=0)
 (vd:rationalDerivative d.V=0) (t:ℤ)
 (up:rationalDerivative (d.a*d.P)≠0->
  2*spatialDegree (rationalDerivative (d.a*d.P))+2*spatialDegree d.R<=
   2*spatialDegree d.P+(t+spatialDegree d.o))
 (nz:rationalDerivative (g*d.a*d.V/d.P)≠0):
 4*spatialDegree (rationalDerivative (g*d.a*d.V/d.P))<=
  2*(2*spatialDegree d.P+t+spatialDegree d.o-2*spatialDegree d.R)+4*spatialDegree d.V-8*spatialDegree d.P:=by
 have gn:g≠0:=by intro h;apply d.ln;rw[<-gl,h,zero_pow (by decide)]
 have eq:g*d.a*d.V/d.P=(g*d.V/d.P^2)*(d.a*d.P):=by
  have pn:=d.pn;field_simp <;> ring
 have mf:=flatQuot (pow_ne_zero 2 d.pn) (show rationalDerivative (g*d.V)=0 by rw[ugO,gd,vd];ring) (uhJ d.P)
 rw[eq,ugO,mf,zero_mul,zero_add] at nz ⊢
 have df:=right_ne_zero_of_mul nz
 have q:=up df
 have c:=congrArg spatialDegree gl
 rw[udA gn,d.ld] at c
 rw[uc8 (left_ne_zero_of_mul nz) df,ufz (mul_ne_zero gn d.vn) (pow_ne_zero _ d.pn),uc8 gn d.vn,udA d.pn]
 norm_num only [Nat.cast_ofNat] at c ⊢
 clear * - c q;omega
theorem geYprice (b y₀:E) (bn:b≠0) (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)
 (yy:y₀^4=d.Q/d.o) (t:ℤ) (bc:spatialDegree b<=2*t-2) :
 y₀^8+planeMap Ndom≠0/\spatialDegree (y₀^8+planeMap Ndom)<=2*t-2-2*spatialDegree d.o:=by
 have h:y₀^8+planeMap Ndom=d.lam*b/d.o^2:=by
  rw[show y₀^8=(y₀^4)^2 by ring,yy,div_pow,bg,add_div,
   mul_div_cancel_right₀ _ (pow_ne_zero _ d.onz),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 rw[h]
 refine ⟨div_ne_zero (mul_ne_zero d.ln bn) (pow_ne_zero _ d.onz),?_⟩
 rw[ufz (mul_ne_zero d.ln bn) (pow_ne_zero _ d.onz),uc8 d.ln bn,udA d.onz,d.ld]
 norm_num only [Nat.cast_ofNat];omega
theorem siteSums (D:ubN) (ad:d.a=planeMap (D.gj 2)) (cap:∀i,D.k i≤3)
 (der aux:E) (dn:der≠0) (an:aux≠0):
 ∃ s:Finset L,(∑ x∈s,ucY D x)≤((D.n0+D.n1:ℕ):ℤ)/\
 (∑ x∈s,uem D x)=(D.n1:ℤ)/\(∑ x∈s,uk3 D x)=(D.n3:ℤ)/\
 (∑ x∈s,atX x d.a%2)=((uby.denominator (D.gj 2)).natDegree:ℤ)/\
 (∑ x∈s,atX x d.a)=spatialDegree d.a/\
 (∑ x∈s,atX x d.o)=spatialDegree d.o/\
 (∑ x∈s,atX x d.k)=spatialDegree d.k/\
 (∑ x∈s,atX x d.P)=spatialDegree d.P/\
 (∑ x∈s,atX x d.V)=spatialDegree d.V/\
 (∑ x∈s,atX x d.R)=spatialDegree d.R/\
 (∑ x∈s,atX x der)=spatialDegree der/\
 (∑ x∈s,atX x aux)=spatialDegree aux:=by
 let s:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.o)∪(support (ext d.k)∪(support (ext d.P)∪(support (ext d.V)∪(support (ext d.R)∪(support (ext der)∪(support (ext aux)))))))))))
 refine ⟨s,umP D s,urE D s Finset.subset_union_left,
  u8w D cap s (Finset.subset_union_left.trans Finset.subset_union_right),?_,ujZ _ d.an s ?_,ujZ _ d.onz s ?_,ujZ _ d.kn s ?_,ujZ _ d.pn s ?_,ujZ _ d.vn s ?_,ujZ _ d.rn s ?_,ujZ _ dn s ?_,ujZ _ an s ?_⟩
 ·have cover:((D.gj 2).map jK).roots.toFinset⊆s:=by
   intro x h;simp only [s,Finset.mem_union];exact .inr (.inr (.inl h))
  unfold atX
  rw[ad,unq jK (D.gj 2) D.ucc s cover,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro x _;rw[ucj];simp only [Nat.cast_ofNat,Int.natCast_emod]
 ·intro x h;simp only [s,Finset.mem_union];exact .inr (.inr (.inr (.inl h)))
 ·intro x h;simp only [s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inl h))))
 ·intro x h;simp only [s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
 ·intro x h;simp only [s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
 ·intro x h;simp only [s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
 ·intro x h;simp only [s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
 ·intro x h;simp only [s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
 ·intro x h;simp only [s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (h))))))))))
theorem WP (D:ubN) (ad:d.a=planeMap (D.gj 2)) (cap:∀i,D.k i≤3)
 (base:∀x:L,HS d x (uem D x) (ucY D x) (uk3 D x)):
  0<=28619820*(spatialDegree d.a-((uby.denominator (D.gj 2)).natDegree:ℤ))+
   79080969*spatialDegree d.P+22895856*(spatialDegree d.V+spatialDegree d.R)+
   677843150*((D.n0+D.n1:ℕ):ℤ)-371912675*D.n1-407907300*D.n3:=by
 obtain ⟨s,ol,oi,sj,odd,sa,_,_,sp,sv,sr,_,_⟩:=d.siteSums D ad cap d.a d.a d.an d.an
 have ch:=Finset.sum_le_sum (s:=s) (fun x _=>by
  have h:=base x
  exact PlaceWP.siteWP (atX x d.a) (atX x d.o) (atX x d.k) (atX x d.P) (atX x d.V)
   (atX x d.R) (atX x d.Q) (ucY D x) (uem D x) (uk3 D x) (atX x d.a%2)
   (max 0 (-(atX x d.a+2*atX x d.R))) (by clear * -;omega)
   h.h2 h.h1 h.h9 h.h14 h.h15 h.h16 h.h22 h.h27 h.h8 h.h12 h.h3 h.h4 (by rw[add_comm];exact h.h6) h.h7 h.h10
   h.h11 h.h13 h.h17 h.h19 h.h20 (fun e=>h.h21 e.1 e.2.1 e.2.2)
   (fun e=>h.h23 e.1 e.2) h.h24 h.h25 h.h26 h.h30)
 simp only [Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,
  <- Finset.mul_sum,odd,sa,sp,sv,sr,oi,sj] at ch
 linarith only[ch,ol]
end Data
def geCut (a o k p v r l i j z T t ε:ℤ):Prop:=
 r=T+524288->k-2*r-o<=t+3->15<=2*t-2-2*o->31<=t+4*ε-a-2097156-4*T->
 0<=-a+2*o+2*k-2*p+2*v+6*l-6*j+z+(t-1-o-1048576)\/
 0<=2*(a+o+3*v+r+13*l-4*i-8*j-z)+t-1-o\/
 0<=4*(a+o-k+2*p+4*l-3*j-z)+(t+4*ε-a-2097156-4*T)\/
 0<=2*a+2*v+r+8*l-6*i-z
def liveCut (a o p v r T l i b z j:ℤ):Prop:=
 let k:=p-T
 let τ:=2*a+6*p-(o+2*r+v)
 ∀t:ℤ,b≤2*t-2->2*k-4*r≤2*(t+o)->8+4*o≤2*t-2+2*o->
 2*o+4*v<2*a+6*p->
 0<=4*(-8*(a-z)-28*p+10*v+r+123*l-28*i-54*j)+
  14*(4*τ+2*t-2+2*o+2*(o+v+2*p-τ)-2*(k+v+o-2*p))
def sixCut (a p v r l i z j:ℤ):Prop:=0<=a-z-3*p+4*v+r+8*l-2*i-8*j
namespace Data
variable (d:Data)
theorem geTotal (D:ubN) (ad:d.a=planeMap (D.gj 2)) (cap:∀i,D.k i≤3)
 (base:∀x:L,HS d x (uem D x) (ucY D x) (uk3 D x))
 {g c e w b H:E} (gl:g^2=d.lam) (gd:rationalDerivative g=0)
 (kd:rationalDerivative d.k=0) (fl:rationalDerivative (d.R*d.T)=0)
 (ap:rationalDerivative (d.a*d.P)=0) (cr:rationalDerivative (c*d.R)=0)
 (ef:rationalDerivative e=0) (wf:rationalDerivative w=0)
 (cs:c^2=d.k) (es:d.Q*d.o=e^2) (ws:d.R/d.T=w^2)
 (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2) (bn:b≠0)
 (hn:H≠0) (norm:H/d.a=(planeMap Ndom)^3*d.R^4+(planeMap Ndom)^4*d.T^4)
 (t ε:ℤ) (bc:spatialDegree b<=2*t-2) (hd:spatialDegree H<=t+4194300+4*ε):
 geCut (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k) (spatialDegree d.P)
  (spatialDegree d.V) (spatialDegree d.R) ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3
  (uby.denominator (D.gj 2)).natDegree (spatialDegree d.T) t ε:=by
 intro same grow yval zval
 obtain ⟨⟨a₀,aa⟩,⟨x₀,xx⟩,⟨y₀,yy⟩,⟨z₀,zz⟩⟩:=d.roots gd kd fl ap cr ef wf
 have y4:y₀^4=d.Q/d.o:=by
  rw[show y₀^4=(y₀^2)^2 by ring,<-yy,div_pow,<-es]
  have no:=d.onz;field_simp
 have z4:z₀^4=d.R/d.T:=by rw[show z₀^4=(z₀^2)^2 by ring,<-zz,ws]
 have zn:z₀≠0:=by intro h;apply div_ne_zero d.rn d.tn;rw[<-z4,h,zero_pow (by decide)]
 have sites (x:L):=d.gelocal x _ _ _ (base x) g c a₀ x₀ y₀ z₀ gl cs y4 z4 aa.symm xx.symm
 have bill (dy:rationalDerivative y₀≠0):
  4*spatialDegree (rationalDerivative y₀)<=t-1-spatialDegree d.o:=by
  obtain ⟨l,h,_,ls,_,de⟩:=usP 4 (by decide)
  obtain ⟨yn,yp⟩:=d.geYprice b y₀ bn bg y4 t bc
  have v:=bill8 y₀ dy l h de ls _ yval yn yp
  clear * - v;omega
 by_cases da:rationalDerivative a₀=0
 swap
 ·left
  have eq:=HRoots.squares d.o g d.a d.k d.u d.Q d.R d.T y₀ z₀ a₀ x₀ c d.onz d.tn
   (by rw[gl];exact d.key) d.rel cs y4 z4 aa.symm xx.symm
  have dz:=congrArg spatialDegree z4
  rw[udA zn,ufz d.rn d.tn] at dz
  have cn:c≠0:=by intro h;apply d.kn;rw[<-cs,h,zero_pow (by decide)]
  have xn:x₀≠0:=by intro h;apply div_ne_zero cn (mul_ne_zero d.tn d.onz);rw[xx,h,zero_pow (by decide)]
  have dx:=congrArg spatialDegree xx
  have dc:=congrArg spatialDegree cs
  rw[ufz cn (mul_ne_zero d.tn d.onz),uc8 d.tn d.onz,udA xn] at dx
  rw[udA cn] at dc
  norm_num only [Nat.cast_ofNat] at dx dc dz
  have up:=alphaBound zn eq da (by clear * - same dz;omega) _ (by clear * - grow dx dc same;omega) bill
  obtain ⟨s,ol,oi,sj,odd,sa,so,sk,sp,sv,sr,sd,_⟩:=d.siteSums D ad cap _ d.a da d.an
  have ch:=Finset.sum_le_sum (s:=s) (fun x _=>(sites x).1 da)
  simp only [Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   Finset.sum_neg_distrib,<- Finset.mul_sum,odd,sj,sa,so,sk,sp,sv,sd] at ch
  linarith only [ch,ol,up]
 right
 by_cases dy:rationalDerivative y₀=0
 swap
 ·left
  obtain ⟨s,ol,oi,sj,odd,sa,so,_,_,sv,sr,sd,_⟩:=d.siteSums D ad cap _ d.a dy d.an
  have ch:=Finset.sum_le_sum (s:=s) (fun x _=>(sites x).2.1 da dy)
  simp only [Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   <- Finset.mul_sum,odd,oi,sj,sa,so,sv,sr,sd] at ch
  linarith only [ch,ol,bill dy]
 right
 by_cases dz:rationalDerivative z₀=0
 swap
 ·left
  let M:=planeMap Ndom
  have mn:M≠0:=Mn
  have ds:spatialDegree M=2097152:=by unfold M;rw[spatialDegree_algebraMap,udu];rfl
  have form:H/d.a=M^3*((z₀^16+M)*d.T^4):=by
   rw[norm,show 16=4*4 by rfl,pow_mul,z4,div_pow,add_mul,div_mul_cancel₀ _ (pow_ne_zero 4 d.tn)]
   unfold M;ring
  have wn:z₀^16+M≠0:=by intro h;exact div_ne_zero hn d.an (by rw[form,h,zero_mul,mul_zero])
  have dw:=congrArg spatialDegree form
  rw[ufz hn d.an,uc8 (pow_ne_zero _ mn) (mul_ne_zero wn (pow_ne_zero _ d.tn)),udA mn,ds,
   uc8 wn (pow_ne_zero _ d.tn),udA d.tn] at dw
  obtain ⟨l,h,_,ls,_,de⟩:=usP 5 (by decide)
  have up:=bill16 z₀ dz l h de ls _ zval wn (by clear * - dw hd;unfold M at dw;omega)
  obtain ⟨s,ol,_,sj,odd,sa,so,sk,sp,_,_,sd,_⟩:=d.siteSums D ad cap _ d.a dz d.an
  have ch:=Finset.sum_le_sum (s:=s) (fun x _=>(sites x).2.2.1 da dy dz)
  simp only [Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   <- Finset.mul_sum,odd,sj,sa,so,sk,sp,sd] at ch
  linarith only [ch,ol,up]
 right
 obtain ⟨s,ol,oi,_,odd,sa,_,_,_,sv,sr,_,_⟩:=d.siteSums D ad cap d.a d.a d.an d.an
 have ch:=Finset.sum_le_sum (s:=s) (fun x _=>(sites x).2.2.2 da dy dz)
 simp only [Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,
  <- Finset.mul_sum,odd,oi,sa,sv,sr] at ch
 linarith only [ch,ol]
end Data
namespace Data
variable (d:Data)
theorem liveTotal (D:ubN) (ad:d.a=planeMap (D.gj 2)) (cap:∀i,D.k i≤3)
 {dd hh mm ww b g:E} (bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2) (bn:b≠0)
 (gl:g^2=d.lam) (gd:rationalDerivative g=0)
 (kd:rationalDerivative d.k=0) (vd:rationalDerivative d.V=0) (qd:rationalDerivative d.Q=0)
 (fl:rationalDerivative (d.R*d.T)=0) (hn:d.aux≠0)
 (ddn:dd≠0) (aq:hh≠0) (df:rationalDerivative dd≠0) (mf:rationalDerivative mm=0)
 (am:hh=1/dd+mm*dd+g*d.a*d.V/d.P*dd)
 (w2:hh^2=d.Q*d.o+d.o^2*ww^2) (wf:rationalDerivative ww=0)
 (ed:2*spatialDegree dd=spatialDegree d.o+spatialDegree d.V+2*spatialDegree d.P-spatialDegree d.aux)
 (eh:2*spatialDegree hh=spatialDegree d.k+spatialDegree d.V+spatialDegree d.o-2*spatialDegree d.P)
 (top:spatialDegree d.aux+(spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V)<=
  2*spatialDegree d.a+6*spatialDegree d.P)
 (site:∀x:L,0≤ -8*(atX x d.a-atX x d.a%2)-28*atX x d.P+10*atX x d.V+atX x d.R+
  123*ucY D x-28*uem D x-54*uk3 D x+14*(atX x d.aux+atX x (rationalDerivative dd))):
 liveCut (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.P) (spatialDegree d.V)
  (spatialDegree d.R) (spatialDegree d.T) ((D.n0+D.n1:ℕ):ℤ) D.n1 (spatialDegree b)
  (uby.denominator (D.gj 2)).natDegree D.n3:=by
 unfold liveCut
 dsimp only
 intro t bc xa term gap
 have dp:spatialDegree d.P=spatialDegree d.k+spatialDegree d.T:=uc8 d.kn d.tn
 have up (np:rationalDerivative (d.a*d.P)≠0):
  2*spatialDegree (rationalDerivative (d.a*d.P))+2*spatialDegree d.R<=
   2*spatialDegree d.P+(t+spatialDegree d.o):=by
  have h:=d.xaF bg bn gl qd gd kd fl np
  clear * - h xa term bc dp
  omega
 let τ:=2*spatialDegree d.a+6*spatialDegree d.P-(spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V)
 let lim:=4*τ+2*t-2+2*spatialDegree d.o+2*(spatialDegree d.o+spatialDegree d.V+
  2*spatialDegree d.P-τ)-2*(spatialDegree d.k+spatialDegree d.V+spatialDegree d.o-2*spatialDegree d.P)
 have bill:4*spatialDegree (rationalDerivative dd)<=lim-4*spatialDegree d.aux:=by
  apply liveBill ddn aq df mf am
  ·intro nh
   unfold lim τ
   rcases d.zlM bg bn w2 wf nh with h|h <;> linarith only [h,top,ed,eh,bc,term]
  ·intro nr
   have h:=d.rrGrowth g gl gd vd t up nr
   unfold lim τ
   linarith only [h,ed,eh,Int.add_one_le_of_lt gap]
 obtain ⟨s,ol,oi,sj,odd,sa,_,_,sp,sv,sr,sd,sc⟩:=d.siteSums D ad cap _ _ df hn
 have ch:=Finset.sum_le_sum (s:=s) (fun x _=>site x)
 simp only [Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,
  <- Finset.mul_sum,odd,sj,oi,sa,sp,sv,sr,sd,sc] at ch
 unfold lim τ at bill
 linarith only [ch,ol,bill,dp]
theorem sixTotal (D:ubN) (ad:d.a=planeMap (D.gj 2)) (cap:∀i,D.k i≤3)
 {bb:E} (df:rationalDerivative bb≠0)
 (eb:2*spatialDegree bb=4*spatialDegree d.P-spatialDegree d.o-3*spatialDegree d.V)
 (site:∀x:L,0≤atX x d.a-atX x d.a%2+atX x d.o-7*atX x d.P+7*atX x d.V+atX x d.R+
  8*ucY D x-2*uem D x-8*uk3 D x+2*atX x (rationalDerivative bb)):
 sixCut (spatialDegree d.a) (spatialDegree d.P) (spatialDegree d.V) (spatialDegree d.R)
  ((D.n0+D.n1:ℕ):ℤ) D.n1 (uby.denominator (D.gj 2)).natDegree D.n3:=by
 obtain ⟨s,ol,oi,sj,odd,sa,so,_,sp,sv,sr,sd,_⟩:=d.siteSums D ad cap _ d.a df d.an
 have ch:=Finset.sum_le_sum (s:=s) (fun x _=>site x)
 simp only [Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,
  <- Finset.mul_sum,odd,sj,oi,sa,so,sp,sv,sr,sd] at ch
 unfold sixCut
 linarith only [ch,ol,eb,ujh bb df]
end Data
def K5I (a o p v r t u l i b z j cost:ℤ):Prop:=
 let w:=a+v+4*l-4*j-z
 let q:=-a+o-2*p+2*v-4*i+16*l+2*j+(2*a+6*p-(o+2*r+v))+z
 let g:=a+2*v-4*i+10*l-8*j+z
 let h:=a+p+r-i+5*l-2*j-z
 (0<=4*(w+2*t-u)+cost\/0<=w+2*t-u+2)\/
 ((0<=2*q+b+2*o-4*(a+r)\/0<=q+4+2*o-2*(a+r)\/
  0<=q+2*(a+3*p-o-r-v-p-a-r)\/0<=q+2*(o+2*v-a-3*p))/\liveCut a o p v r t l i b z j)\/
 (0<=g+2*p-o-2*r-v/\sixCut a p v r l i z j)\/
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
 (h:∀x:L,0<=-atX x d.a+atX x d.o-2*atX x d.P+2*atX x d.V-4*uem D x+16*ucY D x+2*uk3 D x+atX x d.aux+(atX x d.a%2)+2*atX x y):0<=-spatialDegree d.a+spatialDegree d.o-2*spatialDegree d.P+2*spatialDegree d.V-4*(D.n1:ℤ)+16*((D.n0:ℤ)+D.n1)+2*(D.n3:ℤ)+spatialDegree d.aux+((uby.denominator (D.gj 2)).natDegree:ℤ)+2*spatialDegree y:=by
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
 (gd:rationalDerivative g=0) (gj1:D.gj 1≠0)
 (bv:b=planeMap (D.gj 2*D.gj 1)/planeMap Ndom)
 (extra:∀x:L,wz4 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) (uem D x) (ucY D x))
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
 have fl:=d.liveFlat kd vd zf
 have base (x:L):=d.baseSite D x qd fl (sites x) (credits x) (extra x)
 have orders (x:L):=d.liveOrders x aa io uv gg ss hn aan ion uvn ggn ssn aj ab ai al ak
 have rel:rationalDerivative (xx+bb)=rationalDerivative dd:=by
  have e:xx+bb=zz+dd:=by rw[zident,add_right_comm xx dd bb,add_assoc (xx+bb),CharTwo.add_self_eq_zero,add_zero]
  rw[e,ufR,zf,zero_add]
 by_cases df:rationalDerivative dd=0
 swap
 ·left
  refine ⟨?_,d.liveTotal D ad cap bg bn gl gd kd vd qd fl hn ddn aq df mf am w2 wf
   (by linarith only [ddd,dio,dss]) (by linarith only [dhh,dio,dgg]) top ?_⟩
  swap
  ·intro x
   obtain ⟨ed,ex,eb,_⟩:=orders x
   exact d.live25 x _ _ _ (base x) dn hn ae dd xx bb ddn xxn bbn df rel ed ex eb
  have der:rationalDerivative (1/dd)+rationalDerivative (rr*dd)+rationalDerivative hh=mm*rationalDerivative dd:=by
   have deq:=congrArg rationalDerivative am
   rw[ufR,ufR,ugO mm,mf,zero_mul,zero_add] at deq
   rw[deq]
   linear_combination (rationalDerivative (1/dd)+rationalDerivative (rr*dd))*CharTwo.two_eq_zero (R:=E)
  have ao:spatialDegree (1/dd)=-spatialDegree dd:=by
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
  refine ⟨?_,d.sixTotal D ad cap (bb:=bb) (by rwa[<-xb]) (by linarith only [dbb,dio,duv]) ?_⟩
  swap
  ·intro x
   obtain ⟨ed,ex,eb,er,eh,cross⟩:=orders x
   exact d.liveSix D x (base x) gj1 ad (by rw[<-bv];exact bg) dn hn dd hh mm rr xx bb ww
    ddn aq rrn xxn bbn am mf df cross xb xf w2 wf ed ex eb er eh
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
 (gd:rationalDerivative g=0) (gj1:D.gj 1≠0)
 (bv:b=planeMap (D.gj 2*D.gj 1)/planeMap Ndom)
 (extra:∀x:L,wz4 (atX x d.a) (atX x d.k) (atX x d.V) (atX x d.R) (atX x d.Q) (uem D x) (ucY D x))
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
 refine ⟨?_,cmp,d.Vpx D ad sites cap credits bg bn gl gd gj1 bv extra kd vd qd wn wc dn hn top⟩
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
  linear_combination cn+(d.V*d.aux*d.o*d.R^2-d.o^2*d.V^4)*CharTwo.two_eq_zero (R:=E)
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
