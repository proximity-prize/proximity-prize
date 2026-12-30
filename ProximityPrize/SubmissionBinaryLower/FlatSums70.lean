import ProximityPrize.SubmissionBinaryLower.FlatPivot70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
open ucP
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
attribute [local irreducible] Ndom
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private lemma uBPf (x y z:E)(a:x+y+z≠0):
 spatialDegree (x+y+z)<=max (max (spatialDegree x) (spatialDegree y)) (spatialDegree z):=by by_cases c:x+y=0;{rw[c,zero_add];exact le_max_right _ _};exact (ukm a).trans (max_le_max (ukm c) le_rfl)
namespace Data
variable (d:Data)
lemma uBlL {b g:E}(n:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)(f:b≠0)(p:d.den≠0)(q:d.num=0)(j:g^2=d.lam)(z:rationalDerivative d.root≠0):
  4*spatialDegree (rationalDerivative d.root) <=
   max (max (spatialDegree b+2*spatialDegree d.o) (7+4*spatialDegree d.o))
    (2*(spatialDegree d.a+spatialDegree d.V-spatialDegree d.P)):=by
 obtain ⟨low,high,lp,ls,_,de⟩:=uA9n;have ln:planeMap low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let m:=planeMap high;let h:=d.root+m^2*d.o
 have c:rationalDerivative h=rationalDerivative d.root:=by
  unfold h;rw[ufR,ugO,uhJ,d.od,zero_mul,mul_zero,zero_add,add_zero]
 have l:h≠0:=fun e=>z (by rw[<-c,e,umm])
 have i:h^4=d.lam*b*d.o^2+planeMap low*d.o^4+d.lam*d.a^2*d.V^2/d.P^2:=by
  have sp:d.root^2=d.Q*d.o+g*d.a*d.V/d.P:=(d.spec p q j).2;unfold h
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,sp,add_pow_char _ _ 2,
    add_pow_char _ _ 2,div_pow,mul_pow,mul_pow,mul_pow,j,n,de,map_add,map_pow]
  unfold m;linear_combination ((planeMap high)^8*d.o^4)*CharTwo.two_eq_zero (R:=E)
 have k:=uBPf _ _ _ (i ▸ pow_ne_zero 4 l)
 rw[<-i,udA l,uc8 (mul_ne_zero d.ln f) (pow_ne_zero _ d.onz),
    uc8 d.ln f,udA d.onz,uc8 ln (pow_ne_zero _ d.onz),
    udA d.onz,spatialDegree_algebraMap,
    ufz (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    uc8 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn),
    uc8 d.ln (pow_ne_zero _ d.an),udA d.an,udA d.vn,
    udA d.pn,d.ld] at k
 have db:=ujh h (by rwa[c])
 rw[c] at db;clear*-db k ls;omega
lemma uCNR {b g:E}(q:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)(k:b≠0)(r:d.den≠0)(s:d.num=0)(n:g^2=d.lam)
   {c:E}(t:d.root*d.o=c^2)(z:rationalDerivative c≠0):
  8*spatialDegree (rationalDerivative c)-4*spatialDegree d.o <=
   max (max (spatialDegree b+2*spatialDegree d.o) (15+4*spatialDegree d.o))
    (2*(spatialDegree d.a+spatialDegree d.V-spatialDegree d.P)):=by
 obtain ⟨low,high,lp,ls,_,de⟩:=usP 4 (by decide)
 change low.natDegree<16 at ls;change Ndom=low+high^16 at de;have ln:planeMap low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let m:=(planeMap high)^2;let h:=d.root+m^2*d.o;let U:=c+m*d.o
 have f:rationalDerivative U=rationalDerivative c:=by
  unfold U m;rw[ufR,ugO,uhJ,d.od,zero_mul,mul_zero,zero_add,add_zero]
 have un:U≠0:=fun e=>z (by rw[<-f,e,umm])
 have uu:h*d.o=U^2:=by
  unfold h U;rw[add_pow_char _ _ 2,add_mul,t,mul_pow];ring
 have i:h≠0:=fun e=>pow_ne_zero 2 un (by rw[<-uu,e,zero_mul])
 have j:=congrArg spatialDegree uu;rw[uc8 i d.onz,udA un] at j;norm_num at j
 have l:h^4=d.lam*b*d.o^2+planeMap low*d.o^4+d.lam*d.a^2*d.V^2/d.P^2:=by
  have sp:d.root^2=d.Q*d.o+g*d.a*d.V/d.P:=(d.spec r s n).2;unfold h
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,sp,add_pow_char _ _ 2,
    add_pow_char _ _ 2,div_pow,mul_pow,mul_pow,mul_pow,n,q,de,map_add,map_pow]
  unfold m;linear_combination ((planeMap high)^16*d.o^4)*CharTwo.two_eq_zero (R:=E)
 have p:=uBPf _ _ _ (l ▸ pow_ne_zero 4 i)
 rw[<-l,udA i,uc8 (mul_ne_zero d.ln k) (pow_ne_zero _ d.onz),
    uc8 d.ln k,udA d.onz,uc8 ln (pow_ne_zero _ d.onz),
    udA d.onz,spatialDegree_algebraMap,
    ufz (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    uc8 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn),
    uc8 d.ln (pow_ne_zero _ d.an),udA d.an,udA d.vn,
    udA d.pn,d.ld] at p
 have db:=ujh U (by rwa[f])
 rw[f] at db;clear*-db p ls j;omega
lemma nlim (b:d.num=0):
   2*spatialDegree d.o+4*spatialDegree d.V=2*spatialDegree d.a+6*spatialDegree d.P:=by
 unfold num at b;have e:=eq_neg_of_add_eq_zero_left b;have z:=congrArg spatialDegree e;dsimp only[spatialDegree] at z;rw[map_neg,RatFunc.intDegree_neg] at z;change spatialDegree (d.o^2*d.V^4)=spatialDegree (d.lam*d.a^2*d.P^6) at z
 rw[uc8 (pow_ne_zero _ d.onz) (pow_ne_zero _ d.vn),udA d.onz,
  udA d.vn,uc8 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn),
  uc8 d.ln (pow_ne_zero _ d.an),udA d.an,udA d.pn,d.ld] at z
 norm_num at z;exact z
lemma nup (b:d.num≠0):
   spatialDegree d.num<=max (2*spatialDegree d.o+4*spatialDegree d.V)
     (2*spatialDegree d.a+6*spatialDegree d.P):=by
 unfold num at b;have z:=ukm b
 rw[uc8 (pow_ne_zero _ d.onz) (pow_ne_zero _ d.vn),udA d.onz,
  udA d.vn,uc8 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn),
  uc8 d.ln (pow_ne_zero _ d.an),udA d.an,udA d.pn,d.ld] at z
 norm_num only[Nat.cast_ofNat,zero_add] at z;exact z
lemma dbig (h:2*spatialDegree d.P<spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V):
   d.den≠0 /\ spatialDegree d.den=spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V:=by
 have a:spatialDegree (d.o*d.R^2*d.V)=spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V:=by
  rw[uc8 (mul_ne_zero d.onz (pow_ne_zero _ d.rn)) d.vn,
    uc8 d.onz (pow_ne_zero _ d.rn),udA d.rn]
  norm_num
 rw[<-a] at h ⊢
 exact usV (pow_ne_zero _ d.pn) (mul_ne_zero (mul_ne_zero d.onz (pow_ne_zero _ d.rn)) d.vn)
   (by rw[udA d.pn];norm_num;exact h)
end Data
namespace Data
variable (d:Data)
private lemma uDH6 {a o p v r i l j w y:ℤ}(q:l=0\/l=1)(e:i<=l)(k:0<=a)(m:0<=o)(n:-3*l<=p)(f:o%2=0)(g:o+2*v=a+3*p)(credit:j=0\/j=1 /\ 4-3*l<=p)(h:w=2*a+3*r+p-v)(c:0<=2*w \/ a+v-p<=2*w)(d:w%2=0)(dy:2*y=w+o):
  a+p-v+r-l+j<=y-y%2:=by
 have h1:0<=y:=by rcases c with hh|hh <;> omega
 have h2:0<=p+3*l-3*j:=by rcases credit with rfl|⟨rfl,_⟩ <;> omega
 have h3:2*(y+p)=3*(a+r+2*p-v):=by omega
 have h4:3*(y%2)<=y+p+3*l-3*j:=by
  have b:y%2=0\/y%2=1:=by omega
  have dv:y+p+3*l-3*j=3*(y+p-(a+r+2*p-v)+l-j):=by omega
  clear*-h1 h2 b dv;omega
 omega
private lemma uDCM {a o p v r i l w:ℤ}(c:i<=l)(j:0<=a)(d:o%2=0)(f:v%2=0)(e:o+2*v=a+3*p)(h:w=2*a+3*r+p-v)(g:2*max 0 (-(a+2*r))<=a-a%2+2*l)(n:l=0\/l=1):
  p+r+i-v-l<=w-w%2:=by
 have b:w%2=(a+r)%2:=by omega
 have k:0<=a+r:=by omega
 have m:w%2<=2*(a+r):=by rw[b];omega
 omega
lemma uAlO (x:L) {i l:ℤ}(s:Site d x i l)(w:d.den≠0)(nn:d.num=0) {g:E}(q:g^2=d.lam):
  atX x d.o+2*atX x d.V=atX x d.a+3*atX x d.P /\
  atX x d.root=2*atX x d.a+3*atX x d.R+atX x d.P-atX x d.V /\
  (0<=2*atX x d.root \/ atX x d.a+atX x d.V-atX x d.P<=2*atX x d.root):=by
 obtain ⟨r,eq⟩:=d.spec w nn q;have z:g≠0:=fun e=>d.ln (by rw[<-q,e];simp)
 have f:=en70 z;have c:=en70 d.an;have k:=en70 d.vn;have j:=en70 d.pn
 have v:=en70 d.onz;have n:=en70 d.rn;have m:=en70 d.ln
 have go:ord x (ext g)=0:=by
  have y:=d.lo x;rw[<-q,map_pow,ord_pow x f] at y;omega
 have p:=congrArg (fun u=>ord x (ext u)) r
 rw[map_mul,map_pow,map_mul,map_mul,map_pow,ord_mul x v (pow_ne_zero _ k),ord_pow x k,
  ord_mul x (mul_ne_zero f c) (pow_ne_zero _ j),ord_mul x f c,ord_pow x j,go] at p
 norm_num at p
 have t:=oa x (pow_ne_zero 2 (en70 d.nzroot)) (a:=ext d.Q*ext d.o)
    (b:=ext g*ext d.a*ext d.V/ext d.P)
    (by rw[<-map_pow];unfold root;rw[eq,map_add,map_mul,map_div₀,map_mul,map_mul])
 rw[ord_pow x (en70 d.nzroot),ord_mul x (en70 d.qn) v,
     ord_div x (mul_ne_zero (mul_ne_zero f c) k) j,
     ord_mul x (mul_ne_zero f c) k,ord_mul x f c,go] at t
 have h:atX x d.root=2*atX x d.a+3*atX x d.R+atX x d.P-atX x d.V:=by
  unfold atX root
  rw[map_div₀,map_mul,map_mul,map_mul,map_pow,map_pow,
     ord_div x (mul_ne_zero (mul_ne_zero (mul_ne_zero m (pow_ne_zero _ c)) (pow_ne_zero _ n)) j) k,
     ord_mul x (mul_ne_zero (mul_ne_zero m (pow_ne_zero _ c)) (pow_ne_zero _ n)) j,
     ord_mul x (mul_ne_zero m (pow_ne_zero _ c)) (pow_ne_zero _ n),
     ord_mul x m (pow_ne_zero _ c),ord_pow x c,ord_pow x n,d.lo]
  norm_num
 have hq:=s.hq;have ho:=s.ho;refine ⟨p,h,?_⟩;clear*-t hq ho;unfold atX at *;norm_num at t;omega
lemma uD2D (x:L) {i l:ℤ}(s:Site d x i l)(b:d.den≠0)(m:d.num=0) {g:E}(f:g^2=d.lam)(j:ℤ)(credit:j=0 \/ j=1 /\ 4-3*l<=atX x d.k /\ 4-3*l<=atX x d.P /\
    4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R))):
  atX x d.a%2+4*j<=atX x d.P+4*l:=by have c:atX x d.o%2=0:=even70 x d.onz d.od;have e:=(d.uAlO x s b m f).1;have lo:=s.lo;have h:=s.ht;clear*-lo h c e credit;rcases credit with rfl|⟨rfl,_,_,_⟩ <;> omega
lemma uCNN (x:L) {i l:ℤ}(s:Site d x i l)(c:d.den≠0)(f:d.num=0) {g:E}(e:g^2=d.lam)(j:ℤ)(credit:j=0 \/ j=1 /\ 4-3*l<=atX x d.k /\ 4-3*l<=atX x d.P /\
    4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))(z:rationalDerivative d.root=0) {b:E}(yn:b≠0)(n:d.root*d.o=b^2):
  atX x d.a+atX x d.P-atX x d.V+atX x d.R-l+j<=atX x b-atX x b%2:=by
 obtain ⟨eq,h,ww⟩:=d.uAlO x s c f e;have m:=en70 d.onz
 have dy:2*atX x b=atX x d.root+atX x d.o:=by
  unfold atX;rw[<-ord_mul x (en70 d.nzroot) m,<-map_mul,n,map_pow,ord_pow x (en70 yn)];norm_num
 exact uDH6 s.lo s.sub s.ha s.ho s.ht (even70 x d.onz d.od) eq
  (credit.imp_right fun hh=>⟨hh.1,hh.2.2.1⟩) h ww (even70 x d.nzroot z) dy
lemma uBlB (x:L) {i l:ℤ}(s:Site d x i l)(a:d.den≠0)(c:d.num=0) {g:E}(b:g^2=d.lam)(z:rationalDerivative d.root≠0):
  atX x d.P+atX x d.R+i-atX x d.V-l<=atX x (rationalDerivative d.root):=by obtain ⟨eq,h,_⟩:=d.uAlO x s a c b;apply le_trans (uDCM s.sub s.ha (even70 x d.onz d.od) s.ev eq h s.fj s.lo);unfold atX;rw[<-uh8];apply ugV x (en70 d.nzroot);rw[uh8];exact en70 z
end Data
namespace Data
lemma zln (x:L) {a b:E}(c:a≠0)(d:b≠0):atX x (a*b)=atX x a+atX x b:=by unfold atX;rw[map_mul,ord_mul x (en70 c) (en70 d)]
lemma zlq (x:L) {a b:E}(c:a≠0)(d:b≠0):atX x (a/b)=atX x a-atX x b:=by unfold atX;rw[map_div₀,ord_div x (en70 c) (en70 d)]
lemma zlp (x:L) {a:E}(b:a≠0)(n:ℕ):atX x (a^n)=n*atX x a:=by unfold atX;rw[map_pow,ord_pow x (en70 b)]
lemma zlK (x:L) {a b c:E}(d:c≠0)(e:c=a+b):
 min (atX x a) (atX x b)<=atX x c:=by apply oa x (en70 d);rw[e,map_add]
lemma zlw (x:L) {a b c:E}(g:c≠0)(d:a≠0)(f:b≠0)(e:c=a+b):
 min (atX x a) (atX x b)<=atX x c/\min (atX x c) (atX x b)<=atX x a/\
 min (atX x c) (atX x a)<=atX x b:=by refine ⟨zlK x g e,zlK x d ?_,zlK x f ?_⟩;{rw[e,add_assoc,CharTwo.add_self_eq_zero,add_zero]};{rw[e,add_comm a,add_assoc,CharTwo.add_self_eq_zero,add_zero]}
lemma zls (x:L) {a:E}(b:a≠0)(c:rationalDerivative a≠0):
 atX x a-atX x a%2<=atX x (rationalDerivative a):=by
 unfold atX;rw[<-uh8];apply ugV x (en70 b);rw[uh8];exact en70 c
lemma zlx {a k p v r l j:ℤ}(b:v%2=0)(d:-3*l<=p)(c:2*max 0 (-(a+2*r))<=a-a%2+2*l)(credit:j=0\/j=1/\4-3*l<=k/\4-3*l<=p/\4<=v+max 0 (-(a+2*r)))
 :
  0<=a+v+4*l-4*j-a%2+(r+p-v-(r+p-v)%2):=by
 omega
lemma zly {a q o k p v r i l j h e:ℤ}(b:l=0\/l=1)(m:i<=l)(c:v%2=0)(w:i=0\/i=1)(ek:k%2=0)(d:o%2=0)(hk:-2*l<=k)(fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)(hq:0<=q)(f:h%2=0)(ze:(r+p-v)%2=0)(n:0<=a)(ho:0<=o)(aa:a<=2*o+2)(s:-3*l<=p)(t:i<=2*v+8*l+a)(v0:-4*l<=v+max 0 (-(a+2*r)))(credit:j=0\/j=1/\4-3*l<=k/\4-3*l<=p/\4<=v+max 0 (-(a+2*r)))(uord0:min (o+2*r) (q+2*(p-k))<=v-k)(al:min (v-k) (q+2*(p-k))<=o+2*r)(z:min (v-k) (o+2*r)<=q+2*(p-k))(ag:min (k) (2*a+4*r)<=q+(v-k))(ai:min (q+(v-k)) (2*a+4*r)<=k)(y:min (q+(v-k)) (k)<=2*a+4*r)(am:min (2*p) (o+2*r+v)<=e)(af:min (e) (o+2*r+v)<=2*p)(ak:min (k+2*o+2*v) (2*a+2*p+e)<=h)(ae:min (h) (k+2*o+2*v)<=2*a+2*p+e)(ac:a-a%2<=2*q)
 :
  let dd:=o/2+v+p-(h+v)/2;let bb:=2*p-o/2-3*(v/2);let xx:=a-(h+v+o)/2+4*p-v
  0<= -a+o-2*p+2*v-4*i+16*l+2*j+h+a%2+2*(max (dd-dd%2) (min (bb-bb%2) (xx-xx%2))-dd):=by
 have ad:k+2*o+2*v<=h\/2*a+4*p<=h\/2*a+2*p+o+2*r+v<=h:=by clear*-ak am;omega
 have jn:0<=j:=by clear*-credit;omega
 suffices (a/2+v/2)%2<= -(a/2)+o/2-p+v-2*i+8*l+h/2\/
    ((a/2+v/2)%2<= -(a/2)-o/2-v-2*i+8*l+2*(h/2)/\
     (a/2+v/2)%2<=a-a/2-o/2-v-2*i+8*l+2*p+h/2) by
  clear*-this c d f jn;dsimp only;omega
 rcases ad with g|g|g
 .clear*-g w y z hk fj hq ac ai al v0 s ek aa ho b m t c f d n
  by_contra! no
  have nt:-(a/2)+o/2-p+v-2*i+8*l+h/2<=0:=by clear*-no;omega
  have ny:-(a/2)-o/2-v-2*i+8*l+2*(h/2)<=0\/a-a/2-o/2-v-2*i+8*l+2*p+h/2<=0:=by clear*-no;omega
  suffices a/2=0/\v/2= -2*l/\0<= -(a/2)-o/2-v-2*i+8*l+2*(h/2) by
   clear*-this no n c d f m b s g;rcases b with rfl|rfl <;> omega
  clear no;rw[min_le_iff] at ai al;have x:a<=3:=by rcases b with rfl|rfl <;> omega
  have vl:-4*l<=v:=by clear*-x t c w;omega
  by_cases gg:k= -2*l <;> rcases b with rfl|rfl <;> by_cases g1:a<=1 <;> omega
 .clear*-g s c ho n b m t f d
  rcases b with rfl|rfl <;> omega
 .clear*-g w ho ek fj v0 y z d s hk aa hq n b m t f c
  by_contra! no
  have nt:-(a/2)+o/2-p+v-2*i+8*l+h/2<=0:=by clear*-no;omega
  have ny:-(a/2)-o/2-v-2*i+8*l+2*(h/2)<=0\/a-a/2-o/2-v-2*i+8*l+2*p+h/2<=0:=by clear*-no;omega
  suffices a/2=0/\v/2= -2*l/\0<= -(a/2)+o/2-p+v-2*i+8*l+h/2 by
   clear*-this no n c d f m b s g;rcases b with rfl|rfl <;> omega
  clear no;rw[min_le_iff] at y z;have x:a<=3:=by rcases b with rfl|rfl <;> omega
  have vl:-4*l<=v:=by clear*-x t c w;omega
  by_cases gg:k= -2*l <;> rcases b with rfl|rfl <;> by_cases g1:a<=1 <;> omega
lemma zlz {a q o k p v r i l j h:ℤ}(m:l=0\/l=1)(z:i<=l)(f:v%2=0)(y:i=0\/i=1)(ek:k%2=0)(g:0<=q)(ho:0<=o)(ha:0<=a)(w:a<=2*o+2)(hk:-2*l<=k)(ht:-3*l<=p)(hv:i<=2*v+8*l+a)(fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)(v0:-4*l<=v+max 0 (-(a+2*r)))(credit:j=0\/j=1/\4-3*l<=k/\4-3*l<=p/\4<=v+max 0 (-(a+2*r)))(b:o%2=0)(uord0:min (o+2*r) (q+2*(p-k))<=v-k)(uord2:min (v-k) (o+2*r)<=q+2*(p-k))(n:min (k) (2*a+4*r)<=q+(v-k))(s:min (q+(v-k)) (2*a+4*r)<=k)(t:min (q+(v-k)) (k)<=2*a+4*r)(x:a-a%2<=2*q)(ze:(r+p-v)%2=0)(c:(o/2+v+p-(h+v)/2)%2=0)
 :
  0<=a+2*v-4*i+10*l-8*j+a%2-2*((a+(h+v+o)/2)%2):=by
 have e:v%2=0:=by omega
 have d:(a+(h+v+o)/2)%2=(a+p)%2:=by clear*-c b e;omega
 rw[d];clear h c d f g b;rcases m with rfl|rfl <;> rcases credit with rfl|⟨rfl,c1,c2,c3⟩ <;> by_cases a2:a+2*r<0 <;> omega
lemma zlA {a q o k p v r i l j:ℤ}(s:i=0\/i=1)(t:i<=l)(h:l=0\/l=1)(x:k%2=0)(hk:-2*l<=k)(v0:-4*l<=v+max 0 (-(a+2*r)))(m:a<=2*o+2)(z:0<=a)(hq:0<=q)(ho:0<=o)(f:v%2=0)(ht:-3*l<=p)(hv:i<=2*v+8*l+a)(y:2*max 0 (-(a+2*r))<=a-a%2+2*l)(credit:j=0\/j=1/\4-3*l<=k/\4-3*l<=p/\4<=v+max 0 (-(a+2*r)))(e:min (v-k) (o+2*r)<=q+2*(p-k))(c:min (q+(v-k)) (2*a+4*r)<=k)(d:min (q+(v-k)) (k)<=2*a+4*r)(ze:(r+p-v)%2=0)(g:(k-2*p)%4=0)
 :
  0<=a+p+r-i+5*l-2*j-a%2-2*((k+r-p)/2%2):=by
 have w:((k+r-p)/2%2)=(p+r)/2%2:=by clear*-g;omega
 rw[w];have n:(r+p)%2=0:=by clear*-f ze;omega
 clear w ze
 by_contra! no
 have b:a=3/\p=0/\r= -2:=by
  clear e c d;rcases h with rfl|rfl <;> rcases credit with rfl|⟨rfl,c1,c2,c3⟩ <;> by_cases o:a<=3 <;> omega
 obtain ⟨rfl,rfl,rfl⟩:=b;omega
lemma zlB {a q o k p v r i l j:ℤ}(f:l=0\/l=1)(n:i<=l)(m:i=0\/i=1)(hq:0<=q)(w:-2*l<=k)(hv:i<=2*v+8*l+a)(aa:a<=2*o+2)(ha:0<=a)(x:0<=o)(t:k%2=0)(ev:v%2=0)(y:-3*l<=p)(fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)(v0:-4*l<=v+max 0 (-(a+2*r)))(ad:i=1→a=1->v= -4->0<=r)(credit:j=0\/j=1/\4-3*l<=k/\4-3*l<=p/\4<=v+max 0 (-(a+2*r)))(d:min (o+2*r) (q+2*(p-k))<=v-k)(c:min (k) (2*a+4*r)<=q+(v-k))(b:min (q+(v-k)) (2*a+4*r)<=k)(g:a-a%2<=2*q)(ac:i=1→a+2*r< -1→a+2*r-2<=v)(s:(a+p)%2=0)(z:(k+r-p)%4=0)
 :
  0<=17*a+19*v+10*r-38*i+100*l-76*j-31*(a%2):=by
 by_contra! no
 have h:a<=3/\(a=1\/a=3):=by
  clear d c b;rcases f with rfl|rfl <;> rcases credit with rfl|⟨rfl,c1,c2,c3⟩ <;> by_cases o:a<=3 <;> omega
 have e:(a=1/\r=1/\(v=4/\l=0\/v=0/\l=0\/v= -4/\l=1))\/(a=3/\r= -1/\v= -4/\l=1):=by
  clear d c b;rcases h.2 with rfl|rfl <;> rcases f with rfl|rfl <;> rcases credit with rfl|⟨rfl,c1,c2,c3⟩ <;> omega
 clear*-credit no n m e g d c b t z w y x s;rcases e with ⟨rfl,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,rfl,rfl,rfl⟩ <;> omega
lemma zlC {a q o k p v r i l j:ℤ}(f:l=0\/l=1)(s:i<=l)(y:v%2=0)(m:i=0\/i=1)(ho:0<=o)(hk:-2*l<=k)(fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)(v0:-4*l<=v+max 0 (-(a+2*r)))(hv:i<=2*v+8*l+a)(ha:0<=a)(hq:0<=q)(h:a<=2*o+2)(x:k%2=0)(ht:-3*l<=p)(n:i=1→a=1->v= -4->0<=r)(credit:j=0\/j=1/\4-3*l<=k/\4-3*l<=p/\4<=v+max 0 (-(a+2*r)))(c:o%2=0)(uord1:min (v-k) (q+2*(p-k))<=o+2*r)(uord2:min (v-k) (o+2*r)<=q+2*(p-k))(g:min (q+(v-k)) (k)<=2*a+4*r)(b:o+2*v=a+3*p)(d:(2*a+3*r+p-v)%2=0)(e:((2*a+3*r+p-v+o)/2)%2=0)
 :
  0<=a+o+p+2*r-8*i+8*l-8*j-4*(a%2):=by
 have par:(a+r-v)%4=0:=by
  have t:(3*(a+r-v))%4=0:=by clear*-b d e c;omega
  clear*-t;have u:3*(a+r-v)=4*(3*(a+r-v)/4):=by omega
  have cut:a+r-v=4*(a+r-v)-3*(a+r-v):=by omega
  rw[cut,u];omega
 have ar:a%2=p%2:=by clear*-b c;omega
 suffices 0<=a+r-v+2*(p-p%2)-4*(i-l+j) by clear*-this ar b;omega
 clear e d ar;rcases f with rfl|rfl <;> rcases credit with rfl|⟨rfl,c1,c2,c3⟩ <;> by_cases w:p%2=0 <;> by_cases z:v<=4 <;> omega
structure SquareOrderBounds (d:Data) (x:L):Prop where
 uord:min (atX x d.o+2*atX x d.R) (atX x d.Q+2*(atX x d.P-atX x d.k))<=atX x d.V-atX x d.k/\min (atX x d.V-atX x d.k) (atX x d.Q+2*(atX x d.P-atX x d.k))<=atX x d.o+2*atX x d.R/\min (atX x d.V-atX x d.k) (atX x d.o+2*atX x d.R)<=atX x d.Q+2*(atX x d.P-atX x d.k)
 keyord:min (atX x d.k) (2*atX x d.a+4*atX x d.R)<=atX x d.Q+(atX x d.V-atX x d.k)/\min (atX x d.Q+(atX x d.V-atX x d.k)) (2*atX x d.a+4*atX x d.R)<=atX x d.k/\min (atX x d.Q+(atX x d.V-atX x d.k)) (atX x d.k)<=2*atX x d.a+4*atX x d.R
lemma squareOrderBounds (d:Data)(x:L):SquareOrderBounds d x:=by
 have u:=zlw x d.un (mul_ne_zero d.onz (pow_ne_zero 2 d.rn)) (mul_ne_zero d.qn (pow_ne_zero 2 d.tn)) d.rel;rw[zln x d.onz (pow_ne_zero _ d.rn),zln x d.qn (pow_ne_zero _ d.tn),zlp x d.rn,zlp x d.tn] at u;have e:=zlw x (mul_ne_zero d.qn d.un) d.kn (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero 2 d.an)) (pow_ne_zero 4 d.rn)) d.key;rw[zln x d.qn d.un,zln x (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.rn),zln x d.ln (pow_ne_zero _ d.an),zlp x d.an,zlp x d.rn,show atX x d.lam=0 from d.lo x] at e;norm_num only[Nat.cast_ofNat,zero_add] at u e;constructor <;>rw[d.atV] <;>try rw[d.atP]
 .clear*-u;omega
 .clear*-e;omega
structure Extra75 (d:Data) (x:L):Prop where
 denord:min (2*atX x d.P) (atX x d.o+2*atX x d.R+atX x d.V)<=atX x d.den/\min (atX x d.den) (atX x d.o+2*atX x d.R+atX x d.V)<=2*atX x d.P/\min (atX x d.den) (2*atX x d.P)<=atX x d.o+2*atX x d.R+atX x d.V
 auxord:min (atX x d.k+2*atX x d.o+2*atX x d.V) (2*atX x d.a+2*atX x d.P+atX x d.den)<=atX x d.aux/\min (atX x d.aux) (2*atX x d.a+2*atX x d.P+atX x d.den)<=atX x d.k+2*atX x d.o+2*atX x d.V/\min (atX x d.aux) (atX x d.k+2*atX x d.o+2*atX x d.V)<=2*atX x d.a+2*atX x d.P+atX x d.den
lemma zlD (d:Data)(x:L)(a:d.den≠0)(b:d.aux≠0):Extra75 d x:=by have u:=zlw x a (pow_ne_zero 2 d.pn) (mul_ne_zero (mul_ne_zero d.onz (pow_ne_zero 2 d.rn)) d.vn) rfl;rw[zlp x d.pn,zln x (mul_ne_zero d.onz (pow_ne_zero _ d.rn)) d.vn,zln x d.onz (pow_ne_zero _ d.rn),zlp x d.rn] at u;have h:=zlw x b (mul_ne_zero (mul_ne_zero d.kn (pow_ne_zero 2 d.onz)) (pow_ne_zero 2 d.vn)) (mul_ne_zero (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero 2 d.an)) (pow_ne_zero 2 d.pn)) a) rfl;rw[zln x (mul_ne_zero d.kn (pow_ne_zero _ d.onz)) (pow_ne_zero _ d.vn),zln x d.kn (pow_ne_zero _ d.onz),zlp x d.onz,zlp x d.vn,zln x (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn)) a,zln x (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn),zln x d.ln (pow_ne_zero _ d.an),zlp x d.an,zlp x d.pn,show atX x d.lam=0 from d.lo x] at h;norm_num only[Nat.cast_ofNat,zero_add] at u h;exact ⟨u,h⟩
lemma zlt (w:E)(b:ℤ)(i:w^4+planeMap Ndom≠0)(wc:spatialDegree (w^4+planeMap Ndom)<=b)(g:rationalDerivative w≠0):
 4*spatialDegree (rationalDerivative w)<=b\/4*spatialDegree (rationalDerivative w)<=8:=by
 obtain ⟨low,high,lp,ls,_,de⟩:=usP 3 (by decide)
 change low.natDegree<8 at ls;change Ndom=low+high^8 at de;have h:planeMap low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let f:=w+(planeMap high)^2;have a:rationalDerivative f=rationalDerivative w:=by unfold f;rw[ufR,uhJ,add_zero]
 have d:f≠0:=fun e=>g (by rw[<-a,e,umm])
 have e:f^4=(w^4+planeMap Ndom)+planeMap low:=by
  have p:w^(2^2)+((planeMap high)^2)^(2^2)=(w+(planeMap high)^2)^(2^2):=
   (add_pow_char_pow _ _ 2 2).symm
  change (w+(planeMap high)^2)^(2^2)=_;rw[<-p,<-pow_mul,de,map_add,map_pow];change w^4+(planeMap high)^8=w^4+(planeMap low+(planeMap high)^8)+planeMap low;rw[add_assoc,add_comm (planeMap low),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have up:=ukm (e ▸ pow_ne_zero 4 d);rw[<-e,udA d,spatialDegree_algebraMap] at up;have c:=ujh f (by rwa[a])
 rw[a] at c;clear*-up c wc ls;omega
lemma zlu (w:E)(b:ℤ)(i:w^8+planeMap Ndom≠0)(wc:spatialDegree (w^8+planeMap Ndom)<=b)(g:rationalDerivative w≠0):
 8*spatialDegree (rationalDerivative w)<=b\/8*spatialDegree (rationalDerivative w)<=16:=by
 obtain ⟨low,high,lp,ls,_,de⟩:=usP 4 (by decide)
 change low.natDegree<16 at ls;change Ndom=low+high^16 at de;have h:planeMap low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let f:=w+(planeMap high)^2;have a:rationalDerivative f=rationalDerivative w:=by unfold f;rw[ufR,uhJ,add_zero]
 have d:f≠0:=fun e=>g (by rw[<-a,e,umm])
 have e:f^8=(w^8+planeMap Ndom)+planeMap low:=by
  have p:w^(2^3)+((planeMap high)^2)^(2^3)=(w+(planeMap high)^2)^(2^3):=
   (add_pow_char_pow _ _ 2 3).symm
  change (w+(planeMap high)^2)^(2^3)=_;rw[<-p,<-pow_mul,de,map_add,map_pow];change w^8+(planeMap high)^16=w^8+(planeMap low+(planeMap high)^16)+planeMap low;rw[add_assoc,add_comm (planeMap low),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have up:=ukm (e ▸ pow_ne_zero 8 d);rw[<-e,udA d,spatialDegree_algebraMap] at up;have c:=ujh f (by rwa[a])
 rw[a] at c;clear*-up c wc ls;omega
lemma zlv (x:L) {a b:E}(f:a≠0)(g:b≠0)(c:rationalDerivative (a+b)≠0):
 min (atX x a-atX x a%2) (atX x b-atX x b%2)<=atX x (rationalDerivative (a+b)):=by rw[ufR] at c ⊢;unfold atX;rw[map_add];apply uhn x (by rw[<-map_add];exact en70 c);{by_cases d:rationalDerivative a=0;{left;rw[d,map_zero]};exact .inr (zls x f d)};{by_cases e:rationalDerivative b=0;{left;rw[e,map_zero]};exact .inr (zls x g e)}
lemma zlL {a b c:E}(n:a+b+c≠0)(i j k:ℤ)(p:a≠0->spatialDegree a <= i)(q:b≠0->spatialDegree b <= j)(r:c≠0->spatialDegree c <= k):
 spatialDegree (a+b+c) <= i \/ spatialDegree (a+b+c) <= j \/ spatialDegree (a+b+c) <= k:=by
 have d (u v:E) (hu:u≠0->spatialDegree u<=max (max i j) k) (hv:v≠0->spatialDegree v<=max (max i j) k)
   (hn:u+v≠0):spatialDegree (u+v)<=max (max i j) k:=by
  by_cases u0:u=0
  .rw[u0,zero_add] at hn ⊢;exact hv hn
  by_cases f:v=0
  .rw[f,add_zero] at hn ⊢;exact hu hn
  exact (ukm hn).trans (max_le (hu u0) (hv f))
 have e:=d (a+b) c (d a b (fun h=>(p h).trans ((le_max_left _ j).trans (le_max_left _ k)))
   (fun h=>(q h).trans ((le_max_right i _).trans (le_max_left _ k)))) (fun h=>(r h).trans (le_max_right _ _)) n
 omega
lemma zlM (d:Data) {b a c:E}(k:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)(i:b≠0)(m:a^2=d.Q*d.o+d.o^2*c^2)(n:rationalDerivative c=0)(l:rationalDerivative a≠0):
 4*spatialDegree (rationalDerivative a)<=spatialDegree b+2*spatialDegree d.o\/
 4*spatialDegree (rationalDerivative a)<=8+4*spatialDegree d.o:=by
 obtain ⟨low,high,lp,ls,_,de⟩:=uA9n;have ln:planeMap low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let f:=a+d.o*c+d.o*(planeMap high)^2
 have g:rationalDerivative f=rationalDerivative a:=by
  unfold f;rw[ufR,ufR,ugO,ugO,d.od,n,uhJ];simp
 have j:f≠0:=fun e=>l (by rw[<-g,e,umm])
 have e:f^4=d.lam*b*d.o^2+planeMap low*d.o^4:=by
  unfold f
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,add_pow_char a (d.o*c) 2,m,mul_pow,mul_pow,
   add_assoc (d.Q*d.o) (d.o^2*c^2),CharTwo.add_self_eq_zero,add_zero,
   add_pow_char _ _ 2,mul_pow,mul_pow,k,de,map_add,map_pow]
  linear_combination (planeMap high)^8*d.o^4*CharTwo.two_eq_zero (R:=E)
 have up:=ukm (e ▸ pow_ne_zero 4 j)
 rw[<-e,udA j,uc8 (mul_ne_zero d.ln i) (pow_ne_zero _ d.onz),uc8 d.ln i,udA d.onz,
  uc8 ln (pow_ne_zero _ d.onz),udA d.onz,spatialDegree_algebraMap,d.ld] at up
 have h:=ujh f (by rwa[g])
 rw[g] at h;clear*-up h ls;omega
end Data
def EFlat (Q o:E) : Prop :=
  ∃ e:E,e^2=Q*o ∧ rationalDerivative e=0

def K5I (a o p v r t u l i b z j c:ℤ)(d:Prop):Prop:=
 let w:=a+v+4*l-4*j-z;let q:=-a+o-2*p+2*v-4*i+16*l+2*j+(2*a+6*p-(o+2*r+v))+z;let g:=a+2*v-4*i+10*l-8*j+z;let h:=a+p+r-i+5*l-2*j-z
 (0<=4*(w+2*t-u)+c\/0<=w+2*t-u+2)\/
 ((¬d ∧ 0<=2*q+b+2*o-4*(a+r))\/(¬d ∧ 0<=q+4+2*o-2*(a+r))\/
  0<=q+2*(a+3*p-o-r-v-p-a-r)\/0<=q+2*(o+2*v-a-3*p))\/
 0<=g+2*p-o-2*r-v\/
 (0<=4*h+c-4*(r-t)\/0<=4*h+16-4*(r-t))\/
 0<=17*a+19*v+10*r-38*i+100*l-76*j-31*z
namespace Data
lemma zlE (d:Data)(D:ubN)(g:d.a=planeMap (D.gj 2))(cap:∀i,D.k i<=3) {y:E}(yn:y≠0)(h:∀x:L,0<=atX x d.a+atX x d.V+4*ucY D x-4*uk3 D x-(atX x d.a%2)+atX x y):0<=spatialDegree d.a+spatialDegree d.V+4*((D.n0:ℤ)+D.n1)-4*(D.n3:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ)+spatialDegree y:=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.V)∪(support (ext y))))));have j:=urE D q Finset.subset_union_left;have m:=u8w D cap q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inl hx)))
 have c:=umP D q;rw[Nat.cast_add] at c;have e:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inl hx))))
 have f:(∑x∈q,ord x (ext d.a)%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[g,unq jK (D.gj 2) D.ucc q e,Nat.cast_sum];apply Finset.sum_congr rfl;intro x _;rw[ucj];omega
 have l:=ujZ _ d.an q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inl hx)))))
 have n:=ujZ _ d.vn q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inl hx))))))
 have o:=ujZ _ yn q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr hx))))))
 have b:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,atX,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,j,m,f,l,n,o] at b;linarith only[b,c]
lemma zlF (d:Data)(D:ubN)(g:d.a=planeMap (D.gj 2))(cap:∀i,D.k i<=3)(j:d.aux≠0) {y:E}(yn:y≠0)(h:∀x:L,0<= -atX x d.a+atX x d.o-2*atX x d.P+2*atX x d.V-4*uem D x+16*ucY D x+2*uk3 D x+atX x d.aux+(atX x d.a%2)+2*atX x y):0<= -spatialDegree d.a+spatialDegree d.o-2*spatialDegree d.P+2*spatialDegree d.V-4*(D.n1:ℤ)+16*((D.n0:ℤ)+D.n1)+2*(D.n3:ℤ)+spatialDegree d.aux+((uby.denominator (D.gj 2)).natDegree:ℤ)+2*spatialDegree y:=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.o)∪(support (ext d.P)∪(support (ext d.V)∪(support (ext d.aux)∪(support (ext y)))))))));have l:=urE D q Finset.subset_union_left;have n:=u8w D cap q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inl hx)))
 have c:=umP D q;rw[Nat.cast_add] at c;have e:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inl hx))))
 have f:(∑x∈q,ord x (ext d.a)%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[g,unq jK (D.gj 2) D.ucc q e,Nat.cast_sum];apply Finset.sum_congr rfl;intro x _;rw[ucj];omega
 have m:=ujZ _ d.an q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inl hx)))))
 have p:=ujZ _ d.onz q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inl hx))))))
 have sp:=ujZ _ d.pn q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
 have r:=ujZ _ d.vn q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr (.inr (.inl hx))))))))
 have sh:=ujZ _ j q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))))
 have t:=ujZ _ yn q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hx)))))))))
 have b:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,atX,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,l,n,f,m,p,sp,r,sh,t] at b;linarith only[b,c]
lemma zlG (d:Data)(D:ubN)(g:d.a=planeMap (D.gj 2))(cap:∀i,D.k i<=3) {y:E}(yn:y≠0)(h:∀x:L,0<=atX x d.a+2*atX x d.V-4*uem D x+10*ucY D x-8*uk3 D x+(atX x d.a%2)+2*atX x y):0<=spatialDegree d.a+2*spatialDegree d.V-4*(D.n1:ℤ)+10*((D.n0:ℤ)+D.n1)-8*(D.n3:ℤ)+((uby.denominator (D.gj 2)).natDegree:ℤ)+2*spatialDegree y:=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.V)∪(support (ext y))))));have j:=urE D q Finset.subset_union_left;have m:=u8w D cap q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inl hx)))
 have c:=umP D q;rw[Nat.cast_add] at c;have e:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inl hx))))
 have f:(∑x∈q,ord x (ext d.a)%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[g,unq jK (D.gj 2) D.ucc q e,Nat.cast_sum];apply Finset.sum_congr rfl;intro x _;rw[ucj];omega
 have l:=ujZ _ d.an q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inl hx)))))
 have n:=ujZ _ d.vn q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inl hx))))))
 have o:=ujZ _ yn q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr hx))))))
 have b:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,atX,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,j,m,f,l,n,o] at b;linarith only[b,c]
lemma zlH (d:Data)(D:ubN)(g:d.a=planeMap (D.gj 2))(cap:∀i,D.k i<=3) {y:E}(yn:y≠0)(h:∀x:L,0<=atX x d.a+atX x d.P+atX x d.R-uem D x+5*ucY D x-2*uk3 D x-(atX x d.a%2)+2*atX x y):0<=spatialDegree d.a+spatialDegree d.P+spatialDegree d.R-(D.n1:ℤ)+5*((D.n0:ℤ)+D.n1)-2*(D.n3:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ)+2*spatialDegree y:=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.P)∪(support (ext d.R)∪(support (ext y)))))));have j:=urE D q Finset.subset_union_left;have m:=u8w D cap q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inl hx)))
 have c:=umP D q;rw[Nat.cast_add] at c;have e:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inl hx))))
 have f:(∑x∈q,ord x (ext d.a)%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[g,unq jK (D.gj 2) D.ucc q e,Nat.cast_sum];apply Finset.sum_congr rfl;intro x _;rw[ucj];omega
 have l:=ujZ _ d.an q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inl hx)))))
 have sp:=ujZ _ d.pn q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inl hx))))))
 have n:=ujZ _ d.rn q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
 have o:=ujZ _ yn q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr (.inr hx)))))))
 have b:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,atX,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,j,m,f,l,sp,n,o] at b;linarith only[b,c]
lemma zlI (d:Data)(D:ubN)(g:d.a=planeMap (D.gj 2))(cap:∀i,D.k i<=3)(h:∀x:L,0<=17*atX x d.a+19*atX x d.V+10*atX x d.R-38*uem D x+100*ucY D x-76*uk3 D x-31*(atX x d.a%2)):0<=17*spatialDegree d.a+19*spatialDegree d.V+10*spatialDegree d.R-38*(D.n1:ℤ)+100*((D.n0:ℤ)+D.n1)-76*(D.n3:ℤ)-31*((uby.denominator (D.gj 2)).natDegree:ℤ):=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.R)∪(support (ext d.V))))));have j:=urE D q Finset.subset_union_left;have m:=u8w D cap q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inl hx)))
 have c:=umP D q;rw[Nat.cast_add] at c;have e:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inl hx))))
 have f:(∑x∈q,ord x (ext d.a)%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[g,unq jK (D.gj 2) D.ucc q e,Nat.cast_sum];apply Finset.sum_congr rfl;intro x _;rw[ucj];omega
 have l:=ujZ _ d.an q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inl hx)))))
 have n:=ujZ _ d.rn q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inl hx))))))
 have o:=ujZ _ d.vn q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr hx))))))
 have b:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,atX,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,j,m,f,l,n,o] at b;linarith only[b,c]
lemma zlJ (d:Data)(D:ubN)(g:d.a=planeMap (D.gj 2))(cap:∀i,D.k i<=3)(h:∀x:L,0<=atX x d.a+atX x d.o+atX x d.P+2*atX x d.R-8*uem D x+8*ucY D x-8*uk3 D x-4*(atX x d.a%2)):0<=spatialDegree d.a+spatialDegree d.o+spatialDegree d.P+2*spatialDegree d.R-8*(D.n1:ℤ)+8*((D.n0:ℤ)+D.n1)-8*(D.n3:ℤ)-4*((uby.denominator (D.gj 2)).natDegree:ℤ):=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.o)∪(support (ext d.P)∪(support (ext d.R)))))));have j:=urE D q Finset.subset_union_left;have m:=u8w D cap q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inl hx)))
 have c:=umP D q;rw[Nat.cast_add] at c;have e:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inl hx))))
 have f:(∑x∈q,ord x (ext d.a)%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[g,unq jK (D.gj 2) D.ucc q e,Nat.cast_sum];apply Finset.sum_congr rfl;intro x _;rw[ucj];omega
 have l:=ujZ _ d.an q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inl hx)))))
 have n:=ujZ _ d.onz q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inl hx))))))
 have sp:=ujZ _ d.pn q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
 have p:=ujZ _ d.rn q (by intro x hx;simp only[q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr (.inr hx)))))))
 have b:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,atX,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,j,m,f,l,n,sp,p] at b;linarith only[b,c]
lemma zero75 (d:Data)(D:ubN)(n:d.a=planeMap (D.gj 2))(m:∀x:L,Site d x (uem D x) (ucY D x))(cap:∀i,D.k i<=3)(h:∀x:L,uk3 D x=0\/uk3 D x=1/\
  4-3*ucY D x<=atX x d.k/\4-3*ucY D x<=atX x d.P/\
  4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))(t:d.den≠0)(y:d.num=0) {g:E}(w:g^2=d.lam)
 {b:E}(z:rationalDerivative d.root=0)(yn:b≠0)(ys:d.root*d.o=b^2)(zh:rationalDerivative b=0):0<=spatialDegree d.a+spatialDegree d.o+spatialDegree d.P+2*spatialDegree d.R-8*(D.n1:ℤ)+8*((D.n0:ℤ)+D.n1)-8*(D.n3:ℤ)-4*((uby.denominator (D.gj 2)).natDegree:ℤ):=by
 apply zlJ d D n cap;intro x;have s:=m x;have cr:=h x;let l:=ucY D x;let i:=uem D x;let j:=uk3 D x;have f:=squareOrderBounds d x;obtain ⟨rel,rt,_⟩:=d.uAlO x s t y w;have c:=even70 x d.nzroot z;change atX x d.root%2=0 at c;rw[rt] at c;have e:=congrArg (atX x) ys;rw[zln x d.nzroot d.onz,zlp x yn,rt] at e;have yy:=even70 x yn zh;change atX x b%2=0 at yy;have yz:((2*atX x d.a+3*atX x d.R+atX x d.P-atX x d.V+atX x d.o)/2)%2=0:=by clear*-e yy;omega
 exact zlC (a:=atX x d.a) (q:=atX x d.Q) (o:=atX x d.o) (k:=atX x d.k) (p:=atX x d.P) (v:=atX x d.V) (r:=atX x d.R) (i:=i) (l:=l) (j:=j) s.lo s.sub s.ev s.one s.ho s.hk s.fj s.v0 s.hv s.ha s.hq s.keep71 s.ek s.ht s.reg cr (even70 x d.onz d.od) (f.uord.2.1) (f.uord.2.2) (f.keyord.2.2) rel c yz
set_option maxHeartbeats 12000000
theorem live75 (d:Data) (D:ubN) (ad:d.a=planeMap (D.gj 2))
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
    (spatialDegree b) (uby.denominator (D.gj 2)).natDegree D.n3 cost (EFlat d.Q d.o):=by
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
 have zn: d.T^2/d.u≠0:=div_ne_zero (pow_ne_zero _ d.tn) d.un
 have dz:rationalDerivative zz=rationalDerivative ww*(d.T^2/d.u):=by
  rw[zform,ugO,uv7 _ _ d.un,uhJ,ud];ring
 by_cases zf:rationalDerivative zz=0
 swap
 .left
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
   clear * - bill oz der
   omega)
  clear * - ch ez capd
  omega
 right
 have wf:rationalDerivative ww=0:=(mul_eq_zero.mp (dz.symm.trans zf)).resolve_right zn
 by_cases df:rationalDerivative dd=0
 swap
 .left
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
  classical
  have hflat (he:EFlat d.Q d.o) : rationalDerivative hh=0 := by
   obtain ⟨e,ee,ef⟩:=he
   have heq:hh=e+d.o*ww:=by
    apply sqeq
    rw[w2,add_pow_char _ _ 2,mul_pow,ee,CharTwo.add_self_eq_zero]
   rw[heq,ufR,ef,ugO,d.od,wf,zero_mul,mul_zero]
   simp
  have hx:=zlL (der.symm ▸ mul_ne_zero mmn df) (-spatialDegree dd) (spatialDegree rr+spatialDegree dd)
    (if EFlat d.Q d.o then -spatialDegree dd else m/4)
    (fun z=>by have q:=ujh _ z;rw[ao] at q;omega)
    (fun z=>by have q:=ujh _ z;rw[uc8 rrn ddn] at q;omega)
    (fun z=>by
      have hf:¬EFlat d.Q d.o:=fun he=>z (hflat he)
      rw[if_neg hf]
      have q:=zlM d bg bn w2 wf z
      unfold m
      omega)
  rw[der,uc8 mmn df] at hx
  have ch:=zlF d D ad cap hn (y:=rationalDerivative dd/dd) (div_ne_zero df ddn) (by
   intro x
   have s:=sites x
   have cr:=credits x
   let l:=ucY D x
   let i:=uem D x
   let j:=uk3 D x
   have f:=squareOrderBounds d x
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
    have e:=even70 x zzn zf
    change atX x zz%2=0 at e
    clear * - e ozz;omega
   have fe:=zlD d x dn hn
   have bill:=zly (a:=atX x d.a) (q:=atX x d.Q) (o:=atX x d.o) (k:=atX x d.k) (p:=atX x d.P) (v:=atX x d.V) (r:=atX x d.R) (i:=i) (l:=l) (j:=j) (h:=atX x d.aux) (e:=atX x d.den) s.lo s.sub s.ev s.one s.ek (even70 x d.onz d.od) s.hk s.fj s.hq (by have:=s.ev;clear * - oss this;omega) ze s.ha s.ho s.keep71 s.ht s.hv s.v0 cr (f.uord.1) (f.uord.2.1) (f.uord.2.2) (f.keyord.1) (f.keyord.2.1) (f.keyord.2.2) (fe.denord.1) (fe.denord.2.1) (fe.auxord.1) (fe.auxord.2.2) s.qord
   have hd:=zls x ddn df
   have rel:rationalDerivative (xx+bb)=rationalDerivative dd:=by
    have e:xx+bb=zz+dd:=by rw[zident,add_right_comm xx dd bb,add_assoc (xx+bb),CharTwo.add_self_eq_zero,add_zero]
    rw[e,ufR,zf,zero_add]
   have le:=zlv x xxn bbn (by rwa[rel])
   rw[rel] at le
   rw[zlq x df ddn]
   try dsimp only at bill
   have a1:atX x dd=atX x d.o/2+atX x d.V+atX x d.P-(atX x d.aux+atX x d.V)/2:=by clear * - odd oio oss;omega
   have a2:atX x xx=atX x d.a-(atX x d.aux+atX x d.V+atX x d.o)/2+4*atX x d.P-atX x d.V:=by clear * - oxx oaa oio oss;omega
   have a3:atX x bb=2*atX x d.P-atX x d.o/2-3*(atX x d.V/2):=by clear * - obb oio ouv;omega
   clear * - bill hd le a1 a2 a3
   omega)
  rw[ufz df ddn] at ch
  clear * - ch top hx dmm drr ddd daa dss dio
  by_cases he:EFlat d.Q d.o
  · simp only [if_pos he] at hx
    simp only [he,not_true_eq_false,false_and,false_or]
    omega
  · simp only [if_neg he] at hx
    unfold m at hx
    simp only [he,not_false_eq_true,true_and]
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
 .left
  have up:=ujh bb (by rwa[<-xb])
  rw[<-xb] at up
  have ch:=zlG d D ad cap (y:=rationalDerivative xx/xx) (div_ne_zero xf xxn) (by
   intro x
   have s:=sites x
   have cr:=credits x
   let l:=ucY D x
   let i:=uem D x
   let j:=uk3 D x
   have f:=squareOrderBounds d x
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
    have e:=even70 x zzn zf
    change atX x zz%2=0 at e
    clear * - e ozz;omega
   have ap:(atX x d.o/2+atX x d.V+atX x d.P-(atX x d.aux+atX x d.V)/2)%2=0:=by
    have e:=even70 x ddn df
    change atX x dd%2=0 at e
    clear * - e odd oio oss;omega
   have bill:=zlz (a:=atX x d.a) (q:=atX x d.Q) (o:=atX x d.o) (k:=atX x d.k) (p:=atX x d.P) (v:=atX x d.V) (r:=atX x d.R) (i:=i) (l:=l) (j:=j) (h:=atX x d.aux) s.lo s.sub s.ev s.one s.ek s.hq s.ho s.ha s.keep71 s.hk s.ht s.hv s.fj s.v0 cr (even70 x d.onz d.od) (f.uord.1) (f.uord.2.2) (f.keyord.1) (f.keyord.2.1) (f.keyord.2.2) s.qord ze ap
   have der:=zls x xxn xf
   have ev:=s.ev
   rw[zlq x xf xxn]
   have xp:atX x xx%2=(atX x d.a+(atX x d.aux+atX x d.V+atX x d.o)/2)%2:=by
    clear * - oxx oaa oio oss ev
    omega
   rw[xp] at der
   clear * - bill der
   omega)
  rw[ufz xf xxn] at ch
  clear * - ch top up dxx dbb daa dss dio duv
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
 .left
  have eq:yy^8=ww^4:=by rw[ys,<-pow_mul]
  have lim:=zlu yy cost (by rwa[eq]) (by rwa[eq]) yf
  have ch:=zlH d D ad cap (y:=rationalDerivative yy/yy) (div_ne_zero yf yn) (by
   intro x
   have s:=sites x
   have cr:=credits x
   let l:=ucY D x
   let i:=uem D x
   let j:=uk3 D x
   have f:=squareOrderBounds d x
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
    have e:=even70 x zzn zf
    change atX x zz%2=0 at e
    clear * - e ozz;omega
   have ol:=even70 x rrn rf
   change atX x rr%2=0 at ol
   have ev:=s.ev
   have ob:=even70 x bbn bf
   have oh:=even70 x aq hf
   change atX x bb%2=0 at ob
   change atX x hh%2=0 at oh
   have kt:(atX x d.k-2*atX x d.P)%4=0:=by clear * - ob oh obb ohh oio ouv ogg ev;omega
   have bill:=zlA (a:=atX x d.a) (q:=atX x d.Q) (o:=atX x d.o) (k:=atX x d.k) (p:=atX x d.P) (v:=atX x d.V) (r:=atX x d.R) (i:=i) (l:=l) (j:=j) s.one s.sub s.lo s.ek s.hk s.v0 s.keep71 s.ha s.hq s.ho s.ev s.ht s.hv s.fj cr (f.uord.2.2) (f.keyord.2.1) (f.keyord.2.2) ze kt
   have oy:=congrArg (atX x) ys
   rw[zlp x yn] at oy
   have der:=zls x yn yf
   rw[zlq x yf yn]
   clear * - bill der oww op oy
   omega)
  rw[ufz yf yn] at ch
  clear * - ch yd dww lim
  omega
 right
 exact zlI d D ad cap (by
  intro x
  have s:=sites x
  have cr:=credits x
  let l:=ucY D x
  let i:=uem D x
  let j:=uk3 D x
  have f:=squareOrderBounds d x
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
   have e:=even70 x zzn zf
   change atX x zz%2=0 at e
   clear * - e ozz;omega
  have ol:=even70 x rrn rf
  change atX x rr%2=0 at ol
  have ev:=s.ev
  have ap:(atX x d.a+atX x d.P)%2=0:=by clear * - ol orr oaa ev;omega
  have oy:=congrArg (atX x) ys
  rw[zlp x yn] at oy
  have ye:=even70 x yn yf
  change atX x yy%2=0 at ye
  have w4:(atX x d.k+atX x d.R-atX x d.P)%4=0:=by clear * - ye oy oww op;omega
  have bill:=zlB (a:=atX x d.a) (q:=atX x d.Q) (o:=atX x d.o) (k:=atX x d.k) (p:=atX x d.P) (v:=atX x d.V) (r:=atX x d.R) (i:=i) (l:=l) (j:=j) s.lo s.sub s.one s.hq s.hk s.hv s.keep71 s.ha s.ho s.ek s.ev s.ht s.fj s.v0 s.reg cr (f.uord.1) (f.keyord.1) (f.keyord.2.1) s.qord s.neg ap w4
  exact bill)
end Data
def Bound (a o k u r t l i b z j d:ℤ)(e:Prop):Prop:=
 let p:=k+t;let v:=k+u;let c:=o+2*r+v;let x:=2*o+4*v;let y:=2*a+6*p
 c<=2*p\/
  (c<=x+v-2*i+16*l-16*j\/
   (c<=y+v-2*i+16*l-16*j/\x<=y/\K5I a o p v r t u l i b z j d e))\/
  (x=y/\z+4*j<=p+4*l/\
   (((3*i-2*(a-i)-2*(p+3*l)-2*(2*v+8*l+a-i)-6*(l-i)<=r/\
      0<=a+o+p+2*r-8*i+8*l-8*j-4*z)\/
    8*(a+p-v+r-l+j)-4*o<=
       max (max (b+2*o) (15+4*o)) (2*(a+v-p)))\/
    4*(p+r+i-v-l)<=
     max (max (b+2*o) (7+4*o)) (2*(a+v-p))))
namespace Data
variable (d:Data)
lemma uCMF (D:ubN)(y:d.a=planeMap (D.gj 2))(l:∀x:L,Site d x (uem D x) (ucY D x))(cap:∀i,D.k i<=3)(n:∀x:L,uk3 D x=0\/uk3 D x=1/\
     4-3*ucY D x<=atX x d.k/\4-3*ucY D x<=atX x d.P/\
     4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))
   {b g:E}(bg:d.Q^2=d.lam*b+planeMap Ndom*d.o^2)(bn:b≠0)(j:g^2=d.lam)(kd:rationalDerivative d.k=0)(vd:rationalDerivative d.V=0)(qd:rationalDerivative d.Q=0)
 {aa:ℤ}(wn:(d.R/d.T)^4+planeMap Ndom≠0)(wc:spatialDegree ((d.R/d.T)^4+planeMap Ndom)<=aa):
   Bound (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.k) (spatialDegree d.u)
    (spatialDegree d.R) (spatialDegree d.T) (D.n0+D.n1) D.n1 (spatialDegree b) (uby.denominator (D.gj 2)).natDegree D.n3 aa (EFlat d.Q d.o):=by
 obtain ⟨y₀,half⟩:∃y₀:E,rationalDerivative d.root=0→d.root*d.o=y₀^2:=by
  by_cases z:rationalDerivative d.root=0
  .obtain ⟨y₀,hy⟩:=(uh9 (d.root*d.o)).mp (by
    rw[ugO,z,d.od,zero_mul,mul_zero,add_zero])
   exact ⟨y₀,fun _=>hy⟩
  exact ⟨0,fun h=>False.elim (z h)⟩
 let s:=ui8 D∪(support (ext d.a)∪(support (ext d.P)∪(support (ext d.V)∪
   (support (ext d.R)∪(support (ext d.aux)∪(support (ext (rationalDerivative d.root))∪(((D.gj 2).map jK).roots.toFinset∪(uqV D∪support (ext (rationalDerivative y₀))))))))))
 have r:=urE D s Finset.subset_union_left;have m:=umP D s;rw[Nat.cast_add] at m;have t:=ujZ _ d.an s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inl h))
 have sp:=ujZ _ d.pn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inl h)))
 have w:=ujZ _ d.vn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inl h))))
 have dp:spatialDegree d.P=spatialDegree d.k+spatialDegree d.T:=uc8 d.kn d.tn;have dv:spatialDegree d.V=spatialDegree d.k+spatialDegree d.u:=uc8 d.kn d.un;unfold Bound;dsimp only;rw[<-dp,<-dv]
 by_cases h:spatialDegree d.o+2*spatialDegree d.R+spatialDegree d.V<=2*spatialDegree d.P
 .exact .inl h
 right
 obtain ⟨dn,hd⟩:=d.dbig (lt_of_not_ge h)
 have v:=u8w D cap s (by
  intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))))
 by_cases f:d.num=0
 .right
  refine ⟨d.nlim f,?_,?_⟩
  .have ab:((D.gj 2).map jK).roots.toFinset ⊆ s:=by
    intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
   have ac: (∑ x∈s,ord x (ext d.a)%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
    rw[y,unq jK (D.gj 2) D.ucc s ab,Nat.cast_sum];apply Finset.sum_congr rfl;intro x _;rw[ucj];omega
   have c:=Finset.sum_le_sum (s:=s) (fun x _=>d.uD2D x (l x) dn f j _ (n x))
   simp only[atX,Finset.sum_add_distrib,<-Finset.mul_sum,sp,ac,v] at c;linarith only[c,m]
  have sr:=ujZ _ d.rn s
   (by intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inl hx)))))
  by_cases z:rationalDerivative d.root=0
  .left
   have p:=half z;have yn:y₀≠0:=fun e=>mul_ne_zero d.nzroot d.onz (by rw[p,e,zero_pow (by decide)])
   by_cases zh:rationalDerivative y₀=0
   .left
    refine ⟨?_,d.zero75 D y l cap n dn f j z yn p zh⟩;have c:=Finset.sum_le_sum (s:=s) (fun x _=>(d.uDIJ x (l x) dn f j z yn p).1 (even70 x yn zh))
    simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,sp,t,r,sr,w] at c;linarith only[c,m]
   right
   have sd:=ujZ _ zh s (by
    intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hx)))))))))
   have c:=Finset.sum_le_sum (s:=s) (fun x _=>((d.uCNN x (l x) dn f j _ (n x) z yn p).trans
     (show atX x y₀-atX x y₀%2<=atX x (rationalDerivative y₀) from by
       unfold atX;rw[<-uh8];apply ugV x (en70 yn);rw[uh8];exact en70 zh)))
   simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,sp,t,r,w,sd,sr,v] at c;apply le_trans _ (d.uCNR bg bn dn f j p zh);linarith only[c,m]
  right
  have sd:=ujZ _ z s
   (by intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
  have c:=Finset.sum_le_sum (s:=s) (fun x _=>d.uBlB x (l x) dn f j z)
  simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,sp,t,r,w,sd,sr,v] at c;apply le_trans _ (d.uBlL bg bn dn f j z);linarith only[c,m]
 left
 have q:d.aux≠0:=fun e=>f (by rw[d.cancel,e,zero_mul])
 have sh:=ujZ _ q s
  (by intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inl hx))))))
 have c:=Finset.sum_le_sum (s:=s) (fun x _=>d.bound x (l x) dn q _ (n x))
 simp only[atX,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,t,r,w,sh,v] at c;have top:=d.nup f;rw[d.cancel,uc8 q dn,hd] at top;rcases le_total (2*spatialDegree d.a+6*spatialDegree d.P) (2*spatialDegree d.o+4*spatialDegree d.V) with cmp|cmp
 .rw[max_eq_left cmp] at top
  left
  linarith only[c,m,top]
 rw[max_eq_right cmp] at top
 right
 refine ⟨?_,cmp,d.live75 D y l cap n bg bn j kd vd qd wn wc dn q top⟩;linarith only[c,m,top]
end Data
def CGate75 (a o p v r l i j t:ℤ)(d:Prop):Prop:=
 let c:=2*a+4*p-2*r+4*v-4*i+28*l-16*j;let b:=o+2*r+v-2*p
 0<b /\ o+2*v<a+3*p /\ c<2*r+2*a-t /\ c<b /\ (2*(a+p)+5*v+28*l-4*i-20*j<b \/ ¬ d)
set_option maxHeartbeats 4500000
open Data
set_option maxHeartbeats 6000000 in
private lemma chOrd76 {i l p h a v k r o c j q e w:ℤ}(x:i<=l)(lo:l=0\/l=1)(y:j=0\/j=1)(s:-3*l<=p)(kv:v%2=0)(g:o%2=0)(rp:(r+p)%2=0)(n:2*h=2*c+o-2*p)(f:i-8*l+8*j<=c)(ov:0<=o)(t:i+8*j<=2*v+8*l+a)(m:4*j-4*l<=v+max 0 (-(a+2*r)))(kl:-2*l<=k)(d:min (o+2*r) (q+2*(p-k))<=v-k)(b:min k (2*a+4*r)<=q+(v-k))(up:h-h%2<=e)(z:2*w=2*c+2*p-v)(cut:w-w%2<=e+r+p \/ 2*p+(a+p-(a+p)%2)<=e+r+p):
 2*i-14*l+8*j-2*v<=e:=by
 rcases cut with j1|j1 <;> rcases min_le_iff.mp d with r1|r1 <;> rcases min_le_iff.mp b with k1|k1 <;> omega
private lemma dlo76 (x:L) {f:E}(b:f≠0)(a:rationalDerivative f≠0) :
 atX x f-atX x f%2<=atX x (rationalDerivative f):=by
 unfold atX;rw[<-uh8];apply ugV x (en70 b);rw[uh8];exact en70 a
private lemma curve76 (d:Data)(x:L) {g H J:E}(n:atX x g=0)(f:g≠0)(o:J≠0)(j:rationalDerivative H≠0)(an:rationalDerivative (d.a*d.P)≠0)(ds:rationalDerivative H*(d.R*d.P)+g*d.P^2*rationalDerivative (d.a*d.P)=rationalDerivative J):
 let i:=atX x (rationalDerivative H)+atX x d.R+atX x d.P
 atX x J-atX x J%2<=i \/ 2*atX x d.P+(atX x d.a+atX x d.P-(atX x d.a+atX x d.P)%2)<=i:=by
 dsimp only;let c:=rationalDerivative H*(d.R*d.P);let b:=g*d.P^2*rationalDerivative (d.a*d.P);have yn:c≠0:=mul_ne_zero j (mul_ne_zero d.rn d.pn);have p:b≠0:=mul_ne_zero (mul_ne_zero f (pow_ne_zero _ d.pn)) an
 have yy:atX x c=atX x (rationalDerivative H)+atX x d.R+atX x d.P:=by
  rw[show c=rationalDerivative H*(d.R*d.P) from rfl,zln x j (mul_ne_zero d.rn d.pn),zln x d.rn d.pn,add_assoc]
 have k:atX x b=2*atX x d.P+atX x (rationalDerivative (d.a*d.P)):=by
  unfold b;rw[zln x (mul_ne_zero f (pow_ne_zero _ d.pn)) an,zln x f (pow_ne_zero _ d.pn),zlp x d.pn,n];norm_num
 have e:=dlo76 x (mul_ne_zero d.an d.pn) an;rw[zln x d.an d.pn] at e;change c+b=rationalDerivative J at ds
 by_cases h:rationalDerivative J=0
 .rw[h] at ds
  have m:c=b:=add_right_cancel (ds.trans (CharTwo.add_self_eq_zero b).symm);rw[m,k] at yy
  right;linarith only[yy,e]
 have l:=zlw x h yn p ds.symm;rcases min_le_iff.mp l.2.1 with j0|j0
 .left;rw[<-yy];exact (dlo76 x o h).trans j0
 .right;linarith only[j0,e,k,yy]
private lemma chLocal75 (d:Data)(x:L) {i l j:ℤ}(s:Site d x i l)(credit:j=0 \/ j=1 /\ 4-3*l<=atX x d.k /\ 4-3*l<=atX x d.P /\
    4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))(ab:2*max 0 (-(atX x d.a+2*atX x d.R))<=atX x d.k+4)(fr:rationalDerivative (d.R*d.P)=0)(dn:d.den≠0)(q:d.aux≠0)
  {C O H:E}(b:C≠0)(on:O≠0)(wn:H≠0)(cc:C^2=d.V*d.aux)(oo:O^2=d.o)(eq:H*d.P=C*O)
  {g F J:E}(gn:g≠0)(p:F≠0)(w:J≠0)(ff:F^2=d.V)(aa:J*F=C*d.P)(n:rationalDerivative H≠0)(an:rationalDerivative (d.a*d.P)≠0)(ds:rationalDerivative H*(d.R*d.P)+g*d.P^2*rationalDerivative (d.a*d.P)=rationalDerivative J)(g0:atX x g=0):
  2*i-14*l+8*j-2*atX x d.V<=atX x (rationalDerivative H):=by
 have h:=d.bound x s dn q _ credit;have j0:j=0\/j=1:=credit.imp_right And.left
 have r:4*j-3*l<=atX x d.P:=by
  rcases credit with z|⟨z,_,r,_⟩
  .rw[z,mul_zero,zero_sub,<-neg_mul];exact s.ht
  rw[z,mul_one];exact r
 have fv:4*j-4*l<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)):=by
  rcases credit with z|⟨z,_,_,hv⟩
  .rw[z,mul_zero,zero_sub,<-neg_mul];exact s.v0
  have e:=s.lo;clear*-z hv e;omega
 have fj:=s.fj;have ha:=s.ha
 have hv:i+8*j<=2*atX x d.V+8*l+atX x d.a:=by
  rcases credit with z|⟨z,_,_,hc⟩
  .rw[z,mul_zero,add_zero];exact s.hv
  have sub:=s.sub;have e:=s.lo;clear*-hc e sub fj z;omega
 have rp:=even70 x (mul_ne_zero d.rn d.pn) fr;rw[map_mul,ord_mul x (en70 d.rn) (en70 d.pn)] at rp;have t:=congrArg (fun y:E=>ord x (ext y)) eq
 have hc:=congrArg (fun y:E=>ord x (ext y)) cc
 have c:=congrArg (fun y:E=>ord x (ext y)) oo
 rw[map_mul,map_mul,ord_mul x (en70 wn) (en70 d.pn),ord_mul x (en70 b) (en70 on)] at t;rw[map_pow,map_mul,ord_pow x (en70 b),ord_mul x (en70 d.vn) (en70 q)] at hc;rw[map_pow,ord_pow x (en70 on)] at c;norm_num at c hc;have m:=squareOrderBounds d x
 have jw:2*atX x J=2*atX x C+2*atX x d.P-atX x d.V:=by
  have v:=congrArg (atX x) aa;rw[zln x w p,zln x b d.pn] at v;have f:=congrArg (atX x) ff;rw[zlp x p] at f;norm_num only[Nat.cast_ofNat] at f;linarith only[v,f]
 have hh:2*atX x H=2*atX x C+atX x d.o-2*atX x d.P:=by
  unfold atX;clear*-t c;omega
 have co:i-8*l+8*j<=atX x C:=by
  unfold atX at h ⊢;clear*-hc h;omega
 exact chOrd76 s.sub s.lo j0 s.ht s.ev (even70 x d.onz d.od) rp hh co s.ho hv fv s.hk
   m.uord.1 m.keyord.1 (dlo76 x wn n) jw (curve76 d x g0 gn w n an ds)
private lemma cLow75 (d:Data)(D:ubN)(j:∀x:L,Site d x (uem D x) (ucY D x))(cap:∀i,D.k i<=3)(f:∀x:L,uk3 D x=0 \/ uk3 D x=1 /\
     4-3*ucY D x<=atX x d.k /\ 4-3*ucY D x<=atX x d.P /\
     4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))(l:∀x:L,2*max 0 (-(atX x d.a+2*atX x d.R))<=atX x d.k+4)(y:rationalDerivative (d.R*d.P)=0)(s:d.den≠0)(hn:d.aux≠0)
   {C O H:E}(r:C≠0)(on:O≠0)(wn:H≠0)(q:C^2=d.V*d.aux)(oo:O^2=d.o)(t:H*d.P=C*O)
  {g F J:E}(gn:g≠0)(w:F≠0)(jn:J≠0)(v:F^2=d.V)(m:J*F=C*d.P)(b:rationalDerivative H≠0)(p:rationalDerivative (d.a*d.P)≠0)(ds:rationalDerivative H*(d.R*d.P)+g*d.P^2*rationalDerivative (d.a*d.P)=rationalDerivative J)(z:∀x:L,atX x g=0):
  2*(D.n1:ℤ)-14*((D.n0+D.n1:ℕ):ℤ)+8*(D.n3:ℤ)-2*spatialDegree d.V<=spatialDegree (rationalDerivative H):=by
 let S:=ui8 D ∪ (support (ext d.V) ∪ (support (ext d.P) ∪
    (uqV D ∪ support (ext (rationalDerivative H)))))
 have oi:=urE D S Finset.subset_union_left;have c:=umP D S;rw[Nat.cast_add] at c;have sv:=ujZ _ d.vn S (by intro x h;simp only[S,Finset.mem_union];exact .inr (.inl h))
 have sp:=ujZ _ d.pn S (by intro x h;simp only[S,Finset.mem_union];exact .inr (.inr (.inl h)))
 have sj:=u8w D cap S (by intro x h;simp only[S,Finset.mem_union];exact .inr (.inr (.inr (.inl h))))
 have sh:=ujZ _ b S (by intro x h;simp only[S,Finset.mem_union];exact .inr (.inr (.inr (.inr h))))
 have n (x:L) (_:x∈S):
   2*uem D x-14*ucY D x+8*uk3 D x-2*atX x d.V<=atX x (rationalDerivative H):=by
  exact chLocal75 d x (j x) (f x) (l x) y s hn r on wn q oo t gn w jn v m b p ds (z x)
 have e:=Finset.sum_le_sum n;simp only[atX,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,sv,sp,sh,oi,sj] at e;clear*-e c;omega
private lemma cRoots75 (d:Data)(f:rationalDerivative d.k=0)(n:rationalDerivative d.Q=0) {g:E}(e:g^2=d.lam):
   ∃ (F O C:E),F^2=d.V /\ O^2=d.o /\ C^2=d.V*d.aux /\
    C*O*d.R+g*d.a*d.P^3=C*d.P/F+d.o*d.V^2:=by
 obtain ⟨O,oo⟩:=(uh9 _).mp d.od
 have b:rationalDerivative d.V=0:=by
  rw[Data.V,d.rel,ugO,f,ufR,ugO,ugO d.Q,d.od,n,uhJ,uhJ];ring
 obtain ⟨F,ff⟩:=(uh9 _).mp b;have p:F≠0:=fun z=>d.vn (by rw[ff,z];ring)
 have m:rationalDerivative d.lam=0:=by rw[<-e,uhJ]
 have j:rationalDerivative d.den=0:=by
  rw[Data.den,ufR,uhJ,ugO,ugO d.o,d.od,uhJ,b];ring
 have i:rationalDerivative (d.V*d.aux)=0:=by
  rw[ugO,b,Data.aux,ufR,ugO,ugO d.k,f,uhJ,uhJ,ugO _ d.den,j,ugO _ (d.P^2),uhJ,
    ugO d.lam,m,uhJ]
  ring
 obtain ⟨C,cc⟩:=(uh9 _).mp i;refine ⟨F,O,C,ff.symm,oo.symm,cc.symm,?_⟩
 have l:(C*O*d.R+g*d.a*d.P^3)^2=(C*d.P/F+d.o*d.V^2)^2:=by
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2,div_pow,<-ff];simp only[mul_pow,<-cc,<-oo,e];field_simp [d.vn];have c:=d.cancel;unfold Data.num Data.den at c;linear_combination c + (d.V*d.aux*d.o*d.R^2-d.o^2*d.V^4)*CharTwo.two_eq_zero (R:=E)
 rcases sq_eq_sq_iff_eq_or_eq_neg.mp l with h|h
 .exact h
 .rw[h];exact neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero _)
private lemma cConst75 (d:Data) {g:E}(c:g^2=d.lam)(a:g≠0) :
    spatialDegree g=0 /\ rationalDerivative g=0:=by
 have h:=d.ld;rw[<-c,udA a] at h;norm_num at h;refine ⟨by omega,?_⟩
 by_contra nz
 have i:=ujh _ nz;let S:=support (ext (rationalDerivative g));have q:=ujZ _ nz S (by exact le_refl _)
 have e (x:L) (_:x∈S):0<=ord x (ext (rationalDerivative g)):=by
  have b:=d.lo x;rw[<-c,map_pow,ord_pow x (en70 a)] at b;norm_num at b;have up:=ugV x (en70 a) (by rw[uh8];exact en70 nz)
  rw[uh8] at up;omega
 have f:=Finset.sum_le_sum e;rw[Finset.sum_const_zero,q] at f;omega
lemma Cflat75 (d:Data)(D:ubN)(ad:∀x:L,Site d x (uem D x) (ucY D x))(cap:∀i,D.k i<=3)(ac:∀x:L,uk3 D x=0 \/ uk3 D x=1 /\
     4-3*ucY D x<=atX x d.k /\ 4-3*ucY D x<=atX x d.P /\
     4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R)))(ae:∀x:L,2*max 0 (-(atX x d.a+2*atX x d.R))<=atX x d.k+4)(kd:rationalDerivative d.k=0)(qd:rationalDerivative d.Q=0)(fl:rationalDerivative (d.R*d.T)=0)
   {g:E}(v:g^2=d.lam)(t:ℤ)
   {ab:Prop}(af:∀ {C O H:E},d.den≠0 -> d.aux≠0 -> C≠0 -> O≠0 -> H≠0 ->
     C^2=d.V*d.aux -> O^2=d.o -> H*d.P=C*O -> rationalDerivative H=0 ->
     2*spatialDegree C<=2*spatialDegree d.a+6*spatialDegree d.P-spatialDegree d.o-2*spatialDegree d.R -> ab)(gt:CGate75 (spatialDegree d.a) (spatialDegree d.o) (spatialDegree d.P)
     (spatialDegree d.V) (spatialDegree d.R) (D.n0+D.n1) D.n1 D.n3 t ab)(up:∀h:rationalDerivative (d.a*d.P)≠0,2*spatialDegree (rationalDerivative (d.a*d.P))+2*spatialDegree d.R<=2*spatialDegree d.P+t)(lo:∀h:rationalDerivative (d.a*d.P)≠0,-5*spatialDegree d.V-28*((D.n0+D.n1:ℕ):ℤ)+4*(D.n1:ℤ)+20*(D.n3:ℤ)<=2*spatialDegree (rationalDerivative (d.a*d.P))):
   rationalDerivative (d.a*d.P)=0:=by
 by_contra an
 unfold CGate75 at gt;dsimp only at gt;obtain ⟨g1,g2,g3,g4,g5⟩:=gt;have f:g≠0:=fun z=>d.ln (by rw[<-v,z];ring)
 obtain ⟨dg,gd⟩:=cConst75 d v f;obtain ⟨dn,hd⟩:=d.dbig (by omega)
 have nn:d.num≠0:=by intro z;have a:=d.nlim z;omega
 have p:d.aux≠0:=fun e=>nn (by rw[d.cancel,e,zero_mul])
 obtain ⟨F,O,C,ff,oo,cc,h⟩:=cRoots75 d kd qd v;have l:F≠0:=fun e=>d.vn (by rw[<-ff,e];ring)
 have on:O≠0:=fun e=>d.onz (by rw[<-oo,e];ring)
 have c:C≠0:=fun e=>mul_ne_zero d.vn p (by rw[<-cc,e];ring)
 let H:=C*O/d.P;have wn:H≠0:=div_ne_zero (mul_ne_zero c on) d.pn;have s:H*d.P=C*O:=div_mul_cancel₀ _ d.pn
 have fr:rationalDerivative (d.R*d.P)=0:=by
  rw[Data.P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kd,fl]
  ring
 have al:=lo an;rw[Nat.cast_add] at al;have co:=congrArg spatialDegree oo;have r:=congrArg spatialDegree ff;have aa:=congrArg spatialDegree cc;rw[udA on] at co;rw[udA l] at r;rw[udA c,uc8 d.vn p] at aa;norm_num only[Nat.cast_ofNat] at co r aa;have n:=d.nup nn;rw[d.cancel,uc8 p dn,hd] at n
 have nc:2*spatialDegree C<=2*spatialDegree d.a+6*spatialDegree d.P-spatialDegree d.o-2*spatialDegree d.R:=by
  clear*-aa g2 n;omega
 let J:=C*d.P/F;have jn:J≠0:=div_ne_zero (mul_ne_zero c d.pn) l
 have jd:spatialDegree J=spatialDegree C+spatialDegree d.P-spatialDegree F:=by
  unfold J;rw[ufz (mul_ne_zero c d.pn) l,uc8 c d.pn]
 let B:=C*O*d.R
 have ds:rationalDerivative B+g*d.P^2*rationalDerivative (d.a*d.P)=rationalDerivative J:=by
  have j:=congrArg rationalDerivative h
  rw[ufR,show g*d.a*d.P^3=g*d.P^2*(d.a*d.P) by ring,ugO (g*d.P^2),ugO g,gd,uhJ,
     ufR,ugO d.o,d.od,uhJ] at j
  simpa only[zero_mul,mul_zero,add_zero,zero_add,B,J] using j
 let b:=g*d.P^2*rationalDerivative (d.a*d.P);have xn:b≠0:=mul_ne_zero (mul_ne_zero f (pow_ne_zero _ d.pn)) an
 have xd:spatialDegree b=2*spatialDegree d.P+spatialDegree (rationalDerivative (d.a*d.P)):=by
  unfold b;rw[uc8 (mul_ne_zero f (pow_ne_zero _ d.pn)) an,uc8 f (pow_ne_zero _ d.pn),udA d.pn,dg];norm_num
 have bn:rationalDerivative B≠0:=by
  intro z;rcases g5 with g5|nz
  .rw[z,zero_add] at ds
   have m:=ujh J (by rw[<-ds];exact xn)
   change b=rationalDerivative J at ds;rw[<-ds] at m;clear*-m al xd nc r jd g5;omega
  apply nz;refine af dn p c on wn cc oo s ?_ nc
  have y:H*(d.R*d.P)=B:=by
   rw[mul_left_comm,s];unfold B;ring
  rw[<-y,ugO,fr,mul_zero,add_zero] at z;exact (mul_eq_zero.mp z).resolve_right (mul_ne_zero d.rn d.pn)
 have hi:spatialDegree (rationalDerivative B)<=max (spatialDegree b) (spatialDegree J):=by
  change rationalDerivative B+b=rationalDerivative J at ds
  by_cases q:rationalDerivative J=0
  .rw[q] at ds
   have u:rationalDerivative B=b:=add_right_cancel (ds.trans (CharTwo.add_self_eq_zero b).symm);rw[u];exact le_max_left _ _
  have u:b+rationalDerivative J=rationalDerivative B:=by
   rw[<-ds,add_comm b,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have w:=ukm (show b+rationalDerivative J≠0 by rw[u];exact bn)
  rw[u] at w;have z:=ujh J q;clear*-z w;omega
 have j:rationalDerivative H*(d.R*d.P)=rationalDerivative B:=by
  have y:H*(d.R*d.P)=B:=by
   rw[mul_left_comm,s];unfold B;ring
  rw[<-y,ugO,fr];ring
 have nz:rationalDerivative H≠0:=fun z=>bn (by rw[<-j,z,zero_mul])
 have deg:=congrArg spatialDegree j;rw[uc8 nz (mul_ne_zero d.rn d.pn),uc8 d.rn d.pn] at deg;have ag:J*F=C*d.P:=div_mul_cancel₀ _ l
 have g0 (x:L):atX x g=0:=by
  have h:=d.lo x;rw[<-v,map_pow,ord_pow x (en70 f)] at h;unfold atX;omega
 rw[<-j] at ds;have wl:=cLow75 d D ad cap ac ae fr dn p c on wn cc oo s f l jn ff ag nz an ds g0;rw[Nat.cast_add] at wl;have top:=up an;clear*-deg wl top hi nc r jd xd g3 g4;omega
