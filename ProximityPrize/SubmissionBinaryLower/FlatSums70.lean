import ProximityPrize.SubmissionBinaryLower.FlatPivot70
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
open ucP
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
attribute [local irreducible] LY
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private theorem Mo (x y z:E) (hn:x+y+z≠0):
 Mb (x+y+z)<=max (max (Mb x) (Mb y)) (Mb z):=by
 by_cases c:x+y=0
 .rw[c,zero_add];exact le_max_right _ _
 exact (ukm hn).trans (max_le_max (ukm c) le_rfl)
namespace Data
variable (d:Data)
theorem Rtc {b g:E} (bg:d.Q^2=d.lam*b+KT LY*d.o^2)
   (bn:b≠0) (dn:d.den≠0) (nn:d.num=0) (gl:g^2=d.lam)
   (z:Ou d.root≠0):
  4*Mb (Ou d.root)<=
   max (max (Mb b+2*Mb d.o) (7+4*Mb d.o))
    (2*(Mb d.a+Mb d.V-Mb d.P)):=by
 obtain ⟨low,high,lp,ls,_,de⟩:=G01
 have ln:KT low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let m:=KT high
 let h:=d.root+m^2*d.o
 have hd:Ou h=Ou d.root:=by
  unfold h
  rw[ufR,ugO,uhJ,d.od,zero_mul,mul_zero,zero_add,add_zero]
 have hn:h≠0:=fun e=>z (by rw[<-hd,e,umm])
 have eq:h^4=d.lam*b*d.o^2+KT low*d.o^4+d.lam*d.a^2*d.V^2/d.P^2:=by
  have sp:d.root^2=d.Q*d.o+g*d.a*d.V/d.P:=(d.spec dn nn gl).2
  unfold h
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,sp,add_pow_char _ _ 2,
    add_pow_char _ _ 2,div_pow,mul_pow,mul_pow,mul_pow,gl,bg,de,map_add,map_pow]
  unfold m
  linear_combination ((KT high)^8*d.o^4)*CharTwo.two_eq_zero (R:=E)
 have hh:=Mo _ _ _ (eq ▸ pow_ne_zero 4 hn)
 rw[<-eq,udA hn,uc8 (mul_ne_zero d.ln bn) (pow_ne_zero _ d.onz),
    uc8 d.ln bn,udA d.onz,uc8 ln (pow_ne_zero _ d.onz),
    udA d.onz,AAJ,
    ufz (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    uc8 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn),
    uc8 d.ln (pow_ne_zero _ d.an),udA d.an,udA d.vn,
    udA d.pn,d.ld] at hh
 have db:=ujh h (by rwa[hd])
 rw[hd] at db
 clear * - db hh ls
 omega
theorem SLJ {b g:E} (bg:d.Q^2=d.lam*b+KT LY*d.o^2)
   (bn:b≠0) (dn:d.den≠0) (nn:d.num=0) (gl:g^2=d.lam)
   {y₀:E} (ys:d.root*d.o=y₀^2) (z:Ou y₀≠0):
  8*Mb (Ou y₀)-4*Mb d.o<=
   max (max (Mb b+2*Mb d.o) (15+4*Mb d.o))
    (2*(Mb d.a+Mb d.V-Mb d.P)):=by
 obtain ⟨low,high,lp,ls,_,de⟩:=usP 4 (by decide)
 change low.natDegree<16 at ls
 change LY=low+high^16 at de
 have ln:KT low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let m:=(KT high)^2
 let h:=d.root+m^2*d.o
 let U:=y₀+m*d.o
 have hd:Ou U=Ou y₀:=by
  unfold U m
  rw[ufR,ugO,uhJ,d.od,zero_mul,mul_zero,zero_add,add_zero]
 have un:U≠0:=fun e=>z (by rw[<-hd,e,umm])
 have uu:h*d.o=U^2:=by
  unfold h U
  rw[add_pow_char _ _ 2,add_mul,ys,mul_pow]
  ring
 have hn:h≠0:=fun e=>pow_ne_zero 2 un (by rw[<-uu,e,zero_mul])
 have ss:=congrArg Mb uu
 rw[uc8 hn d.onz,udA un] at ss
 norm_num at ss
 have eq:h^4=d.lam*b*d.o^2+KT low*d.o^4+d.lam*d.a^2*d.V^2/d.P^2:=by
  have sp:d.root^2=d.Q*d.o+g*d.a*d.V/d.P:=(d.spec dn nn gl).2
  unfold h
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,sp,add_pow_char _ _ 2,
    add_pow_char _ _ 2,div_pow,mul_pow,mul_pow,mul_pow,gl,bg,de,map_add,map_pow]
  unfold m
  linear_combination ((KT high)^16*d.o^4)*CharTwo.two_eq_zero (R:=E)
 have hh:=Mo _ _ _ (eq ▸ pow_ne_zero 4 hn)
 rw[<-eq,udA hn,uc8 (mul_ne_zero d.ln bn) (pow_ne_zero _ d.onz),
    uc8 d.ln bn,udA d.onz,uc8 ln (pow_ne_zero _ d.onz),
    udA d.onz,AAJ,
    ufz (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    uc8 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn),
    uc8 d.ln (pow_ne_zero _ d.an),udA d.an,udA d.vn,
    udA d.pn,d.ld] at hh
 have db:=ujh U (by rwa[hd])
 rw[hd] at db
 clear * - db hh ls ss
 omega
theorem Jfh (nn:d.num=0):
   2*Mb d.o+4*Mb d.V=2*Mb d.a+6*Mb d.P:=by
 unfold num at nn
 have e:=eq_neg_of_add_eq_zero_left nn
 have z:=congrArg Mb e
 dsimp only[Mb] at z
 rw[map_neg,RatFunc.intDegree_neg] at z
 change Mb (d.o^2*d.V^4)=Mb (d.lam*d.a^2*d.P^6) at z
 rw[uc8 (pow_ne_zero _ d.onz) (pow_ne_zero _ d.vn),udA d.onz,
  udA d.vn,uc8 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn),
  uc8 d.ln (pow_ne_zero _ d.an),udA d.an,udA d.pn,d.ld] at z
 norm_num at z;exact z
theorem nup (nn:d.num≠0):
   Mb d.num<=max (2*Mb d.o+4*Mb d.V)
     (2*Mb d.a+6*Mb d.P):=by
 unfold num at nn
 have z:=ukm nn
 rw[uc8 (pow_ne_zero _ d.onz) (pow_ne_zero _ d.vn),udA d.onz,
  udA d.vn,uc8 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn),
  uc8 d.ln (pow_ne_zero _ d.an),udA d.an,udA d.pn,d.ld] at z
 norm_num only[Nat.cast_ofNat,zero_add] at z
 exact z
theorem I6u (h:2*Mb d.P<Mb d.o+2*Mb d.R+Mb d.V):
   d.den≠0/\ Mb d.den=Mb d.o+2*Mb d.R+Mb d.V:=by
 have he:Mb (d.o*d.R^2*d.V)=Mb d.o+2*Mb d.R+Mb d.V:=by
  rw[uc8 (mul_ne_zero d.onz (pow_ne_zero _ d.rn)) d.vn,
    uc8 d.onz (pow_ne_zero _ d.rn),udA d.rn]
  norm_num
 rw[<-he] at h ⊢
 exact usV (pow_ne_zero _ d.pn) (mul_ne_zero (mul_ne_zero d.onz (pow_ne_zero _ d.rn)) d.vn)
   (by rw[udA d.pn];norm_num;exact h)
end Data
namespace Data
variable (d:Data)
private theorem O2 {a o p v r i l j w y:ℤ} (lo:l=0\/l=1)
  (sub:i<=l) (ha:0<=a) (ho:0<=o) (hp:-3*l<=p) (eo:o%2=0)
  (eq:o+2*v=a+3*p) (AFp:j=0\/j=1/\ 4-3*l<=p)
  (h:w=2*a+3*r+p-v) (ww:0<=2*w \/a+v-p<=2*w)
  (even:w%2=0) (dy:2*y=w+o):
  a+p-v+r-l+j<=y-y%2:=by
 have h1:0<=y:=by rcases ww with hh|hh<;>omega
 have h2:0<=p+3*l-3*j:=by rcases AFp with rfl|⟨rfl,_⟩<;>omega
 have h3:2*(y+p)=3*(a+r+2*p-v):=by omega
 have h4:3*(y%2)<=y+p+3*l-3*j:=by
  have ATR:y%2=0\/y%2=1:=by omega
  have dv:y+p+3*l-3*j=3*(y+p-(a+r+2*p-v)+l-j):=by omega
  clear * - h1 h2 ATR dv
  omega
 omega
private theorem O0 {a o p v r i l w:ℤ}
  (sub:i<=l) (ha:0<=a) (eo:o%2=0) (ev:v%2=0)
  (eq:o+2*v=a+3*p) (h:w=2*a+3*r+p-v)
  (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
  (lo:l=0\/l=1):
  p+r+i-v-l<=w-w%2:=by
 have hw:w%2=(a+r)%2:=by omega
 have hn:0<=a+r:=by omega
 have hx:w%2<=2*(a+r):=by rw[hw];omega
 omega
theorem IEn (x:L) {i l:ℤ} (s:YC d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam):
  So x d.o+2*So x d.V=So x d.a+3*So x d.P/\
  So x d.root=2*So x d.a+3*So x d.R+So x d.P-So x d.V/\
  (0<=2*So x d.root \/So x d.a+So x d.V-So x d.P<=2*So x d.root):=by
 obtain ⟨r,eq⟩:=d.spec dn nn gl
 have gn:g≠0:=fun e=>d.ln (by rw[<-gl,e];simp)
 have gx:=AQs gn;have ax:=AQs d.an;have vx:=AQs d.vn;have px:=AQs d.pn
 have ox:=AQs d.onz;have rx:=AQs d.rn;have lx:=AQs d.ln
 have go:ord x (ext g)=0:=by
  have gg:=d.lo x
  rw[<-gl,map_pow,Vj x gx] at gg;omega
 have rel:=congrArg (fun u=>ord x (ext u)) r
 rw[map_mul,map_pow,map_mul,map_mul,map_pow,Tp x ox (pow_ne_zero _ vx),Vj x vx,
  Tp x (mul_ne_zero gx ax) (pow_ne_zero _ px),Tp x gx ax,Vj x px,go] at rel
 norm_num at rel
 have ww:=oa x (pow_ne_zero 2 (AQs d.DE9)) (a:=ext d.Q*ext d.o)
    (b:=ext g*ext d.a*ext d.V/ext d.P)
    (by rw[<-map_pow];unfold root;rw[eq,map_add,map_mul,map_div₀,map_mul,map_mul])
 rw[Vj x (AQs d.DE9),Tp x (AQs d.qn) ox,
     AOi x (mul_ne_zero (mul_ne_zero gx ax) vx) px,
     Tp x (mul_ne_zero gx ax) vx,Tp x gx ax,go] at ww
 have h:So x d.root=2*So x d.a+3*So x d.R+So x d.P-So x d.V:=by
  unfold So root
  rw[map_div₀,map_mul,map_mul,map_mul,map_pow,map_pow,
     AOi x (mul_ne_zero (mul_ne_zero (mul_ne_zero lx (pow_ne_zero _ ax)) (pow_ne_zero _ rx)) px) vx,
     Tp x (mul_ne_zero (mul_ne_zero lx (pow_ne_zero _ ax)) (pow_ne_zero _ rx)) px,
     Tp x (mul_ne_zero lx (pow_ne_zero _ ax)) (pow_ne_zero _ rx),
     Tp x lx (pow_ne_zero _ ax),Vj x ax,Vj x rx,d.lo]
  norm_num
 have hq:=s.hq
 have ho:=s.ho
 refine ⟨rel,h,?_⟩
 clear * - ww hq ho
 unfold So at*
 norm_num at ww
 omega
theorem SfG (x:L) {i l:ℤ} (s:YC d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam)
   (j:ℤ) (AFp:j=0 \/j=1/\ 4-3*l<=So x d.k/\ 4-3*l<=So x d.P/\
    4<=So x d.V+max 0 (-(So x d.a+2*So x d.R))):
  So x d.a%2+4*j<=So x d.P+4*l:=by
 have eo:So x d.o%2=0:=AqY x d.onz d.od
 have eq:=(d.IEn x s dn nn gl).1
 have lo:=s.lo
 have hp:=s.ht
 clear * - lo hp eo eq AFp
 rcases AFp with rfl|⟨rfl,_,_,_⟩<;>omega
theorem SLG (x:L) {i l:ℤ} (s:YC d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam)
   (j:ℤ) (AFp:j=0 \/j=1/\ 4-3*l<=So x d.k/\ 4-3*l<=So x d.P/\
    4<=So x d.V+max 0 (-(So x d.a+2*So x d.R)))
   (z:Ou d.root=0) {y₀:E} (yn:y₀≠0) (ys:d.root*d.o=y₀^2):
  So x d.a+So x d.P-So x d.V+So x d.R-l+j<=So x y₀-So x y₀%2:=by
 obtain ⟨eq,h,ww⟩:=d.IEn x s dn nn gl
 have ox:=AQs d.onz
 have dy:2*So x y₀=So x d.root+So x d.o:=by
  unfold So
  rw[<-Tp x (AQs d.DE9) ox,<-map_mul,ys,map_pow,Vj x (AQs yn)]
  norm_num
 exact O2 s.lo s.sub s.ha s.ho s.ht (AqY x d.onz d.od) eq
  (AFp.imp_right fun hh=>⟨hh.1,hh.2.2.1⟩) h ww (AqY x d.DE9 z) dy
theorem RtU (x:L) {i l:ℤ} (s:YC d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam)
   (z:Ou d.root≠0):
  So x d.P+So x d.R+i-So x d.V-l<=So x (Ou d.root):=by
 obtain ⟨eq,h,_⟩:=d.IEn x s dn nn gl
 apply le_trans (O0 s.sub s.ha (AqY x d.onz d.od) s.ev eq h s.fj s.lo)
 unfold So
 rw[<-uh8]
 apply ugV x (AQs d.DE9)
 rw[uh8]
 exact AQs z
end Data
namespace Data
theorem zln (x:L) {a b:E} (an:a≠0) (bn:b≠0):So x (a*b)=So x a+So x b:=by
 unfold So;rw[map_mul,Tp x (AQs an) (AQs bn)]
theorem zlq (x:L) {a b:E} (an:a≠0) (bn:b≠0):So x (a/b)=So x a-So x b:=by
 unfold So;rw[map_div₀,AOi x (AQs an) (AQs bn)]
theorem zlp (x:L) {a:E} (an:a≠0) (n:ℕ):So x (a^n)=n*So x a:=by
 unfold So;rw[map_pow,Vj x (AQs an)]
theorem zlK (x:L) {a b c:E} (cn:c≠0) (e:c=a+b):
 min (So x a) (So x b)<=So x c:=by
 apply oa x (AQs cn)
 rw[e,map_add]
theorem zlw (x:L) {a b c:E} (cn:c≠0) (an:a≠0) (bn:b≠0) (e:c=a+b):
 min (So x a) (So x b)<=So x c/\min (So x c) (So x b)<=So x a/\
 min (So x c) (So x a)<=So x b:=by
 refine ⟨zlK x cn e,zlK x an ?_,zlK x bn ?_⟩
 .rw[e,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 .rw[e,add_comm a,add_assoc,CharTwo.add_self_eq_zero,add_zero]
theorem zls (x:L) {a:E} (an:a≠0) (hn:Ou a≠0):
 So x a-So x a%2<=So x (Ou a):=by
 unfold So;rw[<-uh8];apply ugV x (AQs an);rw[uh8];exact AQs hn
theorem zlx {a k p v r l j:ℤ}
 (ev:v%2=0)
 (ht:-3*l<=p)
 (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
 (AFp:j=0\/j=1/\4-3*l<=k/\4-3*l<=p/\4<=v+max 0 (-(a+2*r)))
 :
  0<=a+v+4*l-4*j-a%2+(r+p-v-(r+p-v)%2):=by
 omega
theorem zly {a q o k p v r i l j h e:ℤ}
 (lo:l=0\/l=1)
 (sub:i<=l)
 (ev:v%2=0)
 (one:i=0\/i=1)
 (ek:k%2=0)
 (LC:o%2=0)
 (hk:-2*l<=k)
 (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
 (hq:0<=q)
 (he:h%2=0)
 (ze:(r+p-v)%2=0)
 (ha:0<=a)
 (ho:0<=o)
 (B9M:a<=2*o+2)
 (ht:-3*l<=p)
 (hv:i<=2*v+8*l+a)
 (v0:-4*l<=v+max 0 (-(a+2*r)))
 (AFp:j=0\/j=1/\4-3*l<=k/\4-3*l<=p/\4<=v+max 0 (-(a+2*r)))
 (NL:min (o+2*r) (q+2*(p-k))<=v-k)
 (al:min (v-k) (q+2*(p-k))<=o+2*r)
 (aj:min (v-k) (o+2*r)<=q+2*(p-k))
 (N5:min (k) (2*a+4*r)<=q+(v-k))
 (ai:min (q+(v-k)) (2*a+4*r)<=k)
 (ab:min (q+(v-k)) (k)<=2*a+4*r)
 (am:min (2*p) (o+2*r+v)<=e)
 (P9:min (e) (o+2*r+v)<=2*p)
 (ak:min (k+2*o+2*v) (2*a+2*p+e)<=h)
 (P8:min (h) (k+2*o+2*v)<=2*a+2*p+e)
 (Cfr:a-a%2<=2*q)
 :
  let dd:=o/2+v+p-(h+v)/2
  let bb:=2*p-o/2-3*(v/2)
  let xx:=a-(h+v+o)/2+4*p-v
  0<= -a+o-2*p+2*v-4*i+16*l+2*j+h+a%2+2*(max (dd-dd%2) (min (bb-bb%2) (xx-xx%2))-dd):=by
 have Nz:k+2*o+2*v<=h\/2*a+4*p<=h\/2*a+2*p+o+2*r+v<=h:=OC ak am
 have jn:0<=j:=OB AFp
 suffices (a/2+v/2)%2<= -(a/2)+o/2-p+v-2*i+8*l+h/2\/
    ((a/2+v/2)%2<= -(a/2)-o/2-v-2*i+8*l+2*(h/2)/\
     (a/2+v/2)%2<=a-a/2-o/2-v-2*i+8*l+2*p+h/2) by
  clear * - this ev LC he jn
  dsimp only
  omega
 rcases Nz with g|g|g
 .clear * - g one ab aj hk fj hq Cfr ai al v0 ht ek B9M ho lo sub hv ev he LC ha
  by_contra! no
  have nt:-(a/2)+o/2-p+v-2*i+8*l+h/2<=0:=OB no
  have ny:-(a/2)-o/2-v-2*i+8*l+2*(h/2)<=0\/a-a/2-o/2-v-2*i+8*l+2*p+h/2<=0:=OB no
  suffices a/2=0/\v/2= -2*l/\0<= -(a/2)-o/2-v-2*i+8*l+2*(h/2) by
   clear * - this no ha ev LC he sub lo ht g
   rcases lo with rfl|rfl<;>omega
  clear no
  rw[min_le_iff] at ai al
  have small:a<=3:=by rcases lo with rfl|rfl<;>omega
  have vl:-4*l<=v:=OE small hv ev one
  by_cases gg:k= -2*l<;>rcases lo with rfl|rfl<;>by_cases g1:a<=1<;>omega
 .clear * - g ht ev ho ha lo sub hv he LC
  rcases lo with rfl|rfl<;>omega
 .clear * - g one ho ek fj v0 ab aj LC ht hk B9M hq ha lo sub hv he ev
  by_contra! no
  have nt:-(a/2)+o/2-p+v-2*i+8*l+h/2<=0:=OB no
  have ny:-(a/2)-o/2-v-2*i+8*l+2*(h/2)<=0\/a-a/2-o/2-v-2*i+8*l+2*p+h/2<=0:=OB no
  suffices a/2=0/\v/2= -2*l/\0<= -(a/2)+o/2-p+v-2*i+8*l+h/2 by
   clear * - this no ha ev LC he sub lo ht g
   rcases lo with rfl|rfl<;>omega
  clear no
  rw[min_le_iff] at ab aj
  have small:a<=3:=by rcases lo with rfl|rfl<;>omega
  have vl:-4*l<=v:=OE small hv ev one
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
 (B9M:a<=2*o+2)
 (hk:-2*l<=k)
 (ht:-3*l<=p)
 (hv:i<=2*v+8*l+a)
 (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
 (v0:-4*l<=v+max 0 (-(a+2*r)))
 (AFp:j=0\/j=1/\4-3*l<=k/\4-3*l<=p/\4<=v+max 0 (-(a+2*r)))
 (LC:o%2=0)
 (NL:min (o+2*r) (q+2*(p-k))<=v-k)
 (Nn:min (v-k) (o+2*r)<=q+2*(p-k))
 (N5:min (k) (2*a+4*r)<=q+(v-k))
 (PL:min (q+(v-k)) (2*a+4*r)<=k)
 (N6:min (q+(v-k)) (k)<=2*a+4*r)
 (Cfr:a-a%2<=2*q)
 (ze:(r+p-v)%2=0)
 (ap:(o/2+v+p-(h+v)/2)%2=0)
 :
  0<=a+2*v-4*i+10*l-8*j+a%2-2*((a+(h+v+o)/2)%2):=by
 have On:v%2=0:=by omega
 have op:(a+(h+v+o)/2)%2=(a+p)%2:=by clear * - ap LC On;omega
 rw[op]
 clear h ap op ev hq LC
 rcases lo with rfl|rfl<;>rcases AFp with rfl|⟨rfl,c1,c2,c3⟩<;>by_cases a2:a+2*r<0<;>omega
theorem zlA {a q o k p v r i l j:ℤ}
 (one:i=0\/i=1)
 (sub:i<=l)
 (lo:l=0\/l=1)
 (ek:k%2=0)
 (hk:-2*l<=k)
 (v0:-4*l<=v+max 0 (-(a+2*r)))
 (B9M:a<=2*o+2)
 (ha:0<=a)
 (hq:0<=q)
 (ho:0<=o)
 (ev:v%2=0)
 (ht:-3*l<=p)
 (hv:i<=2*v+8*l+a)
 (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
 (AFp:j=0\/j=1/\4-3*l<=k/\4-3*l<=p/\4<=v+max 0 (-(a+2*r)))
 (aj:min (v-k) (o+2*r)<=q+2*(p-k))
 (ab:min (q+(v-k)) (2*a+4*r)<=k)
 (ai:min (q+(v-k)) (k)<=2*a+4*r)
 (ze:(r+p-v)%2=0)
 (kt:(k-2*p)%4=0)
 :
  0<=a+p+r-i+5*l-2*j-a%2-2*((k+r-p)/2%2):=by
 have w:((k+r-p)/2%2)=(p+r)/2%2:=OB kt
 rw[w]
 have even:(r+p)%2=0:=OC ev ze
 clear w ze
 by_contra! no
 have B3E:a=3/\p=0/\r= -2:=by
  clear aj ab ai
  rcases lo with rfl|rfl<;>rcases AFp with rfl|⟨rfl,c1,c2,c3⟩<;>by_cases o:a<=3<;>omega
 obtain ⟨rfl,rfl,rfl⟩:=B3E
 omega
theorem zlB {a q o k p v r i l j:ℤ}
 (lo:l=0\/l=1)
 (sub:i<=l)
 (one:i=0\/i=1)
 (hq:0<=q)
 (hk:-2*l<=k)
 (hv:i<=2*v+8*l+a)
 (B9M:a<=2*o+2)
 (ha:0<=a)
 (ho:0<=o)
 (ek:k%2=0)
 (ev:v%2=0)
 (ht:-3*l<=p)
 (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
 (v0:-4*l<=v+max 0 (-(a+2*r)))
 (reg:i=1→a=1->v= -4->0<=r)
 (AFp:j=0\/j=1/\4-3*l<=k/\4-3*l<=p/\4<=v+max 0 (-(a+2*r)))
 (aj:min (o+2*r) (q+2*(p-k))<=v-k)
 (ai:min (k) (2*a+4*r)<=q+(v-k))
 (ab:min (q+(v-k)) (2*a+4*r)<=k)
 (Cfr:a-a%2<=2*q)
 (neg:i=1→a+2*r< -1→a+2*r-2<=v)
 (ap:(a+p)%2=0)
 (w4:(k+r-p)%4=0)
 :
  0<=17*a+19*v+10*r-38*i+100*l-76*j-31*(a%2):=by
 by_contra! no
 have B3E:a<=3/\(a=1\/a=3):=by
  clear aj ai ab
  rcases lo with rfl|rfl<;>rcases AFp with rfl|⟨rfl,c1,c2,c3⟩<;>by_cases o:a<=3<;>omega
 have pat:(a=1/\r=1/\(v=4/\l=0\/v=0/\l=0\/v= -4/\l=1))\/(a=3/\r= -1/\v= -4/\l=1):=by
  clear aj ai ab
  rcases B3E.2 with rfl|rfl<;>rcases lo with rfl|rfl<;>rcases AFp with rfl|⟨rfl,c1,c2,c3⟩<;>omega
 clear * - AFp no sub one pat Cfr aj ai ab ek w4 hk ht ho ap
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
 (B9M:a<=2*o+2)
 (ek:k%2=0)
 (ht:-3*l<=p)
 (reg:i=1→a=1->v= -4->0<=r)
 (AFp:j=0\/j=1/\4-3*l<=k/\4-3*l<=p/\4<=v+max 0 (-(a+2*r)))
 (LC:o%2=0)
 (PR:min (v-k) (q+2*(p-k))<=o+2*r)
 (Nn:min (v-k) (o+2*r)<=q+2*(p-k))
 (N6:min (q+(v-k)) (k)<=2*a+4*r)
 (pivot:o+2*v=a+3*p)
 (EzN:(2*a+3*r+p-v)%2=0)
 (jl:((2*a+3*r+p-v+o)/2)%2=0)
 :
  0<=a+o+p+2*r-8*i+8*l-8*j-4*(a%2):=by
 have par:(a+r-v)%4=0:=by
  have t:(3*(a+r-v))%4=0:=OE pivot EzN jl LC
  clear * - t
  have u:3*(a+r-v)=4*(3*(a+r-v)/4):=by omega
  have MG:a+r-v=4*(a+r-v)-3*(a+r-v):=by omega
  rw[MG,u];omega
 have ar:a%2=p%2:=OC pivot LC
 suffices 0<=a+r-v+2*(p-p%2)-4*(i-l+j) by clear * - this ar pivot;omega
 clear jl EzN ar
 rcases lo with rfl|rfl<;>rcases AFp with rfl|⟨rfl,c1,c2,c3⟩<;>by_cases cf:p%2=0<;>by_cases z:v<=4<;>omega
structure OJm (d:Data) (x:L):Prop where
 A6w:min (So x d.o+2*So x d.R) (So x d.Q+2*(So x d.P-So x d.k))<=So x d.V-So x d.k/\min (So x d.V-So x d.k) (So x d.Q+2*(So x d.P-So x d.k))<=So x d.o+2*So x d.R/\min (So x d.V-So x d.k) (So x d.o+2*So x d.R)<=So x d.Q+2*(So x d.P-So x d.k)
 Dn0:min (So x d.k) (2*So x d.a+4*So x d.R)<=So x d.Q+(So x d.V-So x d.k)/\min (So x d.Q+(So x d.V-So x d.k)) (2*So x d.a+4*So x d.R)<=So x d.k/\min (So x d.Q+(So x d.V-So x d.k)) (So x d.k)<=2*So x d.a+4*So x d.R
theorem C5u (d:Data) (x:L):OJm d x:=by
 have u:=zlw x d.un (mul_ne_zero d.onz (pow_ne_zero 2 d.rn)) (mul_ne_zero d.qn (pow_ne_zero 2 d.tn)) d.rel
 rw[zln x d.onz (pow_ne_zero _ d.rn),zln x d.qn (pow_ne_zero _ d.tn),zlp x d.rn,zlp x d.tn] at u
 have e:=zlw x (mul_ne_zero d.qn d.un) d.kn (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero 2 d.an)) (pow_ne_zero 4 d.rn)) d.key
 rw[zln x d.qn d.un,zln x (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.rn),zln x d.ln (pow_ne_zero _ d.an),zlp x d.an,zlp x d.rn,show So x d.lam=0 from d.lo x] at e
 norm_num only [Nat.cast_ofNat,zero_add] at u e
 constructor<;>rw[d.atV]<;>try rw[d.atP]
 .exact OB u
 .exact OB e
structure Op3 (d:Data) (x:L):Prop where
 LWe:min (2*So x d.P) (So x d.o+2*So x d.R+So x d.V)<=So x d.den/\min (So x d.den) (So x d.o+2*So x d.R+So x d.V)<=2*So x d.P/\min (So x d.den) (2*So x d.P)<=So x d.o+2*So x d.R+So x d.V
 LVt:min (So x d.k+2*So x d.o+2*So x d.V) (2*So x d.a+2*So x d.P+So x d.den)<=So x d.aux/\min (So x d.aux) (2*So x d.a+2*So x d.P+So x d.den)<=So x d.k+2*So x d.o+2*So x d.V/\min (So x d.aux) (So x d.k+2*So x d.o+2*So x d.V)<=2*So x d.a+2*So x d.P+So x d.den
theorem zlD (d:Data) (x:L) (dn:d.den≠0) (hn:d.aux≠0):Op3 d x:=by
 have u:=zlw x dn (pow_ne_zero 2 d.pn) (mul_ne_zero (mul_ne_zero d.onz (pow_ne_zero 2 d.rn)) d.vn) rfl
 rw[zlp x d.pn,zln x (mul_ne_zero d.onz (pow_ne_zero _ d.rn)) d.vn,zln x d.onz (pow_ne_zero _ d.rn),zlp x d.rn] at u
 have h:=zlw x hn (mul_ne_zero (mul_ne_zero d.kn (pow_ne_zero 2 d.onz)) (pow_ne_zero 2 d.vn)) (mul_ne_zero (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero 2 d.an)) (pow_ne_zero 2 d.pn)) dn) rfl
 rw[zln x (mul_ne_zero d.kn (pow_ne_zero _ d.onz)) (pow_ne_zero _ d.vn),zln x d.kn (pow_ne_zero _ d.onz),zlp x d.onz,zlp x d.vn,zln x (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn)) dn,zln x (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn),zln x d.ln (pow_ne_zero _ d.an),zlp x d.an,zlp x d.pn,show So x d.lam=0 from d.lo x] at h
 norm_num only [Nat.cast_ofNat,zero_add] at u h
 exact ⟨u,h⟩
theorem zlt (w:E) (cost:ℤ)
 (wn:w^4+KT LY≠0) (wc:Mb (w^4+KT LY)<=cost)
 (hd:Ou w≠0):
 4*Mb (Ou w)<=cost\/4*Mb (Ou w)<=8:=by
 obtain ⟨low,high,lp,ls,_,de⟩:=usP 3 (by decide)
 change low.natDegree<8 at ls
 change LY=low+high^8 at de
 have ln:KT low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let f:=w+(KT high)^2
 have eq:Ou f=Ou w:=by unfold f;rw[ufR,uhJ,add_zero]
 have fn:f≠0:=fun e=>hd (by rw[<-eq,e,umm])
 have e:f^4=(w^4+KT LY)+KT low:=by
  have p:w^(2^2)+((KT high)^2)^(2^2)=(w+(KT high)^2)^(2^2):=
   (add_pow_char_pow _ _ 2 2).symm
  change (w+(KT high)^2)^(2^2)=_
  rw[<-p,<-pow_mul,de,map_add,map_pow]
  change w^4+(KT high)^8=w^4+(KT low+(KT high)^8)+KT low
  rw[add_assoc,add_comm (KT low),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have up:=ukm (e ▸ pow_ne_zero 4 fn)
 rw[<-e,udA fn,AAJ] at up
 have lim:=ujh f (by rwa[eq])
 rw[eq] at lim
 clear * - up lim wc ls
 omega
theorem zlu (w:E) (cost:ℤ)
 (wn:w^8+KT LY≠0) (wc:Mb (w^8+KT LY)<=cost)
 (hd:Ou w≠0):
 8*Mb (Ou w)<=cost\/8*Mb (Ou w)<=16:=by
 obtain ⟨low,high,lp,ls,_,de⟩:=usP 4 (by decide)
 change low.natDegree<16 at ls
 change LY=low+high^16 at de
 have ln:KT low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let f:=w+(KT high)^2
 have eq:Ou f=Ou w:=by unfold f;rw[ufR,uhJ,add_zero]
 have fn:f≠0:=fun e=>hd (by rw[<-eq,e,umm])
 have e:f^8=(w^8+KT LY)+KT low:=by
  have p:w^(2^3)+((KT high)^2)^(2^3)=(w+(KT high)^2)^(2^3):=
   (add_pow_char_pow _ _ 2 3).symm
  change (w+(KT high)^2)^(2^3)=_
  rw[<-p,<-pow_mul,de,map_add,map_pow]
  change w^8+(KT high)^16=w^8+(KT low+(KT high)^16)+KT low
  rw[add_assoc,add_comm (KT low),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have up:=ukm (e ▸ pow_ne_zero 8 fn)
 rw[<-e,udA fn,AAJ] at up
 have lim:=ujh f (by rwa[eq])
 rw[eq] at lim
 clear * - up lim wc ls
 omega
theorem zlv (x:L) {a b:E}
 (an:a≠0) (bn:b≠0) (nz':Ou (a+b)≠0):
 min (So x a-So x a%2) (So x b-So x b%2)<=So x (Ou (a+b)):=by
 rw[ufR] at nz' ⊢
 unfold So
 rw[map_add]
 apply uhn x (by rw[<-map_add];exact AQs nz')
 .by_cases ha:Ou a=0
  .left;rw[ha,map_zero]
  exact .inr (zls x an ha)
 .by_cases hb:Ou b=0
  .left;rw[hb,map_zero]
  exact .inr (zls x bn hb)
theorem zlL {a b c:E} (n:a+b+c≠0) (i j k:ℤ)
 (p:a≠0->Mb a<=i) (q:b≠0->Mb b<=j)
 (r:c≠0->Mb c<=k):
 Mb (a+b+c)<=i \/Mb (a+b+c)<=j \/Mb (a+b+c)<=k:=by
 have ha (u v:E) (hu:u≠0->Mb u<=max (max i j) k) (hv:v≠0->Mb v<=max (max i j) k)
   (hn:u+v≠0):Mb (u+v)<=max (max i j) k:=by
  by_cases u0:u=0
  .rw[u0,zero_add] at hn ⊢;exact hv hn
  by_cases v0:v=0
  .rw[v0,add_zero] at hn ⊢;exact hu hn
  exact (ukm hn).trans (max_le (hu u0) (hv v0))
 have e:=ha (a+b) c (ha a b (fun h=>(p h).trans ((le_max_left _ j).trans (le_max_left _ k)))
   (fun h=>(q h).trans ((le_max_right i _).trans (le_max_left _ k)))) (fun h=>(r h).trans (le_max_right _ _)) n
 omega
theorem zlM (d:Data) {b hh ww:E} (bg:d.Q^2=d.lam*b+KT LY*d.o^2)
 (bn:b≠0) (he:hh^2=d.Q*d.o+d.o^2*ww^2) (wf:Ou ww=0) (dn:Ou hh≠0):
 4*Mb (Ou hh)<=Mb b+2*Mb d.o\/
 4*Mb (Ou hh)<=8+4*Mb d.o:=by
 obtain ⟨low,high,lp,ls,_,de⟩:=G01
 have ln:KT low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let f:=hh+d.o*ww+d.o*(KT high)^2
 have eq:Ou f=Ou hh:=by
  unfold f;rw[ufR,ufR,ugO,ugO,d.od,wf,uhJ];simp
 have fn:f≠0:=fun e=>dn (by rw[<-eq,e,umm])
 have e:f^4=d.lam*b*d.o^2+KT low*d.o^4:=by
  unfold f
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,add_pow_char hh (d.o*ww) 2,he,mul_pow,mul_pow,
   add_assoc (d.Q*d.o) (d.o^2*ww^2),CharTwo.add_self_eq_zero,add_zero,
   add_pow_char _ _ 2,mul_pow,mul_pow,bg,de,map_add,map_pow]
  linear_combination (KT high)^8*d.o^4*CharTwo.two_eq_zero (R:=E)
 have up:=ukm (e ▸ pow_ne_zero 4 fn)
 rw[<-e,udA fn,uc8 (mul_ne_zero d.ln bn) (pow_ne_zero _ d.onz),uc8 d.ln bn,udA d.onz,
  uc8 ln (pow_ne_zero _ d.onz),udA d.onz,AAJ,d.ld] at up
 have lim:=ujh f (by rwa[eq])
 rw[eq] at lim
 clear * - up lim ls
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
theorem zlE (d:Data) (D:Mt) (ad:d.a=KT (D.gj 2))
 (Kw:∀i,D.k i<=3) {y:E} (yn:y≠0)
 (h:∀x:L,0<=So x d.a+So x d.V+4*oM D x-4*uk3 D x-(So x d.a%2)+So x y):0<=Mb d.a+Mb d.V+4*((D.n0:ℤ)+D.n1)-4*(D.n3:ℤ)-((uby.Px (D.gj 2)).natDegree:ℤ)+Mb y:=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.V)∪(support (ext y))))))
 have oi:=urE D q Finset.subset_union_left
 have sj:=u8w D Kw q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inl hx)))
 have ol:=umP D q
 rw[Nat.cast_add] at ol
 have cover:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inl hx))))
 have odd:(∑x∈q,ord x (ext d.a)%2)=((uby.Px (D.gj 2)).natDegree:ℤ):=by
  rw[ad,unq jK (D.gj 2) D.ucc q cover,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw[ucj];omega
 have sa:=ujZ _ d.an q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inl hx)))))
 have sv:=ujZ _ d.vn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inl hx))))))
 have sy:=ujZ _ yn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr hx))))))
 have ch:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,So,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,oi,sj,odd,sa,sv,sy] at ch
 linarith only[ch,ol]
theorem zlF (d:Data) (D:Mt) (ad:d.a=KT (D.gj 2))
 (Kw:∀i,D.k i<=3) (hn:d.aux≠0) {y:E} (yn:y≠0)
 (h:∀x:L,0<= -So x d.a+So x d.o-2*So x d.P+2*So x d.V-4*uem D x+16*oM D x+2*uk3 D x+So x d.aux+(So x d.a%2)+2*So x y):0<= -Mb d.a+Mb d.o-2*Mb d.P+2*Mb d.V-4*(D.n1:ℤ)+16*((D.n0:ℤ)+D.n1)+2*(D.n3:ℤ)+Mb d.aux+((uby.Px (D.gj 2)).natDegree:ℤ)+2*Mb y:=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.o)∪(support (ext d.P)∪(support (ext d.V)∪(support (ext d.aux)∪(support (ext y)))))))))
 have oi:=urE D q Finset.subset_union_left
 have sj:=u8w D Kw q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inl hx)))
 have ol:=umP D q
 rw[Nat.cast_add] at ol
 have cover:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inl hx))))
 have odd:(∑x∈q,ord x (ext d.a)%2)=((uby.Px (D.gj 2)).natDegree:ℤ):=by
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
 simp only[Finset.sum_const_zero,So,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,oi,sj,odd,sa,so,sp,sv,sh,sy] at ch
 linarith only[ch,ol]
theorem zlG (d:Data) (D:Mt) (ad:d.a=KT (D.gj 2))
 (Kw:∀i,D.k i<=3) {y:E} (yn:y≠0)
 (h:∀x:L,0<=So x d.a+2*So x d.V-4*uem D x+10*oM D x-8*uk3 D x+(So x d.a%2)+2*So x y):0<=Mb d.a+2*Mb d.V-4*(D.n1:ℤ)+10*((D.n0:ℤ)+D.n1)-8*(D.n3:ℤ)+((uby.Px (D.gj 2)).natDegree:ℤ)+2*Mb y:=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.V)∪(support (ext y))))))
 have oi:=urE D q Finset.subset_union_left
 have sj:=u8w D Kw q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inl hx)))
 have ol:=umP D q
 rw[Nat.cast_add] at ol
 have cover:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inl hx))))
 have odd:(∑x∈q,ord x (ext d.a)%2)=((uby.Px (D.gj 2)).natDegree:ℤ):=by
  rw[ad,unq jK (D.gj 2) D.ucc q cover,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw[ucj];omega
 have sa:=ujZ _ d.an q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inl hx)))))
 have sv:=ujZ _ d.vn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inl hx))))))
 have sy:=ujZ _ yn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr hx))))))
 have ch:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,So,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,oi,sj,odd,sa,sv,sy] at ch
 linarith only[ch,ol]
theorem zlH (d:Data) (D:Mt) (ad:d.a=KT (D.gj 2))
 (Kw:∀i,D.k i<=3) {y:E} (yn:y≠0)
 (h:∀x:L,0<=So x d.a+So x d.P+So x d.R-uem D x+5*oM D x-2*uk3 D x-(So x d.a%2)+2*So x y):0<=Mb d.a+Mb d.P+Mb d.R-(D.n1:ℤ)+5*((D.n0:ℤ)+D.n1)-2*(D.n3:ℤ)-((uby.Px (D.gj 2)).natDegree:ℤ)+2*Mb y:=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.P)∪(support (ext d.R)∪(support (ext y)))))))
 have oi:=urE D q Finset.subset_union_left
 have sj:=u8w D Kw q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inl hx)))
 have ol:=umP D q
 rw[Nat.cast_add] at ol
 have cover:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inl hx))))
 have odd:(∑x∈q,ord x (ext d.a)%2)=((uby.Px (D.gj 2)).natDegree:ℤ):=by
  rw[ad,unq jK (D.gj 2) D.ucc q cover,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw[ucj];omega
 have sa:=ujZ _ d.an q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inl hx)))))
 have sp:=ujZ _ d.pn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inl hx))))))
 have sr:=ujZ _ d.rn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
 have sy:=ujZ _ yn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr (.inr hx)))))))
 have ch:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,So,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,oi,sj,odd,sa,sp,sr,sy] at ch
 linarith only[ch,ol]
theorem zlI (d:Data) (D:Mt) (ad:d.a=KT (D.gj 2))
 (Kw:∀i,D.k i<=3)
 (h:∀x:L,0<=17*So x d.a+19*So x d.V+10*So x d.R-38*uem D x+100*oM D x-76*uk3 D x-31*(So x d.a%2)):0<=17*Mb d.a+19*Mb d.V+10*Mb d.R-38*(D.n1:ℤ)+100*((D.n0:ℤ)+D.n1)-76*(D.n3:ℤ)-31*((uby.Px (D.gj 2)).natDegree:ℤ):=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.R)∪(support (ext d.V))))))
 have oi:=urE D q Finset.subset_union_left
 have sj:=u8w D Kw q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inl hx)))
 have ol:=umP D q
 rw[Nat.cast_add] at ol
 have cover:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inl hx))))
 have odd:(∑x∈q,ord x (ext d.a)%2)=((uby.Px (D.gj 2)).natDegree:ℤ):=by
  rw[ad,unq jK (D.gj 2) D.ucc q cover,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw[ucj];omega
 have sa:=ujZ _ d.an q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inl hx)))))
 have sr:=ujZ _ d.rn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inl hx))))))
 have sv:=ujZ _ d.vn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr hx))))))
 have ch:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,So,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,oi,sj,odd,sa,sr,sv] at ch
 linarith only[ch,ol]
theorem zlJ (d:Data) (D:Mt) (ad:d.a=KT (D.gj 2))
 (Kw:∀i,D.k i<=3)
 (h:∀x:L,0<=So x d.a+So x d.o+So x d.P+2*So x d.R-8*uem D x+8*oM D x-8*uk3 D x-4*(So x d.a%2)):0<=Mb d.a+Mb d.o+Mb d.P+2*Mb d.R-8*(D.n1:ℤ)+8*((D.n0:ℤ)+D.n1)-8*(D.n3:ℤ)-4*((uby.Px (D.gj 2)).natDegree:ℤ):=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.o)∪(support (ext d.P)∪(support (ext d.R)))))))
 have oi:=urE D q Finset.subset_union_left
 have sj:=u8w D Kw q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inl hx)))
 have ol:=umP D q
 rw[Nat.cast_add] at ol
 have cover:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inl hx))))
 have odd:(∑x∈q,ord x (ext d.a)%2)=((uby.Px (D.gj 2)).natDegree:ℤ):=by
  rw[ad,unq jK (D.gj 2) D.ucc q cover,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw[ucj];omega
 have sa:=ujZ _ d.an q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inl hx)))))
 have so:=ujZ _ d.onz q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inl hx))))))
 have sp:=ujZ _ d.pn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
 have sr:=ujZ _ d.rn q (by intro x hx;simp only [q,Finset.mem_union];exact (.inr (.inr (.inr (.inr (.inr (.inr hx)))))))
 have ch:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,So,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,oi,sj,odd,sa,so,sp,sr] at ch
 linarith only[ch,ol]
theorem APx (d:Data) (D:Mt) (ad:d.a=KT (D.gj 2))
 (ON:∀x:L,YC d x (uem D x) (oM D x))
 (Kw:∀i,D.k i<=3)
 (BTi:∀x:L,uk3 D x=0\/uk3 D x=1/\
  4-3*oM D x<=So x d.k/\4-3*oM D x<=So x d.P/\
  4<=So x d.V+max 0 (-(So x d.a+2*So x d.R)))
 (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam)
 {y₀:E} (z:Ou d.root=0) (yn:y₀≠0) (ys:d.root*d.o=y₀^2)
 (zh:Ou y₀=0):0<=Mb d.a+Mb d.o+Mb d.P+2*Mb d.R-8*(D.n1:ℤ)+8*((D.n0:ℤ)+D.n1)-8*(D.n3:ℤ)-4*((uby.Px (D.gj 2)).natDegree:ℤ):=by
 apply zlJ d D ad Kw
 intro x
 have s:=ON x
 have cr:=BTi x
 let l:=oM D x
 let i:=uem D x
 let j:=uk3 D x
 have f:=C5u d x
 obtain ⟨rel,rt,_⟩:=d.IEn x s dn nn gl
 have rz:=AqY x d.DE9 z
 change So x d.root%2=0 at rz
 rw[rt] at rz
 have yv:=congrArg (So x) ys
 rw[zln x d.DE9 d.onz,zlp x yn,rt] at yv
 have yy:=AqY x yn zh
 change So x y₀%2=0 at yy
 have yz:((2*So x d.a+3*So x d.R+So x d.P-So x d.V+So x d.o)/2)%2=0:=OC yv yy
 exact zlC (a:=So x d.a) (q:=So x d.Q) (o:=So x d.o) (k:=So x d.k) (p:=So x d.P) (v:=So x d.V) (r:=So x d.R) (i:=i) (l:=l) (j:=j) s.lo s.sub s.ev s.one s.ho s.hk s.fj s.v0 s.hv s.ha s.hq s.B9M s.ek s.ht s.reg cr (AqY x d.onz d.od) (f.A6w.2.1) (f.A6w.2.2) (f.Dn0.2.2) rel rz yz
set_option maxHeartbeats 12000000
theorem O18 (d:Data) (D:Mt) (ad:d.a=KT (D.gj 2))
 (ON:∀x:L,YC d x (uem D x) (oM D x))
 (Kw:∀i,D.k i<=3)
 (BTi:∀x:L,uk3 D x=0\/uk3 D x=1/\
   4-3*oM D x<=So x d.k/\4-3*oM D x<=So x d.P/\
   4<=So x d.V+max 0 (-(So x d.a+2*So x d.R)))
 {b g:E} (bg:d.Q^2=d.lam*b+KT LY*d.o^2) (bn:b≠0) (gl:g^2=d.lam)
 (kd:Ou d.k=0) (vd:Ou d.V=0) (qd:Ou d.Q=0)
 {cost:ℤ} (wn:(d.R/d.T)^4+KT LY≠0) (wc:Mb ((d.R/d.T)^4+KT LY)<=cost)
 (dn:d.den≠0) (hn:d.aux≠0)
 (top:Mb d.aux+(Mb d.o+2*Mb d.R+Mb d.V)<=
  2*Mb d.a+6*Mb d.P):
 K5I (Mb d.a) (Mb d.o) (Mb d.P) (Mb d.V)
   (Mb d.R) (Mb d.T) (Mb d.u) (D.n0+D.n1) D.n1
    (Mb b) (uby.Px (D.gj 2)).natDegree D.n3 cost:=by
 unfold K5I
 dsimp only
 obtain ⟨io,hi⟩:=(uh9 d.o).mp d.od
 obtain ⟨uv,hv⟩:=(uh9 d.V).mp vd
 obtain ⟨gg,hg⟩:=(uh9 (d.k*d.V)).mp (by rw[ugO,kd,vd,zero_mul,mul_zero,add_zero])
 have de:Ou d.den=0:=by
  unfold den
  rw[ufR,uhJ,ugO,ugO,d.od,uhJ,vd];ring
 have ae:Ou d.aux=0:=by
  have dl:Ou d.lam=0:=by rw[<-gl,uhJ]
  unfold aux
  simp only[ufR,ugO,uhJ,dl,kd,de,zero_mul,mul_zero,add_zero]
 obtain ⟨ss,hs⟩:=(uh9 (d.aux*d.V)).mp (by rw[ugO,ae,vd,zero_mul,mul_zero,add_zero])
 let aa:=g*d.a
 have aj:aa^2=d.lam*d.a^2:=by unfold aa;rw[mul_pow,gl]
 have ab:=hi.symm
 have ai:=hv.symm
 have al:=hg.symm
 have ak:=hs.symm
 have K3:aa≠0:=by intro h;apply (mul_ne_zero d.ln (pow_ne_zero 2 d.an));rw[<-aj,h,zero_pow (by decide)]
 have K2:io≠0:=by intro h;apply d.onz;rw[<-ab,h,zero_pow (by decide)]
 have uvn:uv≠0:=by intro h;apply d.vn;rw[<-ai,h,zero_pow (by decide)]
 have K9:gg≠0:=by intro h;apply (mul_ne_zero d.kn d.vn);rw[<-al,h,zero_pow (by decide)]
 have K4:ss≠0:=by intro h;apply (mul_ne_zero hn d.vn);rw[<-ak,h,zero_pow (by decide)]
 let hh:E:=((gg*io)/d.P)
 have aq:hh≠0:=(div_ne_zero (mul_ne_zero K9 K2) d.pn)
 let ww:E:=(d.R/d.T)
 have P7:ww≠0:=(div_ne_zero d.rn d.tn)
 let zz:E:=((d.R*d.P)/d.V)
 have Ln:zz≠0:=(div_ne_zero (mul_ne_zero d.rn d.pn) d.vn)
 let dd:E:=(((io*d.V)*d.P)/ss)
 have ddn:dd≠0:=(div_ne_zero (mul_ne_zero (mul_ne_zero K2 d.vn) d.pn) K4)
 let bb:E:=((d.P^2)/(io*(uv^3)))
 have bbn:bb≠0:=(div_ne_zero (pow_ne_zero 2 d.pn) (mul_ne_zero K2 (pow_ne_zero 3 uvn)))
 let xx:E:=((aa*(d.P^4))/((ss*io)*d.V))
 have LP:xx≠0:=(div_ne_zero (mul_ne_zero K3 (pow_ne_zero 4 d.pn)) (mul_ne_zero (mul_ne_zero K4 K2) d.vn))
 let mm:E:=(((aa^2)*(d.P^2))/(d.o*d.V))
 have Mr:mm≠0:=(div_ne_zero (mul_ne_zero (pow_ne_zero 2 K3) (pow_ne_zero 2 d.pn)) (mul_ne_zero d.onz d.vn))
 let rr:E:=((aa*d.V)/d.P)
 have Mc:rr≠0:=(div_ne_zero (mul_ne_zero K3 d.vn) d.pn)
 have av:hh^2=d.o*d.u/d.T^2:=by
  unfold hh
  rw[div_pow,mul_pow,al,ab]
  have kn:=d.kn;have tn:=d.tn
  unfold V P
  field_simp<;>ring
 have w2:hh^2=d.Q*d.o+d.o^2*ww^2:=by
  rw[av,d.rel]
  unfold ww
  have tn:=d.tn
  field_simp<;>ring
 have Nr:zz=ww*(d.T^2/d.u):=by
  unfold zz ww P V
  have kn:=d.kn;have tn:=d.tn;have un:=d.un
  field_simp
  <;>ring
 have root:(d.P+io*d.R*uv)^2=d.den:=by
  rw[add_pow_char _ _ 2,mul_pow,mul_pow,ab,ai];rfl
 have N9:ss=gg*d.o*d.V+aa*d.P*(d.P+io*d.R*uv)*uv:=by
  apply F8v
  rw[ak,add_pow_char _ _ 2,mul_pow,mul_pow,al,mul_pow,mul_pow,mul_pow,aj,root,ai]
  unfold aux
  linear_combination (d.k*d.o^2*d.V^3+d.lam*d.a^2*d.P^2*d.den*d.V)*CharTwo.two_eq_zero (R:=E)
 have N8:ss*(d.P+io*d.R*uv)=uv*(d.o*d.V^2+aa*d.P^3):=by
  apply F8v
  rw[mul_pow,ak,root,mul_pow,ai,add_pow_char _ _ 2,mul_pow,mul_pow,aj]
  rw[show d.o^2*(d.V^2)^2+d.lam*d.a^2*(d.P^3)^2=d.aux*d.den by rw[<-d.cancel];unfold num;ring]
  linear_combination d.aux*d.den*d.V*CharTwo.two_eq_zero (R:=E)
 have pn:=d.pn;have vn:=d.vn;have on:=d.onz
 have IFa:zz+bb=xx+dd:=by
  calc
   zz+bb=d.P*(d.P+io*d.R*uv)/(io*uv*d.V):=by
    unfold zz bb
    rw[<-ai]
    field_simp<;>ring
   _=d.P*(ss*(d.P+io*d.R*uv))/(ss*io*uv*d.V):=by field_simp<;>ring
   _=xx+dd:=by
    rw[N8]
    unfold xx dd
    rw[<-ab]
    field_simp<;>ring
 have Md:zz=xx+dd+bb:=by rw[<-IFa,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have am:hh=1/dd+mm*dd+rr*dd:=by
  have he:1/dd=hh+rr*(zz+bb):=by
   calc
    1/dd=ss/(io*d.V*d.P):=by unfold dd;field_simp
    _=hh+rr*(zz+bb):=by
     rw[N9]
     unfold hh rr zz bb
     rw[<-ab,<-ai]
     field_simp<;>ring
  have P6:rr*xx=mm*dd:=by
   unfold rr xx mm dd
   rw[<-ab]
   field_simp<;>ring
  rw[he,IFa,mul_add,P6]
  linear_combination (-(mm*dd+rr*dd))*CharTwo.two_eq_zero (R:=E)
 have mf:Ou mm=0:=by
  unfold mm
  rw[uv7 _ _ (mul_ne_zero d.onz d.vn),ugO,uhJ,uhJ,ugO,d.od,vd];ring
 have Lq:=congrArg (Mb) aj
 rw[udA K3 2,uc8 d.ln (pow_ne_zero 2 d.an),udA d.an 2,d.ld] at Lq
 have Lw:=congrArg (Mb) ab
 rw[udA K2 2] at Lw
 have MP:=congrArg (Mb) ai
 rw[udA uvn 2] at MP
 have Mp:=congrArg (Mb) al
 rw[udA K9 2,uc8 d.kn d.vn] at Mp
 have M8:=congrArg (Mb) ak
 rw[udA K4 2,uc8 hn d.vn] at M8
 have dhh:=(ufz (mul_ne_zero K9 K2) d.pn)
 rw[uc8 K9 K2] at dhh
 rw[<-show hh=((gg*io)/d.P) from rfl] at dhh
 have MT:=(ufz d.rn d.tn)
 rw[<-show ww=(d.R/d.T) from rfl] at MT
 have MZ:=(ufz (mul_ne_zero d.rn d.pn) d.vn)
 rw[uc8 d.rn d.pn] at MZ
 rw[<-show zz=((d.R*d.P)/d.V) from rfl] at MZ
 have ddd:=(ufz (mul_ne_zero (mul_ne_zero K2 d.vn) d.pn) K4)
 rw[uc8 (mul_ne_zero K2 d.vn) d.pn,uc8 K2 d.vn] at ddd
 rw[<-show dd=(((io*d.V)*d.P)/ss) from rfl] at ddd
 have Ls:=(ufz (pow_ne_zero 2 d.pn) (mul_ne_zero K2 (pow_ne_zero 3 uvn)))
 rw[uc8 K2 (pow_ne_zero 3 uvn),udA uvn 3,udA d.pn 2] at Ls
 rw[<-show bb=((d.P^2)/(io*(uv^3))) from rfl] at Ls
 have dxx:=(ufz (mul_ne_zero K3 (pow_ne_zero 4 d.pn)) (mul_ne_zero (mul_ne_zero K4 K2) d.vn))
 rw[uc8 K3 (pow_ne_zero 4 d.pn),udA d.pn 4,uc8 (mul_ne_zero K4 K2) d.vn,uc8 K4 K2] at dxx
 rw[<-show xx=((aa*(d.P^4))/((ss*io)*d.V)) from rfl] at dxx
 have Lx:=(ufz (mul_ne_zero (pow_ne_zero 2 K3) (pow_ne_zero 2 d.pn)) (mul_ne_zero d.onz d.vn))
 rw[uc8 (pow_ne_zero 2 K3) (pow_ne_zero 2 d.pn),udA K3 2,udA d.pn 2,uc8 d.onz d.vn] at Lx
 rw[<-show mm=(((aa^2)*(d.P^2))/(d.o*d.V)) from rfl] at Lx
 have M5:=(ufz (mul_ne_zero K3 d.vn) d.pn)
 rw[uc8 K3 d.vn] at M5
 rw[<-show rr=((aa*d.V)/d.P) from rfl] at M5
 norm_num only[Nat.cast_ofNat,zero_add] at Lq Lw MP Mp M8 dhh MT MZ ddd Ls dxx Lx M5
 have ud:Ou d.u=0:=by
  rw[d.rel,ufR,ugO,ugO,d.od,qd,uhJ,uhJ];ring
 have zn:d.T^2/d.u≠0:=div_ne_zero (pow_ne_zero _ d.tn) d.un
 have dz:Ou zz=Ou ww*(d.T^2/d.u):=by
  rw[Nr,ugO,uv7 _ _ d.un,uhJ,ud];ring
 by_cases zf:Ou zz=0
 swap
 .left
  have wd:Ou ww≠0:=fun e=>zf (by rw[dz,e,zero_mul])
  have Nt:=zlt ww cost wn wc wd
  have ez:=congrArg Mb dz
  rw[uc8 wd zn,ufz (pow_ne_zero _ d.tn) d.un,udA d.tn] at ez
  have ch:=zlE d D ad Kw (y:=Ou zz) zf (by
   intro x
   have s:=ON x
   have cr:=BTi x
   let l:=oM D x
   let i:=uem D x
   let j:=uk3 D x
   have AAO:=zlx (a:=So x d.a) (k:=So x d.k) (p:=So x d.P) (v:=So x d.V) (r:=So x d.R) (l:=l) (j:=j) s.ev s.ht s.fj cr
   have oz:=zlq x (mul_ne_zero d.rn d.pn) d.vn
   rw[zln x d.rn d.pn] at oz
   change So x zz=_ at oz
   have der:=zls x Ln zf
   clear * - AAO oz der
   omega)
  clear * - ch ez Nt
  omega
 right
 have wf:Ou ww=0:=(mul_eq_zero.mp (dz.symm.trans zf)).resolve_right zn
 by_cases df:Ou dd=0
 swap
 .left
  have der:Ou (1/dd)+Ou (rr*dd)+Ou hh=mm*Ou dd:=by
   have deq:=congrArg Ou am
   rw[ufR,ufR,ugO mm,mf,zero_mul,zero_add] at deq
   rw[deq]
   linear_combination (Ou (1/dd)+Ou (rr*dd))*CharTwo.two_eq_zero (R:=E)
  have ao:Mb (1/dd)= -Mb dd:=by
   rw[ufz one_ne_zero ddn]
   have h:=uc8 (show (1:E)≠0 from one_ne_zero) ddn
   rw[one_mul] at h
   omega
  let m:=max (Mb b+2*Mb d.o) (8+4*Mb d.o)
  have hx:=zlL (der.symm ▸ mul_ne_zero Mr df) (-Mb dd) (Mb rr+Mb dd) (m/4)
    (fun z=>by have q:=ujh _ z;rw[ao] at q;omega)
    (fun z=>by have q:=ujh _ z;rw[uc8 Mc ddn] at q;omega)
    (fun z=>by have q:=zlM d bg bn w2 wf z;unfold m;omega)
  rw[der,uc8 Mr df] at hx
  unfold m at hx
  have ch:=zlF d D ad Kw hn (y:=Ou dd/dd) (div_ne_zero df ddn) (by
   intro x
   have s:=ON x
   have cr:=BTi x
   let l:=oM D x
   let i:=uem D x
   let j:=uk3 D x
   have f:=C5u d x
   have L7:=congrArg (So x) aj
   rw[zlp x K3 2,zln x d.ln (pow_ne_zero 2 d.an),zlp x d.an 2,show So x d.lam=0 from d.lo x] at L7
   have K7:=congrArg (So x) ab
   rw[zlp x K2 2] at K7
   have L8:=congrArg (So x) ai
   rw[zlp x uvn 2] at L8
   have LI:=congrArg (So x) al
   rw[zlp x K9 2,zln x d.kn d.vn] at LI
   have L6:=congrArg (So x) ak
   rw[zlp x K4 2,zln x hn d.vn] at L6
   have Kj:=(zlq x (mul_ne_zero K9 K2) d.pn)
   rw[zln x K9 K2] at Kj
   rw[<-show hh=((gg*io)/d.P) from rfl] at Kj
   have L9:=(zlq x d.rn d.tn)
   rw[<-show ww=(d.R/d.T) from rfl] at L9
   have K5:=(zlq x (mul_ne_zero d.rn d.pn) d.vn)
   rw[zln x d.rn d.pn] at K5
   rw[<-show zz=((d.R*d.P)/d.V) from rfl] at K5
   have odd:=(zlq x (mul_ne_zero (mul_ne_zero K2 d.vn) d.pn) K4)
   rw[zln x (mul_ne_zero K2 d.vn) d.pn,zln x K2 d.vn] at odd
   rw[<-show dd=(((io*d.V)*d.P)/ss) from rfl] at odd
   have K6:=(zlq x (pow_ne_zero 2 d.pn) (mul_ne_zero K2 (pow_ne_zero 3 uvn)))
   rw[zln x K2 (pow_ne_zero 3 uvn),zlp x uvn 3,zlp x d.pn 2] at K6
   rw[<-show bb=((d.P^2)/(io*(uv^3))) from rfl] at K6
   have K8:=(zlq x (mul_ne_zero K3 (pow_ne_zero 4 d.pn)) (mul_ne_zero (mul_ne_zero K4 K2) d.vn))
   rw[zln x K3 (pow_ne_zero 4 d.pn),zlp x d.pn 4,zln x (mul_ne_zero K4 K2) d.vn,zln x K4 K2] at K8
   rw[<-show xx=((aa*(d.P^4))/((ss*io)*d.V)) from rfl] at K8
   have L5:=(zlq x (mul_ne_zero K3 d.vn) d.pn)
   rw[zln x K3 d.vn] at L5
   rw[<-show rr=((aa*d.V)/d.P) from rfl] at L5
   norm_num only[Nat.cast_ofNat,zero_add] at L7 K7 L8 LI L6 Kj L9 K5 odd K6 K8 L5
   have ov:=d.atV x
   have op:=d.atP x
   have ze:(So x d.R+So x d.P-So x d.V)%2=0:=by
    have e:=AqY x Ln zf
    change So x zz%2=0 at e
    exact OC e K5
   have fe:=zlD d x dn hn
   have AAO:=zly (a:=So x d.a) (q:=So x d.Q) (o:=So x d.o) (k:=So x d.k) (p:=So x d.P) (v:=So x d.V) (r:=So x d.R) (i:=i) (l:=l) (j:=j) (h:=So x d.aux) (e:=So x d.den) s.lo s.sub s.ev s.one s.ek (AqY x d.onz d.od) s.hk s.fj s.hq (by have:=s.ev;clear * - L6 this;omega) ze s.ha s.ho s.B9M s.ht s.hv s.v0 cr (f.A6w.1) (f.A6w.2.1) (f.A6w.2.2) (f.Dn0.1) (f.Dn0.2.1) (f.Dn0.2.2) (fe.LWe.1) (fe.LWe.2.1) (fe.LVt.1) (fe.LVt.2.2) s.Cfr
   have hd:=zls x ddn df
   have rel:Ou (xx+bb)=Ou dd:=by
    have e:xx+bb=zz+dd:=by rw[Md,add_right_comm xx dd bb,add_assoc (xx+bb),CharTwo.add_self_eq_zero,add_zero]
    rw[e,ufR,zf,zero_add]
   have le:=zlv x LP bbn (by rwa[rel])
   rw[rel] at le
   rw[zlq x df ddn]
   try dsimp only at AAO
   have a1:So x dd=So x d.o/2+So x d.V+So x d.P-(So x d.aux+So x d.V)/2:=by clear * - odd K7 L6;omega
   have a2:So x xx=So x d.a-(So x d.aux+So x d.V+So x d.o)/2+4*So x d.P-So x d.V:=OE K8 L7 K7 L6
   have a3:So x bb=2*So x d.P-So x d.o/2-3*(So x d.V/2):=by clear * - K6 K7 L8;omega
   clear * - AAO hd le a1 a2 a3
   omega)
  rw[ufz df ddn] at ch
  clear * - ch top hx Lx M5 ddd Lq M8 Lw
  omega
 right
 have xb:Ou xx=Ou bb:=by
  have e:=congrArg Ou Md
  rw[ufR,ufR,zf,df,add_zero] at e
  calc
   _=Ou xx+(Ou xx+Ou bb):=by rw[<-e,add_zero]
   _=_:=by rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 by_cases xf:Ou xx=0
 swap
 .left
  have up:=ujh bb (by rwa[<-xb])
  rw[<-xb] at up
  have ch:=zlG d D ad Kw (y:=Ou xx/xx) (div_ne_zero xf LP) (by
   intro x
   have s:=ON x
   have cr:=BTi x
   let l:=oM D x
   let i:=uem D x
   let j:=uk3 D x
   have f:=C5u d x
   have L7:=congrArg (So x) aj
   rw[zlp x K3 2,zln x d.ln (pow_ne_zero 2 d.an),zlp x d.an 2,show So x d.lam=0 from d.lo x] at L7
   have K7:=congrArg (So x) ab
   rw[zlp x K2 2] at K7
   have L8:=congrArg (So x) ai
   rw[zlp x uvn 2] at L8
   have LI:=congrArg (So x) al
   rw[zlp x K9 2,zln x d.kn d.vn] at LI
   have L6:=congrArg (So x) ak
   rw[zlp x K4 2,zln x hn d.vn] at L6
   have Kj:=(zlq x (mul_ne_zero K9 K2) d.pn)
   rw[zln x K9 K2] at Kj
   rw[<-show hh=((gg*io)/d.P) from rfl] at Kj
   have L9:=(zlq x d.rn d.tn)
   rw[<-show ww=(d.R/d.T) from rfl] at L9
   have K5:=(zlq x (mul_ne_zero d.rn d.pn) d.vn)
   rw[zln x d.rn d.pn] at K5
   rw[<-show zz=((d.R*d.P)/d.V) from rfl] at K5
   have odd:=(zlq x (mul_ne_zero (mul_ne_zero K2 d.vn) d.pn) K4)
   rw[zln x (mul_ne_zero K2 d.vn) d.pn,zln x K2 d.vn] at odd
   rw[<-show dd=(((io*d.V)*d.P)/ss) from rfl] at odd
   have K6:=(zlq x (pow_ne_zero 2 d.pn) (mul_ne_zero K2 (pow_ne_zero 3 uvn)))
   rw[zln x K2 (pow_ne_zero 3 uvn),zlp x uvn 3,zlp x d.pn 2] at K6
   rw[<-show bb=((d.P^2)/(io*(uv^3))) from rfl] at K6
   have K8:=(zlq x (mul_ne_zero K3 (pow_ne_zero 4 d.pn)) (mul_ne_zero (mul_ne_zero K4 K2) d.vn))
   rw[zln x K3 (pow_ne_zero 4 d.pn),zlp x d.pn 4,zln x (mul_ne_zero K4 K2) d.vn,zln x K4 K2] at K8
   rw[<-show xx=((aa*(d.P^4))/((ss*io)*d.V)) from rfl] at K8
   have L5:=(zlq x (mul_ne_zero K3 d.vn) d.pn)
   rw[zln x K3 d.vn] at L5
   rw[<-show rr=((aa*d.V)/d.P) from rfl] at L5
   norm_num only[Nat.cast_ofNat,zero_add] at L7 K7 L8 LI L6 Kj L9 K5 odd K6 K8 L5
   have ov:=d.atV x
   have op:=d.atP x
   have ze:(So x d.R+So x d.P-So x d.V)%2=0:=by
    have e:=AqY x Ln zf
    change So x zz%2=0 at e
    exact OC e K5
   have ap:(So x d.o/2+So x d.V+So x d.P-(So x d.aux+So x d.V)/2)%2=0:=by
    have e:=AqY x ddn df
    change So x dd%2=0 at e
    exact OE e odd K7 L6
   have AAO:=zlz (a:=So x d.a) (q:=So x d.Q) (o:=So x d.o) (k:=So x d.k) (p:=So x d.P) (v:=So x d.V) (r:=So x d.R) (i:=i) (l:=l) (j:=j) (h:=So x d.aux) s.lo s.sub s.ev s.one s.ek s.hq s.ho s.ha s.B9M s.hk s.ht s.hv s.fj s.v0 cr (AqY x d.onz d.od) (f.A6w.1) (f.A6w.2.2) (f.Dn0.1) (f.Dn0.2.1) (f.Dn0.2.2) s.Cfr ze ap
   have der:=zls x LP xf
   have ev:=s.ev
   rw[zlq x xf LP]
   have xp:So x xx%2=(So x d.a+(So x d.aux+So x d.V+So x d.o)/2)%2:=by
    clear * - K8 L7 K7 L6 ev
    omega
   rw[xp] at der
   clear * - AAO der
   omega)
  rw[ufz xf LP] at ch
  clear * - ch top up dxx Ls Lq M8 Lw MP
  omega
 right
 have bf:Ou bb=0:=xb.symm.trans xf
 have rf:Ou rr=0:=by
  have e:rr*xx=mm*dd:=by
   unfold rr xx mm dd
   rw[<-ab]
   field_simp<;>ring
  have deq:=congrArg Ou e
  rw[ugO,ugO,xf,mf,df,mul_zero,add_zero,mul_zero,zero_mul,add_zero] at deq
  exact (mul_eq_zero.mp deq).resolve_right LP
 have hf:Ou hh=0:=by
  rw[am,ufR,ufR,ugO,ugO,mf,df,rf]
  have f:Ou (1:E)=0:=by simpa only [one_pow] using uhJ (1:E)
  rw[uv7 _ _ ddn,f,df];ring
 obtain ⟨yy,ys⟩:=(uh9 ww).mp wf
 have yn:yy≠0:=fun e=>P7 (by rw[ys,e,zero_pow (by decide)])
 have yd:=congrArg Mb ys
 rw[udA yn] at yd
 by_cases yf:Ou yy=0
 swap
 .left
  have eq:yy^8=ww^4:=by rw[ys,<-pow_mul]
  have lim:=zlu yy cost (by rwa[eq]) (by rwa[eq]) yf
  have ch:=zlH d D ad Kw (y:=Ou yy/yy) (div_ne_zero yf yn) (by
   intro x
   have s:=ON x
   have cr:=BTi x
   let l:=oM D x
   let i:=uem D x
   let j:=uk3 D x
   have f:=C5u d x
   have L7:=congrArg (So x) aj
   rw[zlp x K3 2,zln x d.ln (pow_ne_zero 2 d.an),zlp x d.an 2,show So x d.lam=0 from d.lo x] at L7
   have K7:=congrArg (So x) ab
   rw[zlp x K2 2] at K7
   have L8:=congrArg (So x) ai
   rw[zlp x uvn 2] at L8
   have LI:=congrArg (So x) al
   rw[zlp x K9 2,zln x d.kn d.vn] at LI
   have L6:=congrArg (So x) ak
   rw[zlp x K4 2,zln x hn d.vn] at L6
   have Kj:=(zlq x (mul_ne_zero K9 K2) d.pn)
   rw[zln x K9 K2] at Kj
   rw[<-show hh=((gg*io)/d.P) from rfl] at Kj
   have L9:=(zlq x d.rn d.tn)
   rw[<-show ww=(d.R/d.T) from rfl] at L9
   have K5:=(zlq x (mul_ne_zero d.rn d.pn) d.vn)
   rw[zln x d.rn d.pn] at K5
   rw[<-show zz=((d.R*d.P)/d.V) from rfl] at K5
   have odd:=(zlq x (mul_ne_zero (mul_ne_zero K2 d.vn) d.pn) K4)
   rw[zln x (mul_ne_zero K2 d.vn) d.pn,zln x K2 d.vn] at odd
   rw[<-show dd=(((io*d.V)*d.P)/ss) from rfl] at odd
   have K6:=(zlq x (pow_ne_zero 2 d.pn) (mul_ne_zero K2 (pow_ne_zero 3 uvn)))
   rw[zln x K2 (pow_ne_zero 3 uvn),zlp x uvn 3,zlp x d.pn 2] at K6
   rw[<-show bb=((d.P^2)/(io*(uv^3))) from rfl] at K6
   have K8:=(zlq x (mul_ne_zero K3 (pow_ne_zero 4 d.pn)) (mul_ne_zero (mul_ne_zero K4 K2) d.vn))
   rw[zln x K3 (pow_ne_zero 4 d.pn),zlp x d.pn 4,zln x (mul_ne_zero K4 K2) d.vn,zln x K4 K2] at K8
   rw[<-show xx=((aa*(d.P^4))/((ss*io)*d.V)) from rfl] at K8
   have L5:=(zlq x (mul_ne_zero K3 d.vn) d.pn)
   rw[zln x K3 d.vn] at L5
   rw[<-show rr=((aa*d.V)/d.P) from rfl] at L5
   norm_num only[Nat.cast_ofNat,zero_add] at L7 K7 L8 LI L6 Kj L9 K5 odd K6 K8 L5
   have ov:=d.atV x
   have op:=d.atP x
   have ze:(So x d.R+So x d.P-So x d.V)%2=0:=by
    have e:=AqY x Ln zf
    change So x zz%2=0 at e
    exact OC e K5
   have ol:=AqY x Mc rf
   change So x rr%2=0 at ol
   have ev:=s.ev
   have ob:=AqY x bbn bf
   have oh:=AqY x aq hf
   change So x bb%2=0 at ob
   change So x hh%2=0 at oh
   have kt:(So x d.k-2*So x d.P)%4=0:=by clear * - ob oh K6 Kj K7 L8 LI ev;omega
   have AAO:=zlA (a:=So x d.a) (q:=So x d.Q) (o:=So x d.o) (k:=So x d.k) (p:=So x d.P) (v:=So x d.V) (r:=So x d.R) (i:=i) (l:=l) (j:=j) s.one s.sub s.lo s.ek s.hk s.v0 s.B9M s.ha s.hq s.ho s.ev s.ht s.hv s.fj cr (f.A6w.2.2) (f.Dn0.2.1) (f.Dn0.2.2) ze kt
   have oy:=congrArg (So x) ys
   rw[zlp x yn] at oy
   have der:=zls x yn yf
   rw[zlq x yf yn]
   clear * - AAO der L9 op oy
   omega)
  rw[ufz yf yn] at ch
  clear * - ch yd MT lim
  omega
 right
 exact zlI d D ad Kw (by
  intro x
  have s:=ON x
  have cr:=BTi x
  let l:=oM D x
  let i:=uem D x
  let j:=uk3 D x
  have f:=C5u d x
  have L7:=congrArg (So x) aj
  rw[zlp x K3 2,zln x d.ln (pow_ne_zero 2 d.an),zlp x d.an 2,show So x d.lam=0 from d.lo x] at L7
  have K7:=congrArg (So x) ab
  rw[zlp x K2 2] at K7
  have L8:=congrArg (So x) ai
  rw[zlp x uvn 2] at L8
  have LI:=congrArg (So x) al
  rw[zlp x K9 2,zln x d.kn d.vn] at LI
  have L6:=congrArg (So x) ak
  rw[zlp x K4 2,zln x hn d.vn] at L6
  have Kj:=(zlq x (mul_ne_zero K9 K2) d.pn)
  rw[zln x K9 K2] at Kj
  rw[<-show hh=((gg*io)/d.P) from rfl] at Kj
  have L9:=(zlq x d.rn d.tn)
  rw[<-show ww=(d.R/d.T) from rfl] at L9
  have K5:=(zlq x (mul_ne_zero d.rn d.pn) d.vn)
  rw[zln x d.rn d.pn] at K5
  rw[<-show zz=((d.R*d.P)/d.V) from rfl] at K5
  have odd:=(zlq x (mul_ne_zero (mul_ne_zero K2 d.vn) d.pn) K4)
  rw[zln x (mul_ne_zero K2 d.vn) d.pn,zln x K2 d.vn] at odd
  rw[<-show dd=(((io*d.V)*d.P)/ss) from rfl] at odd
  have K6:=(zlq x (pow_ne_zero 2 d.pn) (mul_ne_zero K2 (pow_ne_zero 3 uvn)))
  rw[zln x K2 (pow_ne_zero 3 uvn),zlp x uvn 3,zlp x d.pn 2] at K6
  rw[<-show bb=((d.P^2)/(io*(uv^3))) from rfl] at K6
  have K8:=(zlq x (mul_ne_zero K3 (pow_ne_zero 4 d.pn)) (mul_ne_zero (mul_ne_zero K4 K2) d.vn))
  rw[zln x K3 (pow_ne_zero 4 d.pn),zlp x d.pn 4,zln x (mul_ne_zero K4 K2) d.vn,zln x K4 K2] at K8
  rw[<-show xx=((aa*(d.P^4))/((ss*io)*d.V)) from rfl] at K8
  have L5:=(zlq x (mul_ne_zero K3 d.vn) d.pn)
  rw[zln x K3 d.vn] at L5
  rw[<-show rr=((aa*d.V)/d.P) from rfl] at L5
  norm_num only[Nat.cast_ofNat,zero_add] at L7 K7 L8 LI L6 Kj L9 K5 odd K6 K8 L5
  have ov:=d.atV x
  have op:=d.atP x
  have ze:(So x d.R+So x d.P-So x d.V)%2=0:=by
   have e:=AqY x Ln zf
   change So x zz%2=0 at e
   exact OC e K5
  have ol:=AqY x Mc rf
  change So x rr%2=0 at ol
  have ev:=s.ev
  have ap:(So x d.a+So x d.P)%2=0:=OE ol L5 L7 ev
  have oy:=congrArg (So x) ys
  rw[zlp x yn] at oy
  have ye:=AqY x yn yf
  change So x yy%2=0 at ye
  have w4:(So x d.k+So x d.R-So x d.P)%4=0:=OE ye oy L9 op
  have AAO:=zlB (a:=So x d.a) (q:=So x d.Q) (o:=So x d.o) (k:=So x d.k) (p:=So x d.P) (v:=So x d.V) (r:=So x d.R) (i:=i) (l:=l) (j:=j) s.lo s.sub s.one s.hq s.hk s.hv s.B9M s.ha s.ho s.ek s.ev s.ht s.fj s.v0 s.reg cr (f.A6w.1) (f.Dn0.1) (f.Dn0.2.1) s.Cfr s.neg ap w4
  exact AAO)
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
theorem SKJ (D:Mt) (ad:d.a=KT (D.gj 2))
   (ON:∀x:L,YC d x (uem D x) (oM D x))
   (Kw:∀i,D.k i<=3)
   (BTi:∀x:L,uk3 D x=0\/uk3 D x=1/\
     4-3*oM D x<=So x d.k/\4-3*oM D x<=So x d.P/\
     4<=So x d.V+max 0 (-(So x d.a+2*So x d.R)))
   {b g:E} (bg:d.Q^2=d.lam*b+KT LY*d.o^2)
   (bn:b≠0) (gl:g^2=d.lam)
   (kd:Ou d.k=0) (vd:Ou d.V=0) (qd:Ou d.Q=0)
 {cost:ℤ} (wn:(d.R/d.T)^4+KT LY≠0) (wc:Mb ((d.R/d.T)^4+KT LY)<=cost):
   Bound (Mb d.a) (Mb d.o) (Mb d.k) (Mb d.u)
    (Mb d.R) (Mb d.T) (D.n0+D.n1) D.n1 (Mb b) (uby.Px (D.gj 2)).natDegree D.n3 cost:=by
 obtain ⟨y₀,Bv8⟩:∃y₀:E,Ou d.root=0→d.root*d.o=y₀^2:=by
  by_cases z:Ou d.root=0
  .obtain ⟨y₀,hy⟩:=(uh9 (d.root*d.o)).mp (by
    rw[ugO,z,d.od,zero_mul,mul_zero,add_zero])
   exact ⟨y₀,fun _=>hy⟩
  exact ⟨0,fun h=>False.elim (z h)⟩
 let s:=ui8 D∪(support (ext d.a)∪(support (ext d.P)∪(support (ext d.V)∪
   (support (ext d.R)∪(support (ext d.aux)∪(support (ext (Ou d.root))∪(((D.gj 2).map jK).roots.toFinset∪(uqV D∪support (ext (Ou y₀))))))))))
 have oi:=urE D s Finset.subset_union_left
 have ol:=umP D s
 rw[Nat.cast_add] at ol
 have sa:=ujZ _ d.an s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inl h))
 have sp:=ujZ _ d.pn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inl h)))
 have sv:=ujZ _ d.vn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inl h))))
 have dp:Mb d.P=Mb d.k+Mb d.T:=uc8 d.kn d.tn
 have dv:Mb d.V=Mb d.k+Mb d.u:=uc8 d.kn d.un
 unfold Bound
 dsimp only
 rw[<-dp,<-dv]
 by_cases h:Mb d.o+2*Mb d.R+Mb d.V<=2*Mb d.P
 .exact .inl h
 right
 obtain ⟨dn,hd⟩:=d.I6u (lt_of_not_ge h)
 have sj:=u8w D Kw s (by
  intro x hx
  simp only[s,Finset.mem_union]
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))))
 by_cases nn:d.num=0
 .right
  refine ⟨d.Jfh nn,?_,?_⟩
  .have cover:((D.gj 2).map jK).roots.toFinset ⊆ s:=by
    intro x hx
    simp only [s,Finset.mem_union]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
   have odd:(∑ x∈s,ord x (ext d.a)%2)=((uby.Px (D.gj 2)).natDegree:ℤ):=by
    rw[ad,unq jK (D.gj 2) D.ucc s cover,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw[ucj];omega
   have ch:=Finset.sum_le_sum (s:=s) (fun x _=>d.SfG x (ON x) dn nn gl _ (BTi x))
   simp only[So,Finset.sum_add_distrib,<-Finset.mul_sum,sp,odd,sj] at ch
   linarith only[ch,ol]
  have sr:=ujZ _ d.rn s
   (by intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inl hx)))))
  by_cases z:Ou d.root=0
  .left
   have ys:=Bv8 z
   have yn:y₀≠0:=fun e=>mul_ne_zero d.DE9 d.onz (by rw[ys,e,zero_pow (by decide)])
   by_cases zh:Ou y₀=0
   .left
    refine ⟨?_,d.APx D ad ON Kw BTi dn nn gl z yn ys zh⟩
    have ch:=Finset.sum_le_sum (s:=s) (fun x _=>(d.Sjx x (ON x) dn nn gl z yn ys).1 (AqY x yn zh))
    simp only[So,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,sp,sa,oi,sr,sv] at ch
    linarith only[ch,ol]
   right
   have sd:=ujZ _ zh s (by
    intro x hx
    simp only[s,Finset.mem_union]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hx)))))))))
   have ch:=Finset.sum_le_sum (s:=s) (fun x _=>((d.SLG x (ON x) dn nn gl _ (BTi x) z yn ys).trans
     (show So x y₀-So x y₀%2<=So x (Ou y₀) from by
       unfold So
       rw[<-uh8]
       apply ugV x (AQs yn)
       rw[uh8]
       exact AQs zh)))
   simp only[So,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,sp,sa,oi,sv,sd,sr,sj] at ch
   apply le_trans _ (d.SLJ bg bn dn nn gl ys zh)
   linarith only[ch,ol]
  right
  have sd:=ujZ _ z s
   (by intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hx)))))))
  have ch:=Finset.sum_le_sum (s:=s) (fun x _=>d.RtU x (ON x) dn nn gl z)
  simp only[So,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,sp,sa,oi,sv,sd,sr,sj] at ch
  apply le_trans _ (d.Rtc bg bn dn nn gl z)
  linarith only[ch,ol]
 left
 have hn:d.aux≠0:=fun e=>nn (by rw[d.cancel,e,zero_mul])
 have sh:=ujZ _ hn s
  (by intro x hx;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inl hx))))))
 have ch:=Finset.sum_le_sum (s:=s) (fun x _=>d.bound x (ON x) dn hn _ (BTi x))
 simp only[So,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,sa,oi,sv,sh,sj] at ch
 have top:=d.nup nn
 rw[d.cancel,uc8 hn dn,hd] at top
 rcases le_total (2*Mb d.a+6*Mb d.P) (2*Mb d.o+4*Mb d.V) with cmp|cmp
 .rw[max_eq_left cmp] at top
  left
  linarith only[ch,ol,top]
 rw[max_eq_right cmp] at top
 right
 refine ⟨?_,cmp,d.O18 D ad ON Kw BTi bg bn gl kd vd qd wn wc dn hn top⟩
 linarith only[ch,ol,top]
end Data
def HU2 (a o p v r l i j t:ℤ) (Lo:Prop):Prop:=
 let E2K:=2*a+4*p-2*r+4*v-4*i+28*l-16*j
 let MN:=o+2*r+v-2*p
 0<MN/\ o+2*v<a+3*p/\ E2K<2*r+2*a-t/\ E2K<MN/\ (2*(a+p)+5*v+28*l-4*i-20*j<MN \/¬ Lo)
set_option maxHeartbeats 4500000
open Data
set_option maxHeartbeats 6000000 in
private theorem N2 {i l p h a v k r o c j q e w:ℤ}
 (il:i<=l) (lo:l=0\/l=1) (jj:j=0\/j=1)
 (hp:-3*l<=p) (kv:v%2=0) (ev:o%2=0) (rp:(r+p)%2=0)
 (hh:2*h=2*c+o-2*p) (co:i-8*l+8*j<=c)
 (ov:0<=o) (hv:i+8*j<=2*v+8*l+a)
 (fv:4*j-4*l<=v+max 0 (-(a+2*r))) (kl:-2*l<=k)
 (rel:min (o+2*r) (q+2*(p-k))<=v-k)
 (key:min k (2*a+4*r)<=q+(v-k))
 (up:h-h%2<=e) (jw:2*w=2*c+2*p-v)
 (MG:w-w%2<=e+r+p \/2*p+(a+p-(a+p)%2)<=e+r+p):
 2*i-14*l+8*j-2*v<=e:=by
 rcases MG with j1|j1<;>rcases min_le_iff.mp rel with r1|r1<;>rcases min_le_iff.mp key with k1|k1<;>omega
private theorem M9 (x:L) {f:E} (hn:f≠0) (dn:Ou f≠0):
 So x f-So x f%2<=So x (Ou f):=by
 unfold So;rw[<-uh8];apply ugV x (AQs hn);rw[uh8];exact AQs dn
private theorem N4 (d:Data) (x:L) {g H J:E} (g0:So x g=0)
 (gn:g≠0) (jn:J≠0) (dn:Ou H≠0) (an:Ou (d.a*d.P)≠0)
 (ds:Ou H*(d.R*d.P)+g*d.P^2*Ou (d.a*d.P)=Ou J):
 let out:=So x (Ou H)+So x d.R+So x d.P
 So x J-So x J%2<=out \/2*So x d.P+(So x d.a+So x d.P-(So x d.a+So x d.P)%2)<=out:=by
 dsimp only
 let LR:=Ou H*(d.R*d.P)
 let LL:=g*d.P^2*Ou (d.a*d.P)
 have yn:LR≠0:=mul_ne_zero dn (mul_ne_zero d.rn d.pn)
 have xn:LL≠0:=mul_ne_zero (mul_ne_zero gn (pow_ne_zero _ d.pn)) an
 have yy:So x LR=So x (Ou H)+So x d.R+So x d.P:=by
  rw[show LR=Ou H*(d.R*d.P) from rfl,zln x dn (mul_ne_zero d.rn d.pn),zln x d.rn d.pn,add_assoc]
 have xx:So x LL=2*So x d.P+So x (Ou (d.a*d.P)):=by
  unfold LL
  rw[zln x (mul_ne_zero gn (pow_ne_zero _ d.pn)) an,zln x gn (pow_ne_zero _ d.pn),zlp x d.pn,g0]
  norm_num
 have ap:=M9 x (mul_ne_zero d.an d.pn) an
 rw[zln x d.an d.pn] at ap
 change LR+LL=Ou J at ds
 by_cases zj:Ou J=0
 .rw[zj] at ds
  have eq:LR=LL:=add_right_cancel (ds.trans (CharTwo.add_self_eq_zero LL).symm)
  rw[eq,xx] at yy
  right;linarith only[yy,ap]
 have rel:=zlw x zj yn xn ds.symm
 rcases min_le_iff.mp rel.2.1 with j0|j0
 .left;rw[<-yy];exact (M9 x jn zj).trans j0
 .right;linarith only[j0,ap,xx,yy]
private theorem Mx (d:Data) (x:L) {i l j:ℤ} (s:YC d x i l)
  (AFp:j=0 \/j=1/\ 4-3*l<=So x d.k/\ 4-3*l<=So x d.P/\
    4<=So x d.V+max 0 (-(So x d.a+2*So x d.R)))
  (high:2*max 0 (-(So x d.a+2*So x d.R))<=So x d.k+4)
  (fr:Ou (d.R*d.P)=0)
  (dn:d.den≠0) (hn:d.aux≠0)
  {C O H:E} (cn:C≠0) (on:O≠0) (wn:H≠0)
  (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
  {g F J:E} (gn:g≠0) (fn:F≠0) (jn:J≠0) (ff:F^2=d.V) (eqJ:J*F=C*d.P)
  (Lg:Ou H≠0) (an:Ou (d.a*d.P)≠0)
  (ds:Ou H*(d.R*d.P)+g*d.P^2*Ou (d.a*d.P)=Ou J) (g0:So x g=0):
  2*i-14*l+8*j-2*So x d.V<=So x (Ou H):=by
 have h:=d.bound x s dn hn _ AFp
 have j0:j=0\/j=1:=AFp.imp_right And.left
 have hp:4*j-3*l<=So x d.P:=by
  rcases AFp with z|⟨z,_,hp,_⟩
  .rw[z,mul_zero,zero_sub,<-neg_mul];exact s.ht
  rw[z,mul_one];exact hp
 have fv:4*j-4*l<=So x d.V+max 0 (-(So x d.a+2*So x d.R)):=by
  rcases AFp with z|⟨z,_,_,hv⟩
  .rw[z,mul_zero,zero_sub,<-neg_mul];exact s.v0
  have ll:=s.lo
  clear * - z hv ll
  omega
 have fj:=s.fj
 have ha:=s.ha
 have hv:i+8*j<=2*So x d.V+8*l+So x d.a:=by
  rcases AFp with z|⟨z,_,_,hc⟩
  .rw[z,mul_zero,add_zero];exact s.hv
  have sub:=s.sub
  have ll:=s.lo
  clear * - hc ll sub fj z
  omega
 have rp:=AqY x (mul_ne_zero d.rn d.pn) fr
 rw[map_mul,Tp x (AQs d.rn) (AQs d.pn)] at rp
 have hx:=congrArg (fun y:E=>ord x (ext y)) eq
 have hc:=congrArg (fun y:E=>ord x (ext y)) cc
 have he:=congrArg (fun y:E=>ord x (ext y)) oo
 rw[map_mul,map_mul,Tp x (AQs wn) (AQs d.pn),Tp x (AQs cn) (AQs on)] at hx
 rw[map_pow,map_mul,Vj x (AQs cn),Tp x (AQs d.vn) (AQs hn)] at hc
 rw[map_pow,Vj x (AQs on)] at he
 norm_num at he hc
 have facts:=C5u d x
 have jw:2*So x J=2*So x C+2*So x d.P-So x d.V:=by
  have jf:=congrArg (So x) eqJ
  rw[zln x jn fn,zln x cn d.pn] at jf
  have vf:=congrArg (So x) ff
  rw[zlp x fn] at vf
  norm_num only[Nat.cast_ofNat] at vf
  linarith only[jf,vf]
 have hh:2*So x H=2*So x C+So x d.o-2*So x d.P:=by
  unfold So;clear * - hx he;omega
 have co:i-8*l+8*j<=So x C:=by
  unfold So at h ⊢;clear * - hc h;omega
 exact N2 s.sub s.lo j0 s.ht s.ev (AqY x d.onz d.od) rp hh co s.ho hv fv s.hk
   facts.A6w.1 facts.Dn0.1 (M9 x wn Lg) jw (N4 d x g0 gn jn Lg an ds)
private theorem N7 (d:Data) (D:Mt) (ON:∀x:L,YC d x (uem D x) (oM D x))
   (Kw:∀i,D.k i<=3)
   (BTi:∀x:L,uk3 D x=0 \/uk3 D x=1/\
     4-3*oM D x<=So x d.k/\ 4-3*oM D x<=So x d.P/\
     4<=So x d.V+max 0 (-(So x d.a+2*So x d.R)))
   (high:∀x:L,2*max 0 (-(So x d.a+2*So x d.R))<=So x d.k+4)
   (fr:Ou (d.R*d.P)=0)
   (dn:d.den≠0) (hn:d.aux≠0)
   {C O H:E} (cn:C≠0) (on:O≠0) (wn:H≠0)
   (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
  {g F J:E} (gn:g≠0) (fn:F≠0) (jn:J≠0) (ff:F^2=d.V) (eqJ:J*F=C*d.P)
  (Lg:Ou H≠0) (an:Ou (d.a*d.P)≠0)
  (ds:Ou H*(d.R*d.P)+g*d.P^2*Ou (d.a*d.P)=Ou J) (g0:∀x:L,So x g=0):
  2*(D.n1:ℤ)-14*((D.n0+D.n1:ℕ):ℤ)+8*(D.n3:ℤ)-2*Mb d.V<=Mb (Ou H):=by
 let S:=ui8 D ∪ (support (ext d.V) ∪ (support (ext d.P) ∪
    (uqV D ∪ support (ext (Ou H)))))
 have oi:=urE D S Finset.subset_union_left
 have ol:=umP D S
 rw[Nat.cast_add] at ol
 have sv:=ujZ _ d.vn S (by intro x h;simp only[S,Finset.mem_union];exact .inr (.inl h))
 have sp:=ujZ _ d.pn S (by intro x h;simp only[S,Finset.mem_union];exact .inr (.inr (.inl h)))
 have sj:=u8w D Kw S (by intro x h;simp only[S,Finset.mem_union];exact .inr (.inr (.inr (.inl h))))
 have sh:=ujZ _ Lg S (by intro x h;simp only[S,Finset.mem_union];exact .inr (.inr (.inr (.inr h))))
 have row (x:L) (_:x∈S):
   2*uem D x-14*oM D x+8*uk3 D x-2*So x d.V<=So x (Ou H):=by
  exact Mx d x (ON x) (BTi x) (high x) fr dn hn cn on wn cc oo eq gn fn jn ff eqJ Lg an ds (g0 x)
 have sl:=Finset.sum_le_sum row
 simp only[So,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,sv,sp,sh,oi,sj] at sl
 clear * - sl ol
 omega
private theorem N1 (d:Data) (kd:Ou d.k=0)
   (qd:Ou d.Q=0) {g:E} (gl:g^2=d.lam):
   ∃ (F O C:E),F^2=d.V/\ O^2=d.o/\ C^2=d.V*d.aux/\
    C*O*d.R+g*d.a*d.P^3=C*d.P/F+d.o*d.V^2:=by
 obtain ⟨O,oo⟩:=(uh9 _).mp d.od
 have vd:Ou d.V=0:=by
  rw[Data.V,d.rel,ugO,kd,ufR,ugO,ugO d.Q,d.od,qd,uhJ,uhJ]
  ring
 obtain ⟨F,ff⟩:=(uh9 _).mp vd
 have fn:F≠0:=fun z=>d.vn (by rw[ff,z];ring)
 have ld:Ou d.lam=0:=by rw[<-gl,uhJ]
 have dd:Ou d.den=0:=by
  rw[Data.den,ufR,uhJ,ugO,ugO d.o,d.od,uhJ,vd]
  ring
 have ad:Ou (d.V*d.aux)=0:=by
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
 .exact h
 .rw[h];exact neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero _)
private theorem N0 (d:Data) {g:E} (gl:g^2=d.lam) (gn:g≠0):
    Mb g=0/\ Ou g=0:=by
 have h:=d.ld
 rw[<-gl,udA gn] at h
 norm_num at h
 refine ⟨by omega,?_⟩
 by_contra nz
 have hi:=ujh _ nz
 let S:=support (ext (Ou g))
 have q:=ujZ _ nz S (by exact le_refl _)
 have row (x:L) (_:x∈S):0<=ord x (ext (Ou g)):=by
  have gg:=d.lo x
  rw[<-gl,map_pow,Vj x (AQs gn)] at gg
  norm_num at gg
  have up:=ugV x (AQs gn) (by rw[uh8];exact AQs nz)
  rw[uh8] at up
  omega
 have sl:=Finset.sum_le_sum row
 rw[Finset.sum_const_zero,q] at sl
 omega
theorem Op2 (d:Data) (D:Mt) (ON:∀x:L,YC d x (uem D x) (oM D x))
   (Kw:∀i,D.k i<=3)
   (BTi:∀x:L,uk3 D x=0 \/uk3 D x=1/\
     4-3*oM D x<=So x d.k/\ 4-3*oM D x<=So x d.P/\
     4<=So x d.V+max 0 (-(So x d.a+2*So x d.R)))
   (high:∀x:L,2*max 0 (-(So x d.a+2*So x d.R))<=So x d.k+4)
   (kd:Ou d.k=0) (qd:Ou d.Q=0)
   (fl:Ou (d.R*d.T)=0)
   {g:E} (gl:g^2=d.lam) (t:ℤ)
   {Lo:Prop}
   (P5:∀ {C O H:E},d.den≠0 ->d.aux≠0 ->C≠0 ->O≠0 ->H≠0 ->
     C^2=d.V*d.aux ->O^2=d.o ->H*d.P=C*O ->Ou H=0 ->
     2*Mb C<=2*Mb d.a+6*Mb d.P-Mb d.o-2*Mb d.R ->Lo)
   (gt:HU2 (Mb d.a) (Mb d.o) (Mb d.P)
     (Mb d.V) (Mb d.R) (D.n0+D.n1) D.n1 D.n3 t Lo)
   (up:∀h:Ou (d.a*d.P)≠0,2*Mb (Ou (d.a*d.P))+2*Mb d.R<=2*Mb d.P+t)
   (lo:∀h:Ou (d.a*d.P)≠0, -5*Mb d.V-28*((D.n0+D.n1:ℕ):ℤ)+4*(D.n1:ℤ)+20*(D.n3:ℤ)<=2*Mb (Ou (d.a*d.P))):
   Ou (d.a*d.P)=0:=by
 by_contra an
 unfold HU2 at gt
 dsimp only at gt
 obtain ⟨g1,g2,g3,g4,g5⟩:=gt
 have gn:g≠0:=fun z=>d.ln (by rw[<-gl,z];ring)
 obtain ⟨dg,gd⟩:=N0 d gl gn
 obtain ⟨dn,hd⟩:=d.I6u (by omega)
 have nn:d.num≠0:=by intro z;have a:=d.Jfh z;omega
 have hn:d.aux≠0:=fun e=>nn (by rw[d.cancel,e,zero_mul])
 obtain ⟨F,O,C,ff,oo,cc,h⟩:=N1 d kd qd gl
 have fn:F≠0:=fun e=>d.vn (by rw[<-ff,e];ring)
 have on:O≠0:=fun e=>d.onz (by rw[<-oo,e];ring)
 have cn:C≠0:=fun e=>mul_ne_zero d.vn hn (by rw[<-cc,e];ring)
 let H:=C*O/d.P
 have wn:H≠0:=div_ne_zero (mul_ne_zero cn on) d.pn
 have eq:H*d.P=C*O:=div_mul_cancel₀ _ d.pn
 have fr:Ou (d.R*d.P)=0:=by
  rw[Data.P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kd,fl]
  ring
 have al:=lo an
 rw[Nat.cast_add] at al
 have co:=congrArg Mb oo
 have cf:=congrArg Mb ff
 have MM:=congrArg Mb cc
 rw[udA on] at co
 rw[udA fn] at cf
 rw[udA cn,uc8 d.vn hn] at MM
 norm_num only[Nat.cast_ofNat] at co cf MM
 have n:=d.nup nn
 rw[d.cancel,uc8 hn dn,hd] at n
 have nc:2*Mb C<=2*Mb d.a+6*Mb d.P-Mb d.o-2*Mb d.R:=by
  clear * - MM g2 n
  omega
 let J:=C*d.P/F
 have jn:J≠0:=div_ne_zero (mul_ne_zero cn d.pn) fn
 have jd:Mb J=Mb C+Mb d.P-Mb F:=by
  unfold J;rw[ufz (mul_ne_zero cn d.pn) fn,uc8 cn d.pn]
 let B:=C*O*d.R
 have ds:Ou B+g*d.P^2*Ou (d.a*d.P)=Ou J:=by
  have hs:=congrArg Ou h
  rw[ufR,show g*d.a*d.P^3=g*d.P^2*(d.a*d.P) by ring,ugO (g*d.P^2),ugO g,gd,uhJ,
     ufR,ugO d.o,d.od,uhJ] at hs
  simpa only[zero_mul,mul_zero,add_zero,zero_add,B,J] using hs
 let Age:=g*d.P^2*Ou (d.a*d.P)
 have xn:Age≠0:=mul_ne_zero (mul_ne_zero gn (pow_ne_zero _ d.pn)) an
 have xd:Mb Age=2*Mb d.P+Mb (Ou (d.a*d.P)):=by
  unfold Age
  rw[uc8 (mul_ne_zero gn (pow_ne_zero _ d.pn)) an,uc8 gn (pow_ne_zero _ d.pn),udA d.pn,dg]
  norm_num
 have bn:Ou B≠0:=by
  intro z
  rcases g5 with g5|nz
  .rw[z,zero_add] at ds
   have m:=ujh J (by rw[<-ds];exact xn)
   change Age=Ou J at ds
   rw[<-ds] at m
   clear * - m al xd nc cf jd g5
   omega
  apply nz
  refine P5 dn hn cn on wn cc oo eq ?_ nc
  have y:H*(d.R*d.P)=B:=by
   rw[mul_left_comm,eq]
   unfold B;ring
  rw[<-y,ugO,fr,mul_zero,add_zero] at z
  exact (mul_eq_zero.mp z).resolve_right (mul_ne_zero d.rn d.pn)
 have hi:Mb (Ou B)<=max (Mb Age) (Mb J):=by
  change Ou B+Age=Ou J at ds
  by_cases q:Ou J=0
  .rw[q] at ds
   have u:Ou B=Age:=add_right_cancel (ds.trans (CharTwo.add_self_eq_zero Age).symm)
   rw[u];exact le_max_left _ _
  have u:Age+Ou J=Ou B:=by
   rw[<-ds,add_comm Age,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have w:=ukm (show Age+Ou J≠0 by rw[u];exact bn)
  rw[u] at w
  have z:=ujh J q
  clear * - z w
  omega
 have hs:Ou H*(d.R*d.P)=Ou B:=by
  have y:H*(d.R*d.P)=B:=by
   rw[mul_left_comm,eq]
   unfold B;ring
  rw[<-y,ugO,fr]
  ring
 have nz:Ou H≠0:=fun z=>bn (by rw[<-hs,z,zero_mul])
 have deg:=congrArg Mb hs
 rw[uc8 nz (mul_ne_zero d.rn d.pn),uc8 d.rn d.pn] at deg
 have eqJ:J*F=C*d.P:=div_mul_cancel₀ _ fn
 have g0 (x:L):So x g=0:=by
  have h:=d.lo x
  rw[<-gl,map_pow,Vj x (AQs gn)] at h
  unfold So;omega
 rw[<-hs] at ds
 have wl:=N7 d D ON Kw BTi high fr dn hn cn on wn cc oo eq gn fn jn ff eqJ nz an ds g0
 rw[Nat.cast_add] at wl
 have top:=up an
 clear * - deg wl top hi nc cf jd xd g3 g4
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
