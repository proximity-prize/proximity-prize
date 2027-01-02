import ProximityPrize.SubmissionBinaryLower.FlatPivot70
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
open Hv
open Polynomial ubl lY Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
attribute [local irreducible] jF
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private lemma hT6 (x y z:E) (a:x+y+z≠0):
 jO (x+y+z)≤max (max (jO x) (jO y)) (jO z):=by
 by_cases c:x+y=0
 ·rw[c,zero_add];exact le_max_right _ _
 exact(ukm a).trans (max_le_max (ukm c) le_rfl)

namespace Data
variable (d:Data)
lemma lvm {b g:E} (s:d.Q^2=d.lam*b+ji jF*d.o^2)
   (k:b≠0) (u:d.den≠0) (x:d.num=0) (p:g^2=d.lam)
   (z:rationalDerivative d.root≠0):
  4*jO (rationalDerivative d.root) ≤
   max (max (jO b+2*jO d.o) (7+4*jO d.o))
    (2*(jO d.a+jO d.V-jO d.P)):=by
 obtain⟨f,c,v,w,_,t⟩:=dgL
 have ln:ji f≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at v;omega)
 let m:=ji c
 let h:=d.root+m^2*d.o
 have j:rationalDerivative h=rationalDerivative d.root:=by
  unfold h
  rw[ufR,TA,uhJ,d.od,zero_mul,mul_zero,zero_add,add_zero]
 have r:h≠0:=fun e=>z (by rw[←j,e,umm])
 have n:h^4=d.lam*b*d.o^2+ji f*d.o^4+d.lam*d.a^2*d.V^2/d.P^2:=by
  have y:d.root^2=d.Q*d.o+g*d.a*d.V/d.P:=(d.spec u x p).2
  unfold h
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,y,add_pow_char _ _ 2,
    add_pow_char _ _ 2,div_pow,mul_pow,mul_pow,mul_pow,p,s,t,map_add,map_pow]
  unfold m
  linear_combination ((ji c)^8*d.o^4)*CharTwo.two_eq_zero (R:=E)
 have q:=hT6 _ _ _ (n ▸ pow_ne_zero 4 r)
 rw[←n,El r,EU (mul_ne_zero d.ln k) (pow_ne_zero _ d.onz),
    EU d.ln k,El d.onz,EU ln (pow_ne_zero _ d.onz),
    El d.onz,spatialDegree_algebraMap,
    ufz (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    EU (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn),
    EU d.ln (pow_ne_zero _ d.an),El d.an,El d.vn,
    El d.pn,d.ld] at q
 have l:=ujh h (by rwa[j])
 rw[j] at l
 clear*-l q w
 omega

lemma lW1 {b g:E} (y:d.Q^2=d.lam*b+ji jF*d.o^2)
   (p:b≠0) (A:d.den≠0) (C:d.num=0) (t:g^2=d.lam)
   {c:E} (H:d.root*d.o=c^2) (z:rationalDerivative c≠0):
  8*jO (rationalDerivative c)-4*jO d.o ≤
   max (max (jO b+2*jO d.o) (15+4*jO d.o))
    (2*(jO d.a+jO d.V-jO d.P)):=by
 obtain⟨j,f,B,v,_,r⟩:=usP 4 (by decide)
 change j.natDegree<16 at v
 change jF=j+f^16 at r
 have ln:ji j≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at B;omega)
 let m:=(ji f)^2
 let h:=d.root+m^2*d.o
 let U:=c+m*d.o
 have k:rationalDerivative U=rationalDerivative c:=by
  unfold U m
  rw[ufR,TA,uhJ,d.od,zero_mul,mul_zero,zero_add,add_zero]
 have w:U≠0:=fun e=>z (by rw[←k,e,umm])
 have x:h*d.o=U^2:=by
  unfold h U
  rw[add_pow_char _ _ 2,add_mul,H,mul_pow]
  ring
 have l:h≠0:=fun e=>pow_ne_zero 2 w (by rw[←x,e,zero_mul])
 have n:=congrArg jO x
 rw[EU l d.onz,El w] at n
 norm_num at n
 have s:h^4=d.lam*b*d.o^2+ji j*d.o^4+d.lam*d.a^2*d.V^2/d.P^2:=by
  have D:d.root^2=d.Q*d.o+g*d.a*d.V/d.P:=(d.spec A C t).2
  unfold h
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,D,add_pow_char _ _ 2,
    add_pow_char _ _ 2,div_pow,mul_pow,mul_pow,mul_pow,t,y,r,map_add,map_pow]
  unfold m
  linear_combination ((ji f)^16*d.o^4)*CharTwo.two_eq_zero (R:=E)
 have u:=hT6 _ _ _ (s ▸ pow_ne_zero 4 l)
 rw[←s,El l,EU (mul_ne_zero d.ln p) (pow_ne_zero _ d.onz),
    EU d.ln p,El d.onz,EU ln (pow_ne_zero _ d.onz),
    El d.onz,spatialDegree_algebraMap,
    ufz (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn)) (pow_ne_zero _ d.pn),
    EU (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.vn),
    EU d.ln (pow_ne_zero _ d.an),El d.an,El d.vn,
    El d.pn,d.ld] at u
 have q:=ujh U (by rwa[k])
 rw[k] at q
 clear*-q u v n
 omega

lemma hxK (b:d.num=0):
   2*jO d.o+4*jO d.V=2*jO d.a+6*jO d.P:=by
 unfold num at b
 have e:=eq_neg_of_add_eq_zero_left b
 have z:=congrArg jO e
 dsimp only[jO] at z
 rw[map_neg,RatFunc.intDegree_neg] at z
 change jO (d.o^2*d.V^4)=jO (d.lam*d.a^2*d.P^6) at z
 rw[EU (pow_ne_zero _ d.onz) (pow_ne_zero _ d.vn),El d.onz,
  El d.vn,EU (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn),
  EU d.ln (pow_ne_zero _ d.an),El d.an,El d.pn,d.ld] at z
 norm_num at z;exact z

lemma nup (b:d.num≠0):
   jO d.num≤max (2*jO d.o+4*jO d.V)
     (2*jO d.a+6*jO d.P):=by
 unfold num at b
 have z:=ukm b
 rw[EU (pow_ne_zero _ d.onz) (pow_ne_zero _ d.vn),El d.onz,
  El d.vn,EU (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn),
  EU d.ln (pow_ne_zero _ d.an),El d.an,El d.pn,d.ld] at z
 norm_num only[Nat.cast_ofNat,zero_add] at z
 exact z

lemma gN1 (h:2*jO d.P<jO d.o+2*jO d.R+jO d.V):
   d.den≠0/\jO d.den=jO d.o+2*jO d.R+jO d.V:=by
 have a:jO (d.o*d.R^2*d.V)=jO d.o+2*jO d.R+jO d.V:=by
  rw[EU (mul_ne_zero d.onz (pow_ne_zero _ d.rn)) d.vn,
    EU d.onz (pow_ne_zero _ d.rn),El d.rn]
  norm_num
 rw[←a] at h ⊢
 exact usV (pow_ne_zero _ d.pn) (mul_ne_zero (mul_ne_zero d.onz (pow_ne_zero _ d.rn)) d.vn)
   (by rw[El d.pn];norm_num;exact h)
end Data

namespace Data
variable (d:Data)
private lemma mj6 {a o p v r i l j w y:ℤ} (A:l=0\/l=1)
  (k:i≤l) (u:0≤a) (x:0≤o) (z:-3*l≤p) (n:o%2=0)
  (q:o+2*v=a+3*p) (OT:j=0\/j=1/\4-3*l≤p)
  (h:w=2*a+3*r+p-v) (m:0≤2*w\/a+v-p≤2*w)
  (c:w%2=0) (dy:2*y=w+o):
  a+p-v+r-l+j≤y-y%2:=by
 have e:0≤y:=by rcases m with g|g <;> omega
 have f:0≤p+3*l-3*j:=by rcases OT with rfl|⟨rfl,_⟩ <;> omega
 have s:2*(y+p)=3*(a+r+2*p-v):=by omega
 have t:3*(y%2)≤y+p+3*l-3*j:=by
  have b:y%2=0\/y%2=1:=by omega
  have d:y+p+3*l-3*j=3*(y+p-(a+r+2*p-v)+l-j):=by omega
  clear*-e f b d
  omega
 omega
private lemma mil {a o p v r i l w:ℤ}
  (c:i≤l) (j:0≤a) (d:o%2=0) (f:v%2=0)
  (e:o+2*v=a+3*p) (h:w=2*a+3*r+p-v)
  (g:2*max 0 (-(a+2*r))≤a-a%2+2*l)
  (n:l=0\/l=1):
  a+p+2*r-v≤w-w%2:=by
 have b:w%2=(a+r)%2:=by omega
 have k:0≤a+r:=by omega
 have m:w%2≤a+r:=by rw[b];omega
 omega
lemma ei1 (x:L) {i l:ℤ} (s:Site d x i l)
   (y:d.den≠0) (C:d.num=0) {g:E} (q:g^2=d.lam):
  jT x d.o+2*jT x d.V=jT x d.a+3*jT x d.P ∧
  jT x d.root=2*jT x d.a+3*jT x d.R+jT x d.P-jT x d.V ∧
  (0≤2*jT x d.root\/jT x d.a+jT x d.V-jT x d.P≤2*jT x d.root):=by
 obtain⟨r,z⟩:=d.spec y C q
 have B:g≠0:=fun e=>d.ln (by rw[←q,e];simp)
 have j:=abo B;have c:=abo d.an;have m:=abo d.vn;have k:=abo d.pn
 have w:=abo d.onz;have p:=abo d.rn;have n:=abo d.ln
 have v:ord x (ext g)=0:=by
  have A:=d.lo x
  rw[←q,map_pow,tI x j] at A;omega
 have f:=congrArg (fun u=>ord x (ext u)) r
 rw[map_mul,map_pow,map_mul,map_mul,map_pow,sC x w (pow_ne_zero _ m),tI x m,
  sC x (mul_ne_zero j c) (pow_ne_zero _ k),sC x j c,tI x k,v] at f
 norm_num at f
 have t:=oa x (pow_ne_zero 2 (abo d.blI)) (a:=ext d.Q*ext d.o)
    (b:=ext g*ext d.a*ext d.V/ext d.P)
    (by rw[←map_pow];unfold root;rw[z,map_add,map_mul,map_div₀,map_mul,map_mul])
 rw[tI x (abo d.blI),sC x (abo d.qn) w,
     Xq x (mul_ne_zero (mul_ne_zero j c) m) k,
     sC x (mul_ne_zero j c) m,sC x j c,v] at t
 have h:jT x d.root=2*jT x d.a+3*jT x d.R+jT x d.P-jT x d.V:=by
  unfold jT root
  rw[map_div₀,map_mul,map_mul,map_mul,map_pow,map_pow,
     Xq x (mul_ne_zero (mul_ne_zero (mul_ne_zero n (pow_ne_zero _ c)) (pow_ne_zero _ p)) k) m,
     sC x (mul_ne_zero (mul_ne_zero n (pow_ne_zero _ c)) (pow_ne_zero _ p)) k,
     sC x (mul_ne_zero n (pow_ne_zero _ c)) (pow_ne_zero _ p),
     sC x n (pow_ne_zero _ c),tI x c,tI x p,d.lo]
  norm_num
 have hq:=s.hq
 have ho:=s.ho
 refine⟨f,h,?_⟩
 clear*-t hq ho
 unfold jT at *
 norm_num at t
 omega
lemma mga (x:L) {i l:ℤ} (s:Site d x i l)
   (b:d.den≠0) (m:d.num=0) {g:E} (f:g^2=d.lam)
   (j:ℤ) (OT:j=0\/j=1/\4-3*l≤jT x d.k/\4-3*l≤jT x d.P ∧
    4≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R))):
  jT x d.a%2+4*j≤jT x d.P+4*l:=by
 have c:jT x d.o%2=0:=adL x d.onz d.od
 have e:=(d.ei1 x s b m f).1
 have lo:=s.lo
 have h:=s.ht
 clear*-lo h c e OT
 rcases OT with rfl|⟨rfl,_,_,_⟩ <;> omega
lemma lWY (x:L) {i l:ℤ} (s:Site d x i l)
   (e:d.den≠0) (p:d.num=0) {g:E} (n:g^2=d.lam)
   (j:ℤ) (OT:j=0\/j=1/\4-3*l≤jT x d.k/\4-3*l≤jT x d.P ∧
    4≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)))
   (z:rationalDerivative d.root=0) {b:E} (yn:b≠0) (t:d.root*d.o=b^2):
  jT x d.a+jT x d.P-jT x d.V+jT x d.R-l+j≤jT x b-jT x b%2:=by
 obtain⟨m,h,r⟩:=d.ei1 x s e p n
 have q:=abo d.onz
 have f:2*jT x b=jT x d.root+jT x d.o:=by
  unfold jT
  rw[←sC x (abo d.blI) q,←map_mul,t,map_pow,tI x (abo yn)]
  norm_num
 exact mj6 s.lo s.sub s.ha s.ho s.ht (adL x d.onz d.od) m
  (OT.imp_right fun c=>⟨c.1,c.2.2.1⟩) h r (adL x d.blI z) f
lemma lvd (x:L) {i l:ℤ} (s:Site d x i l)
   (b:d.den≠0) (f:d.num=0) {g:E} (e:g^2=d.lam)
   (z:rationalDerivative d.root≠0):
  jT x d.a+jT x d.P+2*jT x d.R-jT x d.V≤jT x (rationalDerivative d.root):=by
 obtain⟨c,h,_⟩:=d.ei1 x s b f e
 apply le_trans (mil s.sub s.ha (adL x d.onz d.od) s.ev c h s.fj s.lo)
 unfold jT
 rw[←uh8]
 apply ugV x (abo d.blI)
 rw[uh8]
 exact abo z
end Data
namespace Data
lemma Gf (x:L) {a b:E} (c:a≠0) (d:b≠0):jT x (a*b)=jT x a+jT x b:=by
 unfold jT;rw[map_mul,sC x (abo c) (abo d)]
lemma zlq (x:L) {a b:E} (c:a≠0) (d:b≠0):jT x (a/b)=jT x a-jT x b:=by
 unfold jT;rw[map_div₀,Xq x (abo c) (abo d)]
lemma Mv (x:L) {a:E} (b:a≠0) (n:ℕ):jT x (a^n)=n*jT x a:=by
 unfold jT;rw[map_pow,tI x (abo b)]
lemma zlK (x:L) {a b c:E} (d:c≠0) (e:c=a+b):
 min (jT x a) (jT x b)≤jT x c:=by
 apply oa x (abo d)
 rw[e,map_add]
lemma zlw (x:L) {a b c:E} (g:c≠0) (d:a≠0) (f:b≠0) (e:c=a+b):
 min (jT x a) (jT x b)≤jT x c/\min (jT x c) (jT x b)≤jT x a∧
 min (jT x c) (jT x a)≤jT x b:=by
 refine⟨zlK x g e,zlK x d ?_,zlK x f ?_⟩
 ·rw[e,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 ·rw[e,add_comm a,add_assoc,CharTwo.add_self_eq_zero,add_zero]
lemma zls (x:L) {a:E} (b:a≠0) (c:rationalDerivative a≠0):
 jT x a-jT x a%2≤jT x (rationalDerivative a):=by
 unfold jT;rw[←uh8];apply ugV x (abo b);rw[uh8];exact abo c
lemma zlx {a k p v r l j:ℤ}
 (b:v%2=0)
 (d:-3*l≤p)
 (c:2*max 0 (-(a+2*r))≤a-a%2+2*l)
 (OT:j=0\/j=1/\4-3*l≤k/\4-3*l≤p/\4≤v+max 0 (-(a+2*r)))
 :
  0≤a+v+4*l-4*j-a%2+(r+p-v-(r+p-v)%2):=by
 omega
lemma zly {a q o k p v r i l j h e:ℤ}
 (H:l=0\/l=1)
 (n:i≤l)
 (s:v%2=0)
 (u:i=0\/i=1)
 (T:k%2=0)
 (f:o%2=0)
 (U:-2*l≤k)
 (N:2*max 0 (-(a+2*r))≤a-a%2+2*l)
 (V:0≤q)
 (A:h%2=0)
 (ze:(r+p-v)%2=0)
 (z:0≤a)
 (D:0≤o)
 (b:a≤2*o+2)
 (P:-3*l≤p)
 (B:i≤2*v+8*l+a)
 (W:-4*l≤v+max 0 (-(a+2*r)))
 (OT:j=0\/j=1/\4-3*l≤k/\4-3*l≤p/\4≤v+max 0 (-(a+2*r)))
 (m:min (o+2*r) (q+2*(p-k))≤v-k)
 (J:min (v-k) (q+2*(p-k))≤o+2*r)
 (R:min (v-k) (o+2*r)≤q+2*(p-k))
 (c:min (k) (2*a+4*r)≤q+(v-k))
 (Q:min (q+(v-k)) (2*a+4*r)≤k)
 (w:min (q+(v-k)) (k)≤2*a+4*r)
 (am:min (2*p) (o+2*r+v)≤e)
 (y:min (e) (o+2*r+v)≤2*p)
 (ak:min (k+2*o+2*v) (2*a+2*p+e)≤h)
 (x:min (h) (k+2*o+2*v)≤2*a+2*p+e)
 (d:a-a%2≤2*q)
 :
  let M:=o/2+v+p-(h+v)/2
  let S:=2*p-o/2-3*(v/2)
  let F:=a-(h+v+o)/2+4*p-v
  0≤ -a+o-2*p+3*v-4*i+20*l-16*j+h+a%2+2*(max (M-M%2) (min (S-S%2) (F-F%2))-M):=by
 have C:k+2*o+2*v≤h\/2*a+4*p≤h\/2*a+2*p+o+2*r+v≤h:=by clear*-ak am;omega
 have jn:0≤j:=by clear*-OT;omega
 suffices (a/2)%2≤ -(a/2)+o/2-p+v-2*i+10*l+v/2-8*j+h/2∨
    ((a/2)%2≤ -(a/2)-o/2-v-2*i+10*l+v/2-8*j+2*(h/2)∧
     (a/2)%2≤a-a/2-o/2-v-2*i+10*l+v/2-8*j+2*p+h/2) by
  clear*-this s f A jn
  dsimp only
  omega
 rcases C with g|g|g <;> rcases OT with t|t
 ·clear*-g t s H n f A D b P B W d J m w Q u T U N V z ze
  lia
 ·clear*-g t s n u A z D b B  d w
  lia
 ·clear*-g t s H n z D P B
  lia
 ·clear*-g t s n z B  d R J w
  lia
 ·clear*-g t s H n f A D b P B W d J m w Q u T U N V z ze R c
  rcases H with O|O <;> lia (liaSteps:= 60000)
 ·clear*-g t s n N A b  d m w c
  lia
lemma zlz {a q o k p v r i l j h:ℤ}
 (J:l=0\/l=1)
 (t:i≤l)
 (x:v%2=0)
 (s:i=0\/i=1)
 (w:k%2=0)
 (C:0≤q)
 (B:0≤o)
 (z:0≤a)
 (e:a≤2*o+2)
 (A:-2*l≤k)
 (D:-3*l≤p)
 (H:i≤2*v+8*l+a)
 (y:2*max 0 (-(a+2*r))≤a-a%2+2*l)
 (M:-4*l≤v+max 0 (-(a+2*r)))
 (OT:j=0\/j=1/\4-3*l≤k/\4-3*l≤p/\4≤v+max 0 (-(a+2*r)))
 (f:o%2=0)
 (g:min (o+2*r) (q+2*(p-k))≤v-k)
 (m:min (v-k) (o+2*r)≤q+2*(p-k))
 (b:min (k) (2*a+4*r)≤q+(v-k))
 (c:min (q+(v-k)) (2*a+4*r)≤k)
 (d:min (q+(v-k)) (k)≤2*a+4*r)
 (n:a-a%2≤2*q)
 (ze:(r+p-v)%2=0)
 (u:(o/2+v+p-(h+v)/2)%2=0)
 :
  0≤a+2*v-4*i+10*l-8*j+a%2-2*((a+(h+v+o)/2)%2):=by
 lia
lemma zlA {a q o k p v r i l j:ℤ}
 (c:i=0\/i=1)
 (d:i≤l)
 (A:l=0\/l=1)
 (h:k%2=0)
 (t:-2*l≤k)
 (B:-4*l≤v+max 0 (-(a+2*r)))
 (b:a≤2*o+2)
 (s:0≤a)
 (w:0≤q)
 (u:0≤o)
 (m:v%2=0)
 (x:-3*l≤p)
 (y:i≤2*v+8*l+a)
 (n:2*max 0 (-(a+2*r))≤a-a%2+2*l)
 (OT:j=0\/j=1/\4-3*l≤k/\4-3*l≤p/\4≤v+max 0 (-(a+2*r)))
 (g:min (v-k) (o+2*r)≤q+2*(p-k))
 (e:min (q+(v-k)) (2*a+4*r)≤k)
 (f:min (q+(v-k)) (k)≤2*a+4*r)
 (ze:(r+p-v)%2=0)
 (z:(k-2*p)%4=0)
 :
  0≤a+p+r-i+5*l-2*j-a%2-2*((k+r-p)/2%2):=by
 lia
lemma zlB {a q o k p v r i l j:ℤ}
 (D:l=0\/l=1)
 (g:i≤l)
 (e:i=0\/i=1)
 (A:0≤q)
 (y:-2*l≤k)
 (C:i≤2*v+8*l+a)
 (b:a≤2*o+2)
 (x:0≤a)
 (z:0≤o)
 (t:k%2=0)
 (u:v%2=0)
 (B:-3*l≤p)
 (w:2*max 0 (-(a+2*r))≤a-a%2+2*l)
 (H:-4*l≤v+max 0 (-(a+2*r)))
 (f:i=1->a=1->v= -4->0≤r)
 (OT:j=0\/j=1/\4-3*l≤k/\4-3*l≤p/\4≤v+max 0 (-(a+2*r)))
 (n:min (o+2*r) (q+2*(p-k))≤v-k)
 (m:min (k) (2*a+4*r)≤q+(v-k))
 (h:min (q+(v-k)) (2*a+4*r)≤k)
 (c:a-a%2≤2*q)
 (d:i=1->a+2*r< -1->a+2*r-2≤v)
 (s:(a+p)%2=0)
 (J:(k+r-p)%4=0)
 :
  0≤17*a+19*v+10*r-38*i+100*l-76*j-31*(a%2):=by
 lia
lemma zlC {a q o k p v r i l j:ℤ}
 (w:l=0\/l=1)
 (A:i≤l)
 (C:v%2=0)
 (x:i=0\/i=1)
 (M:0≤o)
 (J:-2*l≤k)
 (D:2*max 0 (-(a+2*r))≤a-a%2+2*l)
 (Q:-4*l≤v+max 0 (-(a+2*r)))
 (P:i≤2*v+8*l+a)
 (H:0≤a)
 (N:0≤q)
 (f:a≤2*o+2)
 (B:k%2=0)
 (O:-3*l≤p)
 (z:i=1->a=1->v= -4->0≤r)
 (OT:j=0\/j=1/\4-3*l≤k/\4-3*l≤p/\4≤v+max 0 (-(a+2*r)))
 (c:o%2=0)
 (h:min (v-k) (q+2*(p-k))≤o+2*r)
 (m:min (v-k) (o+2*r)≤q+2*(p-k))
 (e:min (q+(v-k)) (k)≤2*a+4*r)
 (b:o+2*v=a+3*p)
 (d:(2*a+3*r+p-v)%2=0)
 (s:((2*a+3*r+p-v+o)/2)%2=0)
 :
  0≤a+o+p+2*r-8*i+8*l-8*j-4*(a%2):=by
 have y:(a+r-v)%4=0:=by
  have t:(3*(a+r-v))%4=0:=by clear*-b d s c;omega
  clear*-t
  have u:3*(a+r-v)=4*(3*(a+r-v)/4):=by omega
  have g:a+r-v=4*(a+r-v)-3*(a+r-v):=by omega
  rw[g,u];omega
 have n:a%2=p%2:=by clear*-b c;omega
 suffices 0≤a+r-v+2*(p-p%2)-4*(i-l+j) by clear*-this n b;omega
 clear s d n
 rcases w with rfl|rfl <;> lia
structure ibY (d:Data) (x:L):Prop where
 uord:min (jT x d.o+2*jT x d.R) (jT x d.Q+2*(jT x d.P-jT x d.k))≤jT x d.V-jT x d.k/\min (jT x d.V-jT x d.k) (jT x d.Q+2*(jT x d.P-jT x d.k))≤jT x d.o+2*jT x d.R/\min (jT x d.V-jT x d.k) (jT x d.o+2*jT x d.R)≤jT x d.Q+2*(jT x d.P-jT x d.k)
 keyord:min (jT x d.k) (2*jT x d.a+4*jT x d.R)≤jT x d.Q+(jT x d.V-jT x d.k)/\min (jT x d.Q+(jT x d.V-jT x d.k)) (2*jT x d.a+4*jT x d.R)≤jT x d.k/\min (jT x d.Q+(jT x d.V-jT x d.k)) (jT x d.k)≤2*jT x d.a+4*jT x d.R
lemma aG9 (d:Data) (x:L):ibY d x:=by
 have u:=zlw x d.un (mul_ne_zero d.onz (pow_ne_zero 2 d.rn)) (mul_ne_zero d.qn (pow_ne_zero 2 d.tn)) d.rel
 rw[Gf x d.onz (pow_ne_zero _ d.rn),Gf x d.qn (pow_ne_zero _ d.tn),Mv x d.rn,Mv x d.tn] at u
 have e:=zlw x (mul_ne_zero d.qn d.un) d.kn (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero 2 d.an)) (pow_ne_zero 4 d.rn)) d.key
 rw[Gf x d.qn d.un,Gf x (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.rn),Gf x d.ln (pow_ne_zero _ d.an),Mv x d.an,Mv x d.rn,show jT x d.lam=0 from d.lo x] at e
 norm_num only[Nat.cast_ofNat,zero_add] at u e
 constructor <;>rw[d.atV] <;>try rw[d.atP]
 ·clear*-u;omega
 ·clear*-e;omega
structure iQh (d:Data) (x:L):Prop where
 denord:min (2*jT x d.P) (jT x d.o+2*jT x d.R+jT x d.V)≤jT x d.den/\min (jT x d.den) (jT x d.o+2*jT x d.R+jT x d.V)≤2*jT x d.P/\min (jT x d.den) (2*jT x d.P)≤jT x d.o+2*jT x d.R+jT x d.V
 auxord:min (jT x d.k+2*jT x d.o+2*jT x d.V) (2*jT x d.a+2*jT x d.P+jT x d.den)≤jT x d.aux/\min (jT x d.aux) (2*jT x d.a+2*jT x d.P+jT x d.den)≤jT x d.k+2*jT x d.o+2*jT x d.V/\min (jT x d.aux) (jT x d.k+2*jT x d.o+2*jT x d.V)≤2*jT x d.a+2*jT x d.P+jT x d.den
lemma zlD (d:Data) (x:L) (a:d.den≠0) (b:d.aux≠0):iQh d x:=by
 have u:=zlw x a (pow_ne_zero 2 d.pn) (mul_ne_zero (mul_ne_zero d.onz (pow_ne_zero 2 d.rn)) d.vn) rfl
 rw[Mv x d.pn,Gf x (mul_ne_zero d.onz (pow_ne_zero _ d.rn)) d.vn,Gf x d.onz (pow_ne_zero _ d.rn),Mv x d.rn] at u
 have h:=zlw x b (mul_ne_zero (mul_ne_zero d.kn (pow_ne_zero 2 d.onz)) (pow_ne_zero 2 d.vn)) (mul_ne_zero (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero 2 d.an)) (pow_ne_zero 2 d.pn)) a) rfl
 rw[Gf x (mul_ne_zero d.kn (pow_ne_zero _ d.onz)) (pow_ne_zero _ d.vn),Gf x d.kn (pow_ne_zero _ d.onz),Mv x d.onz,Mv x d.vn,Gf x (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn)) a,Gf x (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.pn),Gf x d.ln (pow_ne_zero _ d.an),Mv x d.an,Mv x d.pn,show jT x d.lam=0 from d.lo x] at h
 norm_num only[Nat.cast_ofNat,zero_add] at u h
 exact⟨u,h⟩
lemma zlt (w:E) (c:ℤ)
 (r:w^4+ji jF≠0) (o:jO (w^4+ji jF)≤c)
 (m:rationalDerivative w≠0):
 4*jO (rationalDerivative w)≤c\/4*jO (rationalDerivative w)≤8:=by
 obtain⟨b,a,n,k,_,h⟩:=usP 3 (by decide)
 change b.natDegree<8 at k
 change jF=b+a^8 at h
 have q:ji b≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at n;omega)
 let f:=w+(ji a)^2
 have g:rationalDerivative f=rationalDerivative w:=by unfold f;rw[ufR,uhJ,add_zero]
 have j:f≠0:=fun e=>m (by rw[←g,e,umm])
 have e:f^4=(w^4+ji jF)+ji b:=by
  have p:w^(2^2)+((ji a)^2)^(2^2)=(w+(ji a)^2)^(2^2):=
   (add_pow_char_pow _ _ 2 2).symm
  change (w+(ji a)^2)^(2^2)=_
  rw[←p,←pow_mul,h,map_add,map_pow]
  change w^4+(ji a)^8=w^4+(ji b+(ji a)^8)+ji b
  rw[add_assoc,add_comm (ji b),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have l:=ukm (e ▸ pow_ne_zero 4 j)
 rw[←e,El j,spatialDegree_algebraMap] at l
 have d:=ujh f (by rwa[g])
 rw[g] at d
 clear*-l d o k
 omega
lemma zlu (w:E) (c:ℤ)
 (r:w^8+ji jF≠0) (o:jO (w^8+ji jF)≤c)
 (m:rationalDerivative w≠0):
 8*jO (rationalDerivative w)≤c\/8*jO (rationalDerivative w)≤16:=by
 obtain⟨b,a,n,k,_,h⟩:=usP 4 (by decide)
 change b.natDegree<16 at k
 change jF=b+a^16 at h
 have q:ji b≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at n;omega)
 let f:=w+(ji a)^2
 have g:rationalDerivative f=rationalDerivative w:=by unfold f;rw[ufR,uhJ,add_zero]
 have j:f≠0:=fun e=>m (by rw[←g,e,umm])
 have e:f^8=(w^8+ji jF)+ji b:=by
  have p:w^(2^3)+((ji a)^2)^(2^3)=(w+(ji a)^2)^(2^3):=
   (add_pow_char_pow _ _ 2 3).symm
  change (w+(ji a)^2)^(2^3)=_
  rw[←p,←pow_mul,h,map_add,map_pow]
  change w^8+(ji a)^16=w^8+(ji b+(ji a)^16)+ji b
  rw[add_assoc,add_comm (ji b),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have l:=ukm (e ▸ pow_ne_zero 8 j)
 rw[←e,El j,spatialDegree_algebraMap] at l
 have d:=ujh f (by rwa[g])
 rw[g] at d
 clear*-l d o k
 omega
lemma zlv (x:L) {a b:E}
 (f:a≠0) (g:b≠0) (c:rationalDerivative (a+b)≠0):
 min (jT x a-jT x a%2) (jT x b-jT x b%2)≤jT x (rationalDerivative (a+b)):=by
 rw[ufR] at c ⊢
 unfold jT
 rw[map_add]
 apply uhn x (by rw[←map_add];exact abo c)
 ·by_cases d:rationalDerivative a=0
  ·left;rw[d,map_zero]
  exact .inr (zls x f d)
 ·by_cases e:rationalDerivative b=0
  ·left;rw[e,map_zero]
  exact .inr (zls x g e)
lemma zlL {a b c:E} (n:a+b+c≠0) (i j k:ℤ)
 (p:a≠0->jO a ≤ i) (q:b≠0->jO b ≤ j)
 (r:c≠0->jO c ≤ k):
 jO (a+b+c) ≤ i\/jO (a+b+c) ≤ j\/jO (a+b+c) ≤ k:=by
 have d (u v:E) (hu:u≠0->jO u≤max (max i j) k) (hv:v≠0->jO v≤max (max i j) k)
   (hn:u+v≠0):jO (u+v)≤max (max i j) k:=by
  by_cases f:u=0
  ·rw[f,zero_add] at hn ⊢;exact hv hn
  by_cases g:v=0
  ·rw[g,add_zero] at hn ⊢;exact hu hn
  exact(ukm hn).trans (max_le (hu f) (hv g))
 have e:=d (a+b) c (d a b (fun h=>(p h).trans ((le_max_left _ j).trans (le_max_left _ k)))
   (fun h=>(q h).trans ((le_max_right i _).trans (le_max_left _ k)))) (fun h=>(r h).trans (le_max_right _ _)) n
 omega
lemma zlM (d:Data) {b c j:E} (p:d.Q^2=d.lam*b+ji jF*d.o^2)
 (l:b≠0) (s:c^2=d.Q*d.o+d.o^2*j^2) (wf:rationalDerivative j=0) (r:rationalDerivative c≠0):
 4*jO (rationalDerivative c)≤jO b+2*jO d.o∨
 4*jO (rationalDerivative c)≤8+4*jO d.o:=by
 obtain⟨h,a,t,u,_,q⟩:=dgL
 have ln:ji h≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at t;omega)
 let f:=c+d.o*j+d.o*(ji a)^2
 have k:rationalDerivative f=rationalDerivative c:=by
  unfold f;rw[ufR,ufR,TA,TA,d.od,wf,uhJ];simp
 have m:f≠0:=fun e=>r (by rw[←k,e,umm])
 have e:f^4=d.lam*b*d.o^2+ji h*d.o^4:=by
  unfold f
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,add_pow_char c (d.o*j) 2,s,mul_pow,mul_pow,
   add_assoc (d.Q*d.o) (d.o^2*j^2),CharTwo.add_self_eq_zero,add_zero,
   add_pow_char _ _ 2,mul_pow,mul_pow,p,q,map_add,map_pow]
  linear_combination (ji a)^8*d.o^4*CharTwo.two_eq_zero (R:=E)
 have n:=ukm (e ▸ pow_ne_zero 4 m)
 rw[←e,El m,EU (mul_ne_zero d.ln l) (pow_ne_zero _ d.onz),EU d.ln l,El d.onz,
  EU ln (pow_ne_zero _ d.onz),El d.onz,spatialDegree_algebraMap,d.ld] at n
 have g:=ujh f (by rwa[k])
 rw[k] at g
 clear*-n g u
 omega
end Data
def K5I (a o p v r t u l i b z j c:ℤ):Prop:=
 let w:=a+v+4*l-4*j-z
 let q:= -a+o-2*p+3*v-4*i+20*l-16*j+(2*a+6*p-(o+2*r+v))+z
 let g:=a+2*v-4*i+10*l-8*j+z
 let h:=a+p+r-i+5*l-2*j-z
 (0≤4*(w+2*t-u)+c\/0≤w+2*t-u+2)∨
 (0≤2*q+b+2*o-4*(a+r)\/0≤q+4+2*o-2*(a+r)∨
  0≤q+2*(a+3*p-o-r-v-p-a-r)\/0≤q+2*(o+2*v-a-3*p))∨
 0≤g+2*p-o-2*r-v∨
 (0≤4*h+c-4*(r-t)\/0≤4*h+16-4*(r-t))∨
 0≤17*a+19*v+10*r-38*i+100*l-76*j-31*z
namespace Data
lemma zlE (d:Data) (D:kA) (j:d.a=ji (D.gj 2))
 (cap:∀i,D.k i≤3) {y:E} (yn:y≠0)
 (h:∀x:L,0≤jT x d.a+jT x d.V+4*Fb D x-4*uk3 D x-(jT x d.a%2)+jT x y):0≤jO d.a+jO d.V+4*((D.n0:ℤ)+D.n1)-4*(D.n3:ℤ)-((sY.denominator (D.gj 2)).natDegree:ℤ)+jO y:=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.V)∪(support (ext y))))))
 have l:=urE D q Finset.subset_union_left
 have n:=u8w D cap q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inl b)))
 have g:=umP D q
 rw[Nat.cast_add] at g
 have c:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inl b))))
 have e:(∑x∈q,ord x (ext d.a)%2)=((sY.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[j,unq jK (D.gj 2) D.GV q c,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw[LD];omega
 have m:=ujZ _ d.an q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inl b)))))
 have o:=ujZ _ d.vn q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inr (.inl b))))))
 have p:=ujZ _ yn q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inr (.inr b))))))
 have f:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,jT,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,l,n,e,m,o,p] at f
 linarith only[f,g]
lemma zlF (d:Data) (D:kA) (j:d.a=ji (D.gj 2))
 (cap:∀i,D.k i≤3) (l:d.aux≠0) {y:E} (yn:y≠0)
 (h:∀x:L,0≤ -jT x d.a+jT x d.o-2*jT x d.P+3*jT x d.V-4*TN D x+20*Fb D x-16*uk3 D x+jT x d.aux+(jT x d.a%2)+2*jT x y):0≤ -jO d.a+jO d.o-2*jO d.P+3*jO d.V-4*(D.n1:ℤ)+20*((D.n0:ℤ)+D.n1)-16*(D.n3:ℤ)+jO d.aux+((sY.denominator (D.gj 2)).natDegree:ℤ)+2*jO y:=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.o)∪(support (ext d.P)∪(support (ext d.V)∪(support (ext d.aux)∪(support (ext y)))))))))
 have m:=urE D q Finset.subset_union_left
 have r:=u8w D cap q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inl b)))
 have g:=umP D q
 rw[Nat.cast_add] at g
 have c:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inl b))))
 have e:(∑x∈q,ord x (ext d.a)%2)=((sY.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[j,unq jK (D.gj 2) D.GV q c,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw[LD];omega
 have n:=ujZ _ d.an q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inl b)))))
 have t:=ujZ _ d.onz q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inr (.inl b))))))
 have u:=ujZ _ d.pn q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inr (.inr (.inl b)))))))
 have v:=ujZ _ d.vn q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inr (.inr (.inr (.inl b))))))))
 have p:=ujZ _ l q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl b)))))))))
 have w:=ujZ _ yn q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr b)))))))))
 have f:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,jT,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,m,r,e,n,t,u,v,p,w] at f
 linarith only[f,g]
lemma zlG (d:Data) (D:kA) (j:d.a=ji (D.gj 2))
 (cap:∀i,D.k i≤3) {y:E} (yn:y≠0)
 (h:∀x:L,0≤jT x d.a+2*jT x d.V-4*TN D x+10*Fb D x-8*uk3 D x+(jT x d.a%2)+2*jT x y):0≤jO d.a+2*jO d.V-4*(D.n1:ℤ)+10*((D.n0:ℤ)+D.n1)-8*(D.n3:ℤ)+((sY.denominator (D.gj 2)).natDegree:ℤ)+2*jO y:=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.V)∪(support (ext y))))))
 have l:=urE D q Finset.subset_union_left
 have n:=u8w D cap q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inl b)))
 have g:=umP D q
 rw[Nat.cast_add] at g
 have c:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inl b))))
 have e:(∑x∈q,ord x (ext d.a)%2)=((sY.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[j,unq jK (D.gj 2) D.GV q c,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw[LD];omega
 have m:=ujZ _ d.an q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inl b)))))
 have o:=ujZ _ d.vn q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inr (.inl b))))))
 have p:=ujZ _ yn q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inr (.inr b))))))
 have f:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,jT,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,l,n,e,m,o,p] at f
 linarith only[f,g]
lemma zlH (d:Data) (D:kA) (j:d.a=ji (D.gj 2))
 (cap:∀i,D.k i≤3) {y:E} (yn:y≠0)
 (h:∀x:L,0≤jT x d.a+jT x d.P+jT x d.R-TN D x+5*Fb D x-2*uk3 D x-(jT x d.a%2)+2*jT x y):0≤jO d.a+jO d.P+jO d.R-(D.n1:ℤ)+5*((D.n0:ℤ)+D.n1)-2*(D.n3:ℤ)-((sY.denominator (D.gj 2)).natDegree:ℤ)+2*jO y:=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.P)∪(support (ext d.R)∪(support (ext y)))))))
 have l:=urE D q Finset.subset_union_left
 have n:=u8w D cap q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inl b)))
 have g:=umP D q
 rw[Nat.cast_add] at g
 have c:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inl b))))
 have e:(∑x∈q,ord x (ext d.a)%2)=((sY.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[j,unq jK (D.gj 2) D.GV q c,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw[LD];omega
 have m:=ujZ _ d.an q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inl b)))))
 have o:=ujZ _ d.pn q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inr (.inl b))))))
 have p:=ujZ _ d.rn q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inr (.inr (.inl b)))))))
 have r:=ujZ _ yn q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inr (.inr (.inr b)))))))
 have f:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,jT,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,l,n,e,m,o,p,r] at f
 linarith only[f,g]
lemma zlI (d:Data) (D:kA) (j:d.a=ji (D.gj 2))
 (cap:∀i,D.k i≤3)
 (h:∀x:L,0≤17*jT x d.a+19*jT x d.V+10*jT x d.R-38*TN D x+100*Fb D x-76*uk3 D x-31*(jT x d.a%2)):0≤17*jO d.a+19*jO d.V+10*jO d.R-38*(D.n1:ℤ)+100*((D.n0:ℤ)+D.n1)-76*(D.n3:ℤ)-31*((sY.denominator (D.gj 2)).natDegree:ℤ):=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.R)∪(support (ext d.V))))))
 have l:=urE D q Finset.subset_union_left
 have n:=u8w D cap q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inl b)))
 have g:=umP D q
 rw[Nat.cast_add] at g
 have c:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inl b))))
 have e:(∑x∈q,ord x (ext d.a)%2)=((sY.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[j,unq jK (D.gj 2) D.GV q c,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw[LD];omega
 have m:=ujZ _ d.an q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inl b)))))
 have o:=ujZ _ d.rn q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inr (.inl b))))))
 have p:=ujZ _ d.vn q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inr (.inr b))))))
 have f:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,jT,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,l,n,e,m,o,p] at f
 linarith only[f,g]
lemma zlJ (d:Data) (D:kA) (j:d.a=ji (D.gj 2))
 (cap:∀i,D.k i≤3)
 (h:∀x:L,0≤jT x d.a+jT x d.o+jT x d.P+2*jT x d.R-8*TN D x+8*Fb D x-8*uk3 D x-4*(jT x d.a%2)):0≤jO d.a+jO d.o+jO d.P+2*jO d.R-8*(D.n1:ℤ)+8*((D.n0:ℤ)+D.n1)-8*(D.n3:ℤ)-4*((sY.denominator (D.gj 2)).natDegree:ℤ):=by
 let q:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.o)∪(support (ext d.P)∪(support (ext d.R)))))))
 have l:=urE D q Finset.subset_union_left
 have n:=u8w D cap q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inl b)))
 have g:=umP D q
 rw[Nat.cast_add] at g
 have c:((D.gj 2).map jK).roots.toFinset⊆q:=(by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inl b))))
 have e:(∑x∈q,ord x (ext d.a)%2)=((sY.denominator (D.gj 2)).natDegree:ℤ):=by
  rw[j,unq jK (D.gj 2) D.GV q c,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw[LD];omega
 have m:=ujZ _ d.an q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inl b)))))
 have p:=ujZ _ d.onz q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inr (.inl b))))))
 have r:=ujZ _ d.pn q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inr (.inr (.inl b)))))))
 have t:=ujZ _ d.rn q (by intro x b;simp only[q,Finset.mem_union];exact(.inr (.inr (.inr (.inr (.inr (.inr b)))))))
 have f:=Finset.sum_le_sum (s:=q) (fun x _=>h x)
 simp only[Finset.sum_const_zero,jT,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,l,n,e,m,p,r,t] at f
 linarith only[f,g]
lemma jeG (d:Data) (D:kA) (w:d.a=ji (D.gj 2))
 (e:∀x:L,Site d x (TN D x) (Fb D x))
 (cap:∀i,D.k i≤3)
 (c:∀x:L,uk3 D x=0\/uk3 D x=1∧
  4-3*Fb D x≤jT x d.k/\4-3*Fb D x≤jT x d.P∧
  4≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)))
 (A:d.den≠0) (C:d.num=0) {g:E} (B:g^2=d.lam)
 {b:E} (z:rationalDerivative d.root=0) (yn:b≠0) (H:d.root*d.o=b^2)
 (zh:rationalDerivative b=0):0≤jO d.a+jO d.o+jO d.P+2*jO d.R-8*(D.n1:ℤ)+8*((D.n0:ℤ)+D.n1)-8*(D.n3:ℤ)-4*((sY.denominator (D.gj 2)).natDegree:ℤ):=by
 apply zlJ d D w cap
 intro x
 have s:=e x
 have y:=c x
 let l:=Fb D x
 let i:=TN D x
 let j:=uk3 D x
 have f:=aG9 d x
 obtain⟨h,n,_⟩:=d.ei1 x s A C B
 have m:=adL x d.blI z
 change jT x d.root%2=0 at m
 rw[n] at m
 have t:=congrArg (jT x) H
 rw[Gf x d.blI d.onz,Mv x yn,n] at t
 have u:=adL x yn zh
 change jT x b%2=0 at u
 have J:((2*jT x d.a+3*jT x d.R+jT x d.P-jT x d.V+jT x d.o)/2)%2=0:=by clear*-t u;omega
 exact zlC (a:=jT x d.a) (q:=jT x d.Q) (o:=jT x d.o) (k:=jT x d.k) (p:=jT x d.P) (v:=jT x d.V) (r:=jT x d.R) (i:=i) (l:=l) (j:=j) s.lo s.sub s.ev s.one s.ho s.hk s.fj s.v0 s.hv s.ha s.hq s.keep71 s.ek s.ht s.reg y (adL x d.onz d.od) (f.uord.2.1) (f.uord.2.2) (f.keyord.2.2) h m J
set_option maxHeartbeats 12000000
lemma i9w (d:Data) (D:kA) (ad:d.a=ji (D.gj 2))
 (wi:∀x:L,Site d x (TN D x) (Fb D x))
 (cap:∀i,D.k i≤3)
 (C:∀x:L,uk3 D x=0\/uk3 D x=1∧
   4-3*Fb D x≤jT x d.k/\4-3*Fb D x≤jT x d.P∧
   4≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)))
 {b g:E} (bg:d.Q^2=d.lam*b+ji jF*d.o^2) (bn:b≠0) (gl:g^2=d.lam)
 (kd:rationalDerivative d.k=0) (vd:rationalDerivative d.V=0) (qd:rationalDerivative d.Q=0)
 {wl:ℤ} (wn:(d.R/d.T)^4+ji jF≠0) (wc:jO ((d.R/d.T)^4+ji jF)≤wl)
 (dn:d.den≠0) (hn:d.aux≠0)
 (top:jO d.aux+(jO d.o+2*jO d.R+jO d.V)≤
  2*jO d.a+6*jO d.P):
 K5I (jO d.a) (jO d.o) (jO d.P) (jO d.V)
   (jO d.R) (jO d.T) (jO d.u) (D.n0+D.n1) D.n1
    (jO b) (sY.denominator (D.gj 2)).natDegree D.n3 wl:=by
 unfold K5I
 dsimp only
 obtain⟨S,hi⟩:=(uh9 d.o).mp d.od
 obtain⟨uv,hv⟩:=(uh9 d.V).mp vd
 obtain⟨gg,hg⟩:=(uh9 (d.k*d.V)).mp (by rw[TA,kd,vd,zero_mul,mul_zero,add_zero])
 have de:rationalDerivative d.den=0:=by
  unfold den
  rw[ufR,uhJ,TA,TA,d.od,uhJ,vd];ring
 have ae:rationalDerivative d.aux=0:=by
  have dl:rationalDerivative d.lam=0:=by rw[←gl,uhJ]
  unfold aux
  simp only[ufR,TA,uhJ,dl,kd,de,zero_mul,mul_zero,add_zero]
 obtain⟨ss,hs⟩:=(uh9 (d.aux*d.V)).mp (by rw[TA,ae,vd,zero_mul,mul_zero,add_zero])
 let aa:=g*d.a
 have aj:aa^2=d.lam*d.a^2:=by unfold aa;rw[mul_pow,gl]
 have ab:=hi.symm
 have ai:=hv.symm
 have al:=hg.symm
 have ak:=hs.symm
 have n:aa≠0:=by intro h;apply(mul_ne_zero d.ln (pow_ne_zero 2 d.an));rw[←aj,h,zero_pow (by decide)]
 have c:S≠0:=by intro h;apply d.onz;rw[←ab,h,zero_pow (by decide)]
 have w:uv≠0:=by intro h;apply d.vn;rw[←ai,h,zero_pow (by decide)]
 have O:gg≠0:=by intro h;apply(mul_ne_zero d.kn d.vn);rw[←al,h,zero_pow (by decide)]
 have t:ss≠0:=by intro h;apply(mul_ne_zero hn d.vn);rw[←ak,h,zero_pow (by decide)]
 let hh:E:=((gg*S)/d.P)
 have aq:hh≠0:=(div_ne_zero (mul_ne_zero O c) d.pn)
 let ww:E:=(d.R/d.T)
 have wQ:ww≠0:=(div_ne_zero d.rn d.tn)
 let zz:E:=((d.R*d.P)/d.V)
 have wq:zz≠0:=(div_ne_zero (mul_ne_zero d.rn d.pn) d.vn)
 let A:E:=(((S*d.V)*d.P)/ss)
 have wj:A≠0:=(div_ne_zero (mul_ne_zero (mul_ne_zero c d.vn) d.pn) t)
 let bb:E:=((d.P^2)/(S*(uv^3)))
 have wK:bb≠0:=(div_ne_zero (pow_ne_zero 2 d.pn) (mul_ne_zero c (pow_ne_zero 3 w)))
 let xx:E:=((aa*(d.P^4))/((ss*S)*d.V))
 have wo:xx≠0:=(div_ne_zero (mul_ne_zero n (pow_ne_zero 4 d.pn)) (mul_ne_zero (mul_ne_zero t c) d.vn))
 let mm:E:=(((aa^2)*(d.P^2))/(d.o*d.V))
 have wN:mm≠0:=(div_ne_zero (mul_ne_zero (pow_ne_zero 2 n) (pow_ne_zero 2 d.pn)) (mul_ne_zero d.onz d.vn))
 let rr:E:=((aa*d.V)/d.P)
 have wH:rr≠0:=(div_ne_zero (mul_ne_zero n d.vn) d.pn)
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
 have wJ:zz=ww*(d.T^2/d.u):=by
  unfold zz ww P V
  have kn:=d.kn;have tn:=d.tn;have un:=d.un
  field_simp
  <;>ring
 have wA:(d.P+S*d.R*uv)^2=d.den:=by
  rw[add_pow_char _ _ 2,mul_pow,mul_pow,ab,ai];rfl
 have wI:ss=gg*d.o*d.V+aa*d.P*(d.P+S*d.R*uv)*uv:=by
  apply cKQ
  rw[ak,add_pow_char _ _ 2,mul_pow,mul_pow,al,mul_pow,mul_pow,mul_pow,aj,wA,ai]
  unfold aux
  linear_combination (d.k*d.o^2*d.V^3+d.lam*d.a^2*d.P^2*d.den*d.V)*CharTwo.two_eq_zero (R:=E)
 have wG:ss*(d.P+S*d.R*uv)=uv*(d.o*d.V^2+aa*d.P^3):=by
  apply cKQ
  rw[mul_pow,ak,wA,mul_pow,ai,add_pow_char _ _ 2,mul_pow,mul_pow,aj]
  rw[show d.o^2*(d.V^2)^2+d.lam*d.a^2*(d.P^3)^2=d.aux*d.den by rw[←d.cancel];unfold num;ring]
  linear_combination d.aux*d.den*d.V*CharTwo.two_eq_zero (R:=E)
 have pn:=d.pn;have vn:=d.vn;have on:=d.onz
 have wB:zz+bb=xx+A:=by
  calc
   zz+bb=d.P*(d.P+S*d.R*uv)/(S*uv*d.V):=by
    unfold zz bb
    rw[←ai]
    field_simp <;>ring
   _=d.P*(ss*(d.P+S*d.R*uv))/(ss*S*uv*d.V):=by field_simp <;>ring
   _=xx+A:=by
    rw[wG]
    unfold xx A
    rw[←ab]
    field_simp <;>ring
 have wm:zz=xx+A+bb:=by rw[←wB,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have am:hh=1/A+mm*A+rr*A:=by
  have he:1/A=hh+rr*(zz+bb):=by
   calc
    1/A=ss/(S*d.V*d.P):=by unfold A;field_simp
    _=hh+rr*(zz+bb):=by
     rw[wI]
     unfold hh rr zz bb
     rw[←ab,←ai]
     field_simp <;>ring
  have wP:rr*xx=mm*A:=by
   unfold rr xx mm A
   rw[←ab]
   field_simp <;>ring
  rw[he,wB,mul_add,wP]
  linear_combination (- (mm*A+rr*A))*CharTwo.two_eq_zero (R:=E)
 have mf:rationalDerivative mm=0:=by
  unfold mm
  rw[uv7 _ _ (mul_ne_zero d.onz d.vn),TA,uhJ,uhJ,TA,d.od,vd];ring
 have wr:=congrArg (jO) aj
 rw[El n 2,EU d.ln (pow_ne_zero 2 d.an),El d.an 2,d.ld] at wr
 have wu:=congrArg (jO) ab
 rw[El c 2] at wu
 have wD:=congrArg (jO) ai
 rw[El w 2] at wD
 have wM:=congrArg (jO) al
 rw[El O 2,EU d.kn d.vn] at wM
 have wy:=congrArg (jO) ak
 rw[El t 2,EU hn d.vn] at wy
 have wC:=(ufz (mul_ne_zero O c) d.pn)
 rw[EU O c] at wC
 rw[←show hh=((gg*S)/d.P) from rfl] at wC
 have wE:=(ufz d.rn d.tn)
 rw[←show ww=(d.R/d.T) from rfl] at wE
 have wF:=(ufz (mul_ne_zero d.rn d.pn) d.vn)
 rw[EU d.rn d.pn] at wF
 rw[←show zz=((d.R*d.P)/d.V) from rfl] at wF
 have wt:=(ufz (mul_ne_zero (mul_ne_zero c d.vn) d.pn) t)
 rw[EU (mul_ne_zero c d.vn) d.pn,EU c d.vn] at wt
 rw[←show A=(((S*d.V)*d.P)/ss) from rfl] at wt
 have ws:=(ufz (pow_ne_zero 2 d.pn) (mul_ne_zero c (pow_ne_zero 3 w)))
 rw[EU c (pow_ne_zero 3 w),El w 3,El d.pn 2] at ws
 rw[←show bb=((d.P^2)/(S*(uv^3))) from rfl] at ws
 have wz:=(ufz (mul_ne_zero n (pow_ne_zero 4 d.pn)) (mul_ne_zero (mul_ne_zero t c) d.vn))
 rw[EU n (pow_ne_zero 4 d.pn),El d.pn 4,EU (mul_ne_zero t c) d.vn,EU t c] at wz
 rw[←show xx=((aa*(d.P^4))/((ss*S)*d.V)) from rfl] at wz
 have wv:=(ufz (mul_ne_zero (pow_ne_zero 2 n) (pow_ne_zero 2 d.pn)) (mul_ne_zero d.onz d.vn))
 rw[EU (pow_ne_zero 2 n) (pow_ne_zero 2 d.pn),El n 2,El d.pn 2,EU d.onz d.vn] at wv
 rw[←show mm=(((aa^2)*(d.P^2))/(d.o*d.V)) from rfl] at wv
 have wx:=(ufz (mul_ne_zero n d.vn) d.pn)
 rw[EU n d.vn] at wx
 rw[←show rr=((aa*d.V)/d.P) from rfl] at wx
 norm_num only[Nat.cast_ofNat,zero_add] at wr wu wD wM wy wC wE wF wt ws wz wv wx
 have ud:rationalDerivative d.u=0:=by
  rw[d.rel,ufR,TA,TA,d.od,qd,uhJ,uhJ];ring
 have zn:d.T^2/d.u≠0:=div_ne_zero (pow_ne_zero _ d.tn) d.un
 have dz:rationalDerivative zz=rationalDerivative ww*(d.T^2/d.u):=by
  rw[wJ,TA,uv7 _ _ d.un,uhJ,ud];ring
 by_cases zf:rationalDerivative zz=0
 swap
 ·left
  have wd:rationalDerivative ww≠0:=fun e=>zf (by rw[dz,e,zero_mul])
  have wL:=zlt ww wl wn wc wd
  have ez:=congrArg jO dz
  rw[EU wd zn,ufz (pow_ne_zero _ d.tn) d.un,El d.tn] at ez
  have ch:=zlE d D ad cap (y:=rationalDerivative zz) zf (by
   intro x
   have s:=wi x
   have cr:=C x
   let l:=Fb D x
   let i:=TN D x
   let j:=uk3 D x
   have wa:=zlx (a:=jT x d.a) (k:=jT x d.k) (p:=jT x d.P) (v:=jT x d.V) (r:=jT x d.R) (l:=l) (j:=j) s.ev s.ht s.fj cr
   have oz:=zlq x (mul_ne_zero d.rn d.pn) d.vn
   rw[Gf x d.rn d.pn] at oz
   change jT x zz=_ at oz
   have wk:=zls x wq zf
   clear*-wa oz wk
   omega)
  clear*-ch ez wL
  omega
 right
 have wf:rationalDerivative ww=0:=(mul_eq_zero.mp (dz.symm.trans zf)).resolve_right zn
 by_cases df:rationalDerivative A=0
 swap
 ·left
  have wk:rationalDerivative (1/A)+rationalDerivative (rr*A)+rationalDerivative hh=mm*rationalDerivative A:=by
   have wp:=congrArg rationalDerivative am
   rw[ufR,ufR,TA mm,mf,zero_mul,zero_add] at wp
   rw[wp]
   linear_combination (rationalDerivative (1/A)+rationalDerivative (rr*A))*CharTwo.two_eq_zero (R:=E)
  have ao:jO (1/A)= -jO A:=by
   rw[ufz one_ne_zero wj]
   have h:=EU (show (1:E)≠0 from one_ne_zero) wj
   rw[one_mul] at h
   omega
  let m:=max (jO b+2*jO d.o) (8+4*jO d.o)
  have hx:=zlL (wk.symm ▸ mul_ne_zero wN df) (-jO A) (jO rr+jO A) (m/4)
    (fun z=>by have q:=ujh _ z;rw[ao] at q;omega)
    (fun z=>by have q:=ujh _ z;rw[EU wH wj] at q;omega)
    (fun z=>by have q:=zlM d bg bn w2 wf z;unfold m;omega)
  rw[wk,EU wN df] at hx
  unfold m at hx
  have ch:=zlF d D ad cap hn (y:=rationalDerivative A/A) (div_ne_zero df wj) (by
   intro x
   have s:=wi x
   have cr:=C x
   let l:=Fb D x
   let i:=TN D x
   let j:=uk3 D x
   have f:=aG9 d x
   have wb:=congrArg (jT x) aj
   rw[Mv x n 2,Gf x d.ln (pow_ne_zero 2 d.an),Mv x d.an 2,show jT x d.lam=0 from d.lo x] at wb
   have M:=congrArg (jT x) ab
   rw[Mv x c 2] at M
   have we:=congrArg (jT x) ai
   rw[Mv x w 2] at we
   have wh:=congrArg (jT x) al
   rw[Mv x O 2,Gf x d.kn d.vn] at wh
   have F:=congrArg (jT x) ak
   rw[Mv x t 2,Gf x hn d.vn] at F
   have U:=(zlq x (mul_ne_zero O c) d.pn)
   rw[Gf x O c] at U
   rw[←show hh=((gg*S)/d.P) from rfl] at U
   have wg:=(zlq x d.rn d.tn)
   rw[←show ww=(d.R/d.T) from rfl] at wg
   have B:=(zlq x (mul_ne_zero d.rn d.pn) d.vn)
   rw[Gf x d.rn d.pn] at B
   rw[←show zz=((d.R*d.P)/d.V) from rfl] at B
   have J:=(zlq x (mul_ne_zero (mul_ne_zero c d.vn) d.pn) t)
   rw[Gf x (mul_ne_zero c d.vn) d.pn,Gf x c d.vn] at J
   rw[←show A=(((S*d.V)*d.P)/ss) from rfl] at J
   have H:=(zlq x (pow_ne_zero 2 d.pn) (mul_ne_zero c (pow_ne_zero 3 w)))
   rw[Gf x c (pow_ne_zero 3 w),Mv x w 3,Mv x d.pn 2] at H
   rw[←show bb=((d.P^2)/(S*(uv^3))) from rfl] at H
   have N:=(zlq x (mul_ne_zero n (pow_ne_zero 4 d.pn)) (mul_ne_zero (mul_ne_zero t c) d.vn))
   rw[Gf x n (pow_ne_zero 4 d.pn),Mv x d.pn 4,Gf x (mul_ne_zero t c) d.vn,Gf x t c] at N
   rw[←show xx=((aa*(d.P^4))/((ss*S)*d.V)) from rfl] at N
   have W:=(zlq x (mul_ne_zero n d.vn) d.pn)
   rw[Gf x n d.vn] at W
   rw[←show rr=((aa*d.V)/d.P) from rfl] at W
   norm_num only[Nat.cast_ofNat,zero_add] at wb M we wh F U wg B J H N W
   have ov:=d.atV x
   have op:=d.atP x
   have ze:(jT x d.R+jT x d.P-jT x d.V)%2=0:=by
    have e:=adL x wq zf
    change jT x zz%2=0 at e
    clear*-e B;omega
   have fe:=zlD d x dn hn
   have wa:=zly (a:=jT x d.a) (q:=jT x d.Q) (o:=jT x d.o) (k:=jT x d.k) (p:=jT x d.P) (v:=jT x d.V) (r:=jT x d.R) (i:=i) (l:=l) (j:=j) (h:=jT x d.aux) (e:=jT x d.den) s.lo s.sub s.ev s.one s.ek (adL x d.onz d.od) s.hk s.fj s.hq (by have:=s.ev;clear*-F this;omega) ze s.ha s.ho s.keep71 s.ht s.hv s.v0 cr (f.uord.1) (f.uord.2.1) (f.uord.2.2) (f.keyord.1) (f.keyord.2.1) (f.keyord.2.2) (fe.denord.1) (fe.denord.2.1) (fe.auxord.1) (fe.auxord.2.2) s.qord
   have hd:=zls x wj df
   have rel:rationalDerivative (xx+bb)=rationalDerivative A:=by
    have e:xx+bb=zz+A:=by rw[wm,add_right_comm xx A bb,add_assoc (xx+bb),CharTwo.add_self_eq_zero,add_zero]
    rw[e,ufR,zf,zero_add]
   have le:=zlv x wo wK (by rwa[rel])
   rw[rel] at le
   rw[zlq x df wj]
   try dsimp only at wa
   have a1:jT x A=jT x d.o/2+jT x d.V+jT x d.P-(jT x d.aux+jT x d.V)/2:=by clear*-J M F;omega
   have a2:jT x xx=jT x d.a-(jT x d.aux+jT x d.V+jT x d.o)/2+4*jT x d.P-jT x d.V:=by clear*-N wb M F;omega
   have a3:jT x bb=2*jT x d.P-jT x d.o/2-3*(jT x d.V/2):=by clear*-H M we;omega
   clear*-wa hd le a1 a2 a3
   omega)
  rw[ufz df wj] at ch
  clear*-ch top hx wv wx wt wr wy wu
  omega
 right
 have xb:rationalDerivative xx=rationalDerivative bb:=by
  have e:=congrArg rationalDerivative wm
  rw[ufR,ufR,zf,df,add_zero] at e
  calc
   _=rationalDerivative xx+(rationalDerivative xx+rationalDerivative bb):=by rw[←e,add_zero]
   _=_:=by rw[←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 by_cases xf:rationalDerivative xx=0
 swap
 ·left
  have up:=ujh bb (by rwa[←xb])
  rw[←xb] at up
  have ch:=zlG d D ad cap (y:=rationalDerivative xx/xx) (div_ne_zero xf wo) (by
   intro x
   have s:=wi x
   have cr:=C x
   let l:=Fb D x
   let i:=TN D x
   let j:=uk3 D x
   have f:=aG9 d x
   have wb:=congrArg (jT x) aj
   rw[Mv x n 2,Gf x d.ln (pow_ne_zero 2 d.an),Mv x d.an 2,show jT x d.lam=0 from d.lo x] at wb
   have M:=congrArg (jT x) ab
   rw[Mv x c 2] at M
   have we:=congrArg (jT x) ai
   rw[Mv x w 2] at we
   have wh:=congrArg (jT x) al
   rw[Mv x O 2,Gf x d.kn d.vn] at wh
   have F:=congrArg (jT x) ak
   rw[Mv x t 2,Gf x hn d.vn] at F
   have U:=(zlq x (mul_ne_zero O c) d.pn)
   rw[Gf x O c] at U
   rw[←show hh=((gg*S)/d.P) from rfl] at U
   have wg:=(zlq x d.rn d.tn)
   rw[←show ww=(d.R/d.T) from rfl] at wg
   have B:=(zlq x (mul_ne_zero d.rn d.pn) d.vn)
   rw[Gf x d.rn d.pn] at B
   rw[←show zz=((d.R*d.P)/d.V) from rfl] at B
   have J:=(zlq x (mul_ne_zero (mul_ne_zero c d.vn) d.pn) t)
   rw[Gf x (mul_ne_zero c d.vn) d.pn,Gf x c d.vn] at J
   rw[←show A=(((S*d.V)*d.P)/ss) from rfl] at J
   have H:=(zlq x (pow_ne_zero 2 d.pn) (mul_ne_zero c (pow_ne_zero 3 w)))
   rw[Gf x c (pow_ne_zero 3 w),Mv x w 3,Mv x d.pn 2] at H
   rw[←show bb=((d.P^2)/(S*(uv^3))) from rfl] at H
   have N:=(zlq x (mul_ne_zero n (pow_ne_zero 4 d.pn)) (mul_ne_zero (mul_ne_zero t c) d.vn))
   rw[Gf x n (pow_ne_zero 4 d.pn),Mv x d.pn 4,Gf x (mul_ne_zero t c) d.vn,Gf x t c] at N
   rw[←show xx=((aa*(d.P^4))/((ss*S)*d.V)) from rfl] at N
   have W:=(zlq x (mul_ne_zero n d.vn) d.pn)
   rw[Gf x n d.vn] at W
   rw[←show rr=((aa*d.V)/d.P) from rfl] at W
   norm_num only[Nat.cast_ofNat,zero_add] at wb M we wh F U wg B J H N W
   have ov:=d.atV x
   have op:=d.atP x
   have ze:(jT x d.R+jT x d.P-jT x d.V)%2=0:=by
    have e:=adL x wq zf
    change jT x zz%2=0 at e
    clear*-e B;omega
   have ap:(jT x d.o/2+jT x d.V+jT x d.P-(jT x d.aux+jT x d.V)/2)%2=0:=by
    have e:=adL x wj df
    change jT x A%2=0 at e
    clear*-e J M F;omega
   have wa:=zlz (a:=jT x d.a) (q:=jT x d.Q) (o:=jT x d.o) (k:=jT x d.k) (p:=jT x d.P) (v:=jT x d.V) (r:=jT x d.R) (i:=i) (l:=l) (j:=j) (h:=jT x d.aux) s.lo s.sub s.ev s.one s.ek s.hq s.ho s.ha s.keep71 s.hk s.ht s.hv s.fj s.v0 cr (adL x d.onz d.od) (f.uord.1) (f.uord.2.2) (f.keyord.1) (f.keyord.2.1) (f.keyord.2.2) s.qord ze ap
   have wk:=zls x wo xf
   have ev:=s.ev
   rw[zlq x xf wo]
   have xp:jT x xx%2=(jT x d.a+(jT x d.aux+jT x d.V+jT x d.o)/2)%2:=by
    clear*-N wb M F ev
    omega
   rw[xp] at wk
   clear*-wa wk
   omega)
  rw[ufz xf wo] at ch
  clear*-ch top up wz ws wr wy wu wD
  omega
 right
 have bf:rationalDerivative bb=0:=xb.symm.trans xf
 have rf:rationalDerivative rr=0:=by
  have e:rr*xx=mm*A:=by
   unfold rr xx mm A
   rw[←ab]
   field_simp <;>ring
  have wp:=congrArg rationalDerivative e
  rw[TA,TA,xf,mf,df,mul_zero,add_zero,mul_zero,zero_mul,add_zero] at wp
  exact(mul_eq_zero.mp wp).resolve_right wo
 have hf:rationalDerivative hh=0:=by
  rw[am,ufR,ufR,TA,TA,mf,df,rf]
  have f:rationalDerivative (1:E)=0:=by simpa only[one_pow] using uhJ (1:E)
  rw[uv7 _ _ wj,f,df];ring
 obtain⟨yy,ys⟩:=(uh9 ww).mp wf
 have yn:yy≠0:=fun e=>wQ (by rw[ys,e,zero_pow (by decide)])
 have yd:=congrArg jO ys
 rw[El yn] at yd
 by_cases yf:rationalDerivative yy=0
 swap
 ·left
  have eq:yy^8=ww^4:=by rw[ys,←pow_mul]
  have wO:=zlu yy wl (by rwa[eq]) (by rwa[eq]) yf
  have ch:=zlH d D ad cap (y:=rationalDerivative yy/yy) (div_ne_zero yf yn) (by
   intro x
   have s:=wi x
   have cr:=C x
   let l:=Fb D x
   let i:=TN D x
   let j:=uk3 D x
   have f:=aG9 d x
   have wb:=congrArg (jT x) aj
   rw[Mv x n 2,Gf x d.ln (pow_ne_zero 2 d.an),Mv x d.an 2,show jT x d.lam=0 from d.lo x] at wb
   have M:=congrArg (jT x) ab
   rw[Mv x c 2] at M
   have we:=congrArg (jT x) ai
   rw[Mv x w 2] at we
   have wh:=congrArg (jT x) al
   rw[Mv x O 2,Gf x d.kn d.vn] at wh
   have F:=congrArg (jT x) ak
   rw[Mv x t 2,Gf x hn d.vn] at F
   have U:=(zlq x (mul_ne_zero O c) d.pn)
   rw[Gf x O c] at U
   rw[←show hh=((gg*S)/d.P) from rfl] at U
   have wg:=(zlq x d.rn d.tn)
   rw[←show ww=(d.R/d.T) from rfl] at wg
   have B:=(zlq x (mul_ne_zero d.rn d.pn) d.vn)
   rw[Gf x d.rn d.pn] at B
   rw[←show zz=((d.R*d.P)/d.V) from rfl] at B
   have J:=(zlq x (mul_ne_zero (mul_ne_zero c d.vn) d.pn) t)
   rw[Gf x (mul_ne_zero c d.vn) d.pn,Gf x c d.vn] at J
   rw[←show A=(((S*d.V)*d.P)/ss) from rfl] at J
   have H:=(zlq x (pow_ne_zero 2 d.pn) (mul_ne_zero c (pow_ne_zero 3 w)))
   rw[Gf x c (pow_ne_zero 3 w),Mv x w 3,Mv x d.pn 2] at H
   rw[←show bb=((d.P^2)/(S*(uv^3))) from rfl] at H
   have N:=(zlq x (mul_ne_zero n (pow_ne_zero 4 d.pn)) (mul_ne_zero (mul_ne_zero t c) d.vn))
   rw[Gf x n (pow_ne_zero 4 d.pn),Mv x d.pn 4,Gf x (mul_ne_zero t c) d.vn,Gf x t c] at N
   rw[←show xx=((aa*(d.P^4))/((ss*S)*d.V)) from rfl] at N
   have W:=(zlq x (mul_ne_zero n d.vn) d.pn)
   rw[Gf x n d.vn] at W
   rw[←show rr=((aa*d.V)/d.P) from rfl] at W
   norm_num only[Nat.cast_ofNat,zero_add] at wb M we wh F U wg B J H N W
   have ov:=d.atV x
   have op:=d.atP x
   have ze:(jT x d.R+jT x d.P-jT x d.V)%2=0:=by
    have e:=adL x wq zf
    change jT x zz%2=0 at e
    clear*-e B;omega
   have ol:=adL x wH rf
   change jT x rr%2=0 at ol
   have ev:=s.ev
   have ob:=adL x wK bf
   have oh:=adL x aq hf
   change jT x bb%2=0 at ob
   change jT x hh%2=0 at oh
   have kt:(jT x d.k-2*jT x d.P)%4=0:=by clear*-ob oh H U M we wh ev;omega
   have wa:=zlA (a:=jT x d.a) (q:=jT x d.Q) (o:=jT x d.o) (k:=jT x d.k) (p:=jT x d.P) (v:=jT x d.V) (r:=jT x d.R) (i:=i) (l:=l) (j:=j) s.one s.sub s.lo s.ek s.hk s.v0 s.keep71 s.ha s.hq s.ho s.ev s.ht s.hv s.fj cr (f.uord.2.2) (f.keyord.2.1) (f.keyord.2.2) ze kt
   have oy:=congrArg (jT x) ys
   rw[Mv x yn] at oy
   have wk:=zls x yn yf
   rw[zlq x yf yn]
   clear*-wa wk wg op oy
   omega)
  rw[ufz yf yn] at ch
  clear*-ch yd wE wO
  omega
 right
 exact zlI d D ad cap (by
  intro x
  have s:=wi x
  have cr:=C x
  let l:=Fb D x
  let i:=TN D x
  let j:=uk3 D x
  have f:=aG9 d x
  have wb:=congrArg (jT x) aj
  rw[Mv x n 2,Gf x d.ln (pow_ne_zero 2 d.an),Mv x d.an 2,show jT x d.lam=0 from d.lo x] at wb
  have M:=congrArg (jT x) ab
  rw[Mv x c 2] at M
  have we:=congrArg (jT x) ai
  rw[Mv x w 2] at we
  have wh:=congrArg (jT x) al
  rw[Mv x O 2,Gf x d.kn d.vn] at wh
  have F:=congrArg (jT x) ak
  rw[Mv x t 2,Gf x hn d.vn] at F
  have U:=(zlq x (mul_ne_zero O c) d.pn)
  rw[Gf x O c] at U
  rw[←show hh=((gg*S)/d.P) from rfl] at U
  have wg:=(zlq x d.rn d.tn)
  rw[←show ww=(d.R/d.T) from rfl] at wg
  have B:=(zlq x (mul_ne_zero d.rn d.pn) d.vn)
  rw[Gf x d.rn d.pn] at B
  rw[←show zz=((d.R*d.P)/d.V) from rfl] at B
  have J:=(zlq x (mul_ne_zero (mul_ne_zero c d.vn) d.pn) t)
  rw[Gf x (mul_ne_zero c d.vn) d.pn,Gf x c d.vn] at J
  rw[←show A=(((S*d.V)*d.P)/ss) from rfl] at J
  have H:=(zlq x (pow_ne_zero 2 d.pn) (mul_ne_zero c (pow_ne_zero 3 w)))
  rw[Gf x c (pow_ne_zero 3 w),Mv x w 3,Mv x d.pn 2] at H
  rw[←show bb=((d.P^2)/(S*(uv^3))) from rfl] at H
  have N:=(zlq x (mul_ne_zero n (pow_ne_zero 4 d.pn)) (mul_ne_zero (mul_ne_zero t c) d.vn))
  rw[Gf x n (pow_ne_zero 4 d.pn),Mv x d.pn 4,Gf x (mul_ne_zero t c) d.vn,Gf x t c] at N
  rw[←show xx=((aa*(d.P^4))/((ss*S)*d.V)) from rfl] at N
  have W:=(zlq x (mul_ne_zero n d.vn) d.pn)
  rw[Gf x n d.vn] at W
  rw[←show rr=((aa*d.V)/d.P) from rfl] at W
  norm_num only[Nat.cast_ofNat,zero_add] at wb M we wh F U wg B J H N W
  have ov:=d.atV x
  have op:=d.atP x
  have ze:(jT x d.R+jT x d.P-jT x d.V)%2=0:=by
   have e:=adL x wq zf
   change jT x zz%2=0 at e
   clear*-e B;omega
  have ol:=adL x wH rf
  change jT x rr%2=0 at ol
  have ev:=s.ev
  have ap:(jT x d.a+jT x d.P)%2=0:=by clear*-ol W wb ev;omega
  have oy:=congrArg (jT x) ys
  rw[Mv x yn] at oy
  have ye:=adL x yn yf
  change jT x yy%2=0 at ye
  have w4:(jT x d.k+jT x d.R-jT x d.P)%4=0:=by clear*-ye oy wg op;omega
  have wa:=zlB (a:=jT x d.a) (q:=jT x d.Q) (o:=jT x d.o) (k:=jT x d.k) (p:=jT x d.P) (v:=jT x d.V) (r:=jT x d.R) (i:=i) (l:=l) (j:=j) s.lo s.sub s.one s.hq s.hk s.hv s.keep71 s.ha s.ho s.ek s.ev s.ht s.fj s.v0 s.reg cr (f.uord.1) (f.keyord.1) (f.keyord.2.1) s.qord s.neg ap w4
  exact wa)
end Data
def Bound (a o k u r t l i b z j c:ℤ):Prop:=
 let p:=k+t
 let v:=k+u
 let d:=o+2*r+v
 let x:=2*o+4*v
 let y:=2*a+6*p
 d≤2*p∨
  ((d≤x+v-2*i+16*l-16*j/\y≤x)∨
   (d≤y+v-2*i+16*l-16*j/\x≤y/\K5I a o p v r t u l i b z j c))∨
  (x=y/\z+4*j≤p+4*l∧
   (((3*i-2*(a-i)-2*(p+3*l)-2*(2*v+8*l+a-i)-6*(l-i)≤r∧
      0≤a+o+p+2*r-8*i+8*l-8*j-4*z)∨
    8*(a+p-v+r-l+j)-4*o≤
       max (max (b+2*o) (15+4*o)) (2*(a+v-p)))∨
    4*(a+p+2*r-v)≤
     max (max (b+2*o) (7+4*o)) (2*(a+v-p))))
namespace Data
variable (d:Data)
lemma lVW (D:kA) (W:d.a=ji (D.gj 2))
   (j:∀x:L,Site d x (TN D x) (Fb D x))
   (cap:∀i,D.k i≤3)
   (c:∀x:L,uk3 D x=0\/uk3 D x=1∧
     4-3*Fb D x≤jT x d.k/\4-3*Fb D x≤jT x d.P∧
     4≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)))
   {b g:E} (F:d.Q^2=d.lam*b+ji jF*d.o^2)
   (bn:b≠0) (v:g^2=d.lam)
   (kd:rationalDerivative d.k=0) (vd:rationalDerivative d.V=0) (qd:rationalDerivative d.Q=0)
 {t:ℤ} (wn:(d.R/d.T)^4+ji jF≠0) (wc:jO ((d.R/d.T)^4+ji jF)≤t):
   Bound (jO d.a) (jO d.o) (jO d.k) (jO d.u)
    (jO d.R) (jO d.T) (D.n0+D.n1) D.n1 (jO b) (sY.denominator (D.gj 2)).natDegree D.n3 t:=by
 obtain⟨f,A⟩:∃f:E,rationalDerivative d.root=0->d.root*d.o=f^2:=by
  by_cases z:rationalDerivative d.root=0
  ·obtain⟨f,hy⟩:=(uh9 (d.root*d.o)).mp (by
    rw[TA,z,d.od,zero_mul,mul_zero,add_zero])
   exact⟨f,fun _=>hy⟩
  exact⟨0,fun h=>False.elim (z h)⟩
 let s:=ui8 D∪(support (ext d.a)∪(support (ext d.P)∪(support (ext d.V)∪
   (support (ext d.R)∪(support (ext d.aux)∪(support (ext (rationalDerivative d.root))∪(((D.gj 2).map jK).roots.toFinset∪(uqV D∪support (ext (rationalDerivative f))))))))))
 have M:=urE D s Finset.subset_union_left
 have y:=umP D s
 rw[Nat.cast_add] at y
 have N:=ujZ _ d.an s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inl h))
 have S:=ujZ _ d.pn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inl h)))
 have U:=ujZ _ d.vn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inl h))))
 have dp:jO d.P=jO d.k+jO d.T:=EU d.kn d.tn
 have dv:jO d.V=jO d.k+jO d.u:=EU d.kn d.un
 unfold Bound
 dsimp only
 rw[←dp,←dv]
 by_cases h:jO d.o+2*jO d.R+jO d.V≤2*jO d.P
 ·exact .inl h
 right
 obtain⟨q,hd⟩:=d.gN1 (lt_of_not_ge h)
 have O:=u8w D cap s (by
  intro x p
  simp only[s,Finset.mem_union]
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))))
 by_cases r:d.num=0
 ·right
  refine⟨d.hxK r,?_,?_⟩
  ·have w:((D.gj 2).map jK).roots.toFinset ⊆ s:=by
    intro x p
    simp only[s,Finset.mem_union]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))
   have wa:(∑ x∈s,ord x (ext d.a)%2)=((sY.denominator (D.gj 2)).natDegree:ℤ):=by
    rw[W,unq jK (D.gj 2) D.GV s w,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw[LD];omega
   have l:=Finset.sum_le_sum (s:=s) (fun x _=>d.mga x (j x) q r v _ (c x))
   simp only[jT,Finset.sum_add_distrib,←Finset.mul_sum,S,wa,O] at l
   linarith only[l,y]
  have sr:=ujZ _ d.rn s
   (by intro x p;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inl p)))))
  by_cases z:rationalDerivative d.root=0
  ·left
   have C:=A z
   have B:f≠0:=fun e=>mul_ne_zero d.blI d.onz (by rw[C,e,zero_pow (by decide)])
   by_cases H:rationalDerivative f=0
   ·left
    refine⟨?_,d.jeG D W j cap c q r v z B C H⟩
    have l:=Finset.sum_le_sum (s:=s) (fun x _=>(d.mla x (j x) q r v z B C).1 (adL x B H))
    simp only[jT,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,S,N,M,sr,U] at l
    linarith only[l,y]
   right
   have sd:=ujZ _ H s (by
    intro x p
    simp only[s,Finset.mem_union]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))))))
   have l:=Finset.sum_le_sum (s:=s) (fun x _=>((d.lWY x (j x) q r v _ (c x) z B C).trans
     (show jT x f-jT x f%2≤jT x (rationalDerivative f) from by
       unfold jT
       rw[←uh8]
       apply ugV x (abo B)
       rw[uh8]
       exact abo H)))
   simp only[jT,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,S,N,M,U,sd,sr,O] at l
   apply le_trans _ (d.lW1 F bn q r v C H)
   linarith only[l,y]
  right
  have sd:=ujZ _ z s
   (by intro x p;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))
  have l:=Finset.sum_le_sum (s:=s) (fun x _=>d.lvd x (j x) q r v z)
  simp only[jT,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,S,N,M,U,sd,sr,O] at l
  apply le_trans _ (d.lvm F bn q r v z)
  linarith only[l]
 left
 have J:d.aux≠0:=fun e=>r (by rw[d.cancel,e,zero_mul])
 have sh:=ujZ _ J s
  (by intro x p;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inl p))))))
 have l:=Finset.sum_le_sum (s:=s) (fun x _=>d.bound x (j x) q J _ (c x))
 simp only[jT,Finset.sum_neg_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,N,M,U,sh,O] at l
 have m:=d.nup r
 rw[d.cancel,EU J q,hd] at m
 rcases le_total (2*jO d.a+6*jO d.P) (2*jO d.o+4*jO d.V) with n|n
 ·rw[max_eq_left n] at m
  left
  exact⟨by linarith only[l,y,m],n⟩
 rw[max_eq_right n] at m
 right
 refine⟨?_,n,d.i9w D W j cap c F bn v kd vd qd wn wc q J m⟩
 linarith only[l,y,m]
end Data


def dAd (a o p v r l i j t:ℤ) (e d:Prop):Prop:=
 let c:=2*a+4*p-2*r+4*v-4*i+28*l-16*j
 let b:=o+2*r+v-2*p
 0<b/\o+2*v<a+3*p/\(2*r+2*a-t≤c → ¬ d)/\(c<b∨2*a+2*p-o-v≤t)/\(2*(a+p)+5*v+28*l-4*i-20*j<b ∨ ¬ e)

set_option maxHeartbeats 4500000
open Data
set_option maxHeartbeats 6000000 in
private lemma iVt {i l p h a v k r o c j q e w:ℤ}
 (u:i≤l) (A:l=0\/l=1) (jj:j=0\/j=1)
 (s:-3*l≤p) (z:v%2=0) (g:o%2=0) (C:(r+p)%2=0)
 (n:2*h=2*c+o-2*p) (f:i-8*l+8*j≤c)
 (B:0≤o) (t:i+8*j≤2*v+8*l+a)
 (m:4*j-4*l≤v+max 0 (-(a+2*r))) (y:-2*l≤k)
 (d:min (o+2*r) (q+2*(p-k))≤v-k)
 (b:min k (2*a+4*r)≤q+(v-k))
 (D:h-h%2≤e) (x:2*w=2*c+2*p-v)
 (jS:w-w%2≤e+r+p\/2*p+(a+p-(a+p)%2)≤e+r+p):
 2*i-14*l+8*j-2*v≤e:=by
 lia
private lemma eKA (x:L) {f:E} (b:f≠0) (a:rationalDerivative f≠0):
 jT x f-jT x f%2≤jT x (rationalDerivative f):=by
 unfold jT;rw[←uh8];apply ugV x (abo b);rw[uh8];exact abo a

private lemma f1L (d:Data) (x:L) {g H J:E} (q:jT x g=0)
 (j:g≠0) (r:J≠0) (n:rationalDerivative H≠0) (an:rationalDerivative (d.a*d.P)≠0)
 (ds:rationalDerivative H*(d.R*d.P)+g*d.P^2*rationalDerivative (d.a*d.P)=rationalDerivative J):
 let e:=jT x (rationalDerivative H)+jT x d.R+jT x d.P
 jT x J-jT x J%2≤e\/2*jT x d.P+(jT x d.a+jT x d.P-(jT x d.a+jT x d.P)%2)≤e:=by
 dsimp only
 let c:=rationalDerivative H*(d.R*d.P)
 let b:=g*d.P^2*rationalDerivative (d.a*d.P)
 have t:c≠0:=mul_ne_zero n (mul_ne_zero d.rn d.pn)
 have s:b≠0:=mul_ne_zero (mul_ne_zero j (pow_ne_zero _ d.pn)) an
 have f:jT x c=jT x (rationalDerivative H)+jT x d.R+jT x d.P:=by
  rw[show c=rationalDerivative H*(d.R*d.P) from rfl,Gf x n (mul_ne_zero d.rn d.pn),Gf x d.rn d.pn,add_assoc]
 have o:jT x b=2*jT x d.P+jT x (rationalDerivative (d.a*d.P)):=by
  unfold b
  rw[Gf x (mul_ne_zero j (pow_ne_zero _ d.pn)) an,Gf x j (pow_ne_zero _ d.pn),Mv x d.pn,q]
  norm_num
 have h:=eKA x (mul_ne_zero d.an d.pn) an
 rw[Gf x d.an d.pn] at h
 change c+b=rationalDerivative J at ds
 by_cases m:rationalDerivative J=0
 ·rw[m] at ds
  have p:c=b:=add_right_cancel (ds.trans (CharTwo.add_self_eq_zero b).symm)
  rw[p,o] at f
  right;linarith only[f,h]
 have l:=zlw x m t s ds.symm
 rcases min_le_iff.mp l.2.1 with k|k
 ·left;rw[←f];exact(eKA x r m).trans k
 ·right;linarith only[k,h,o,f]

private lemma iE6 (d:Data) (x:L) {i l j:ℤ} (s:Site d x i l)
  (OT:j=0\/j=1/\4-3*l≤jT x d.k/\4-3*l≤jT x d.P ∧
    4≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)))
  (t:2*max 0 (-(jT x d.a+2*jT x d.R))≤jT x d.k+4)
  (fr:rationalDerivative (d.R*d.P)=0)
  (T:d.den≠0) (u:d.aux≠0)
  {C O H:E} (f:C≠0) (on:O≠0) (M:H≠0)
  (Q:C^2=d.V*d.aux) (oo:O^2=d.o) (U:H*d.P=C*O)
  {g F J:E} (gn:g≠0) (r:F≠0) (B:J≠0) (W:F^2=d.V) (m:J*F=C*d.P)
  (c:rationalDerivative H≠0) (N:rationalDerivative (d.a*d.P)≠0)
  (ds:rationalDerivative H*(d.R*d.P)+g*d.P^2*rationalDerivative (d.a*d.P)=rationalDerivative J) (g0:jT x g=0):
  2*i-14*l+8*j-2*jT x d.V≤jT x (rationalDerivative H):=by
 have h:=d.bound x s T u _ OT
 have j0:j=0\/j=1:=OT.imp_right And.left
 have v:4*j-3*l≤jT x d.P:=by
  rcases OT with z|⟨z,_,v,_⟩
  ·rw[z,mul_zero,zero_sub,←neg_mul];exact s.ht
  rw[z,mul_one];exact v
 have fv:4*j-4*l≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)):=by
  rcases OT with z|⟨z,_,_,hv⟩
  ·rw[z,mul_zero,zero_sub,←neg_mul];exact s.v0
  have p:=s.lo
  clear*-z hv p
  omega
 have fj:=s.fj
 have ha:=s.ha
 have hv:i+8*j≤2*jT x d.V+8*l+jT x d.a:=by
  rcases OT with z|⟨z,_,_,e⟩
  ·rw[z,mul_zero,add_zero];exact s.hv
  have sub:=s.sub
  have p:=s.lo
  clear*-e p sub fj z
  omega
 have D:=adL x (mul_ne_zero d.rn d.pn) fr
 rw[map_mul,sC x (abo d.rn) (abo d.pn)] at D
 have w:=congrArg (fun y:E=>ord x (ext y)) U
 have e:=congrArg (fun y:E=>ord x (ext y)) Q
 have n:=congrArg (fun y:E=>ord x (ext y)) oo
 rw[map_mul,map_mul,sC x (abo M) (abo d.pn),sC x (abo f) (abo on)] at w
 rw[map_pow,map_mul,tI x (abo f),sC x (abo d.vn) (abo u)] at e
 rw[map_pow,tI x (abo on)] at n
 norm_num at n e
 have b:=aG9 d x
 have jw:2*jT x J=2*jT x C+2*jT x d.P-jT x d.V:=by
  have A:=congrArg (jT x) m
  rw[Gf x B r,Gf x f d.pn] at A
  have q:=congrArg (jT x) W
  rw[Mv x r] at q
  norm_num only[Nat.cast_ofNat] at q
  linarith only[A,q]
 have hh:2*jT x H=2*jT x C+jT x d.o-2*jT x d.P:=by
  unfold jT;clear*-w n;omega
 have S:i-8*l+8*j≤jT x C:=by
  unfold jT at h ⊢;clear*-e h;omega
 exact iVt s.sub s.lo j0 s.ht s.ev (adL x d.onz d.od) D hh S s.ho hv fv s.hk
   b.uord.1 b.keyord.1 (eKA x M c) jw (f1L d x g0 gn B c N ds)

private lemma i4N (d:Data) (D:kA) (c:∀x:L,Site d x (TN D x) (Fb D x))
   (cap:∀i,D.k i≤3)
   (b:∀x:L,uk3 D x=0\/uk3 D x=1 ∧
     4-3*Fb D x≤jT x d.k/\4-3*Fb D x≤jT x d.P ∧
     4≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)))
   (f:∀x:L,2*max 0 (-(jT x d.a+2*jT x d.R))≤jT x d.k+4)
   (w:rationalDerivative (d.R*d.P)=0)
   (s:d.den≠0) (A:d.aux≠0)
   {C O H:E} (r:C≠0) (on:O≠0) (wn:H≠0)
   (q:C^2=d.V*d.aux) (N:O^2=d.o) (t:H*d.P=C*O)
  {g F J:E} (z:g≠0) (v:F≠0) (B:J≠0) (u:F^2=d.V) (j:J*F=C*d.P)
  (e:rationalDerivative H≠0) (p:rationalDerivative (d.a*d.P)≠0)
  (ds:rationalDerivative H*(d.R*d.P)+g*d.P^2*rationalDerivative (d.a*d.P)=rationalDerivative J) (y:∀x:L,jT x g=0):
  2*(D.n1:ℤ)-14*((D.n0+D.n1:ℕ):ℤ)+8*(D.n3:ℤ)-2*jO d.V≤jO (rationalDerivative H):=by
 let S:=ui8 D ∪ (support (ext d.V) ∪ (support (ext d.P) ∪
    (uqV D ∪ support (ext (rationalDerivative H)))))
 have M:=urE D S Finset.subset_union_left
 have m:=umP D S
 rw[Nat.cast_add] at m
 have W:=ujZ _ d.vn S (by intro x h;simp only[S,Finset.mem_union];exact .inr (.inl h))
 have U:=ujZ _ d.pn S (by intro x h;simp only[S,Finset.mem_union];exact .inr (.inr (.inl h)))
 have T:=u8w D cap S (by intro x h;simp only[S,Finset.mem_union];exact .inr (.inr (.inr (.inl h))))
 have Q:=ujZ _ e S (by intro x h;simp only[S,Finset.mem_union];exact .inr (.inr (.inr (.inr h))))
 have l (x:L) (_:x∈S):
   2*TN D x-14*Fb D x+8*uk3 D x-2*jT x d.V≤jT x (rationalDerivative H):=by
  exact iE6 d x (c x) (b x) (f x) w s A r on wn q N t z v B u j e p ds (y x)
 have n:=Finset.sum_le_sum l
 simp only[jT,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,W,U,Q,M,T] at n
 clear*-n m
 omega


private lemma iLT (d:Data) (l:rationalDerivative d.k=0)
   (s:rationalDerivative d.Q=0) {g:E} (j:g^2=d.lam):
   ∃ (F O C:E),F^2=d.V/\O^2=d.o/\C^2=d.V*d.aux ∧
    C*O*d.R+g*d.a*d.P^3=C*d.P/F+d.o*d.V^2:=by
 obtain⟨O,m⟩:=(uh9 _).mp d.od
 have c:rationalDerivative d.V=0:=by
  rw[Data.V,d.rel,TA,l,ufR,TA,TA d.Q,d.od,s,uhJ,uhJ]
  ring
 obtain⟨F,b⟩:=(uh9 _).mp c
 have t:F≠0:=fun z=>d.vn (by rw[b,z];ring)
 have r:rationalDerivative d.lam=0:=by rw[←j,uhJ]
 have p:rationalDerivative d.den=0:=by
  rw[Data.den,ufR,uhJ,TA,TA d.o,d.od,uhJ,c]
  ring
 have n:rationalDerivative (d.V*d.aux)=0:=by
  rw[TA,c,Data.aux,ufR,TA,TA d.k,l,uhJ,uhJ,TA _ d.den,p,TA _ (d.P^2),uhJ,
    TA d.lam,r,uhJ]
  ring
 obtain⟨C,e⟩:=(uh9 _).mp n
 refine⟨F,O,C,b.symm,m.symm,e.symm,?_⟩
 have q:(C*O*d.R+g*d.a*d.P^3)^2=(C*d.P/F+d.o*d.V^2)^2:=by
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2,div_pow,←b]
  simp only[mul_pow,←e,←m,j]
  field_simp [d.vn]
  have f:=d.cancel
  unfold Data.num Data.den at f
  linear_combination f + (d.V*d.aux*d.o*d.R^2-d.o^2*d.V^4)*CharTwo.two_eq_zero (R:=E)
 rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with h|h
 ·exact h
 ·rw[h];exact neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero _)


private lemma iLS (d:Data) {g:E} (f:g^2=d.lam) (a:g≠0):
    jO g=0/\rationalDerivative g=0:=by
 have h:=d.ld
 rw[←f,El a] at h
 norm_num at h
 refine⟨by omega,?_⟩
 by_contra b
 have l:=ujh _ b
 let S:=support (ext (rationalDerivative g))
 have q:=ujZ _ b S (by exact le_refl _)
 have c (x:L) (_:x∈S):0≤ord x (ext (rationalDerivative g)):=by
  have e:=d.lo x
  rw[←f,map_pow,tI x (abo a)] at e
  norm_num at e
  have k:=ugV x (abo a) (by rw[uh8];exact abo b)
  rw[uh8] at k
  omega
 have j:=Finset.sum_le_sum c
 rw[Finset.sum_const_zero,q] at j
 omega


lemma iQg (d:Data) (D:kA) (M:∀x:L,Site d x (TN D x) (Fb D x))
   (cap:∀i,D.k i≤3)
   (j:∀x:L,uk3 D x=0\/uk3 D x=1 ∧
     4-3*Fb D x≤jT x d.k/\4-3*Fb D x≤jT x d.P ∧
     4≤jT x d.V+max 0 (-(jT x d.a+2*jT x d.R)))
   (wd:∀x:L,2*max 0 (-(jT x d.a+2*jT x d.R))≤jT x d.k+4)
   (kd:rationalDerivative d.k=0) (qd:rationalDerivative d.Q=0)
   (fl:rationalDerivative (d.R*d.T)=0)
   {g:E} (gl:g^2=d.lam) (t:ℤ)
   {r l:Prop}
   (we:∀ {C O H:E},d.den≠0->d.aux≠0->C≠0->O≠0->H≠0 →
     C^2=d.V*d.aux->O^2=d.o->H*d.P=C*O->rationalDerivative H=0 →
     2*jO C≤2*jO d.a+6*jO d.P-jO d.o-2*jO d.R →
     (∃Y₀:E,Y₀^2=d.o*d.V/\rationalDerivative Y₀≠0 ∧
      ∀x:L,jT x d.a+jT x d.P+jT x d.o+jT x d.V-1≤jT x H+jT x (rationalDerivative Y₀))->r)
   (wb:∀ {C O H:E},d.den≠0->d.aux≠0->C≠0->O≠0->H≠0 →
     C^2=d.V*d.aux->O^2=d.o->H*d.P=C*O->rationalDerivative H≠0 →
     2*jO C≤2*jO d.a+6*jO d.P-jO d.o-2*jO d.R →
     2*jO (rationalDerivative H)+4*jO d.R≤4*jO d.P+t →
     (∀x:L,∃w:ℤ,2*w=2*jT x C+2*jT x d.P-jT x d.V ∧
        (w-w%2≤jT x (rationalDerivative H)+jT x d.R+jT x d.P ∨
        2*jT x d.P+(jT x d.a+jT x d.P-(jT x d.a+jT x d.P)%2)≤jT x (rationalDerivative H)+jT x d.R+jT x d.P))->l)
   (gt:dAd (jO d.a) (jO d.o) (jO d.P)
     (jO d.V) (jO d.R) (D.n0+D.n1) D.n1 D.n3 t r l)
   (up:∀h:rationalDerivative (d.a*d.P)≠0,2*jO (rationalDerivative (d.a*d.P))+2*jO d.R≤2*jO d.P+t)
   (lo:∀h:rationalDerivative (d.a*d.P)≠0, -5*jO d.V-28*((D.n0+D.n1:ℕ):ℤ)+4*(D.n1:ℤ)+20*(D.n3:ℤ)≤2*jO (rationalDerivative (d.a*d.P))):
   rationalDerivative (d.a*d.P)=0:=by
 by_contra an
 unfold dAd at gt
 dsimp only at gt
 obtain⟨g1,g2,g3,g4,g5⟩:=gt
 have s:g≠0:=fun z=>d.ln (by rw[←gl,z];ring)
 obtain⟨dg,gd⟩:=iLS d gl s
 obtain⟨dn,hd⟩:=d.gN1 (by omega)
 have nn:d.num≠0:=by intro z;have a:=d.hxK z;omega
 have S:d.aux≠0:=fun e=>nn (by rw[d.cancel,e,zero_mul])
 obtain⟨F,O,C,ff,oo,cc,h⟩:=iLT d kd qd gl
 have A:F≠0:=fun e=>d.vn (by rw[←ff,e];ring)
 have on:O≠0:=fun e=>d.onz (by rw[←oo,e];ring)
 have v:C≠0:=fun e=>mul_ne_zero d.vn S (by rw[←cc,e];ring)
 let H:=C*O/d.P
 have wn:H≠0:=div_ne_zero (mul_ne_zero v on) d.pn
 have N:H*d.P=C*O:=div_mul_cancel₀ _ d.pn
 have fr:rationalDerivative (d.R*d.P)=0:=by
  rw[Data.P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,TA,kd,fl]
  ring
 have al:=lo an
 rw[Nat.cast_add] at al
 have co:=congrArg jO oo
 have cf:=congrArg jO ff
 have f:=congrArg jO cc
 rw[El on] at co
 rw[El A] at cf
 rw[El v,EU d.vn S] at f
 norm_num only[Nat.cast_ofNat] at co cf f
 have n:=d.nup nn
 rw[d.cancel,EU S dn,hd] at n
 have nc:2*jO C≤2*jO d.a+6*jO d.P-jO d.o-2*jO d.R:=by
  clear*-f g2 n
  omega
 let J:=C*d.P/F
 have jn:J≠0:=div_ne_zero (mul_ne_zero v d.pn) A
 have jd:jO J=jO C+jO d.P-jO F:=by
  unfold J;rw[ufz (mul_ne_zero v d.pn) A,EU v d.pn]
 let B:=C*O*d.R
 have c:rationalDerivative B+g*d.P^2*rationalDerivative (d.a*d.P)=rationalDerivative J:=by
  have U:=congrArg rationalDerivative h
  rw[ufR,show g*d.a*d.P^3=g*d.P^2*(d.a*d.P) by ring,TA (g*d.P^2),TA g,gd,uhJ,
     ufR,TA d.o,d.od,uhJ] at U
  simpa only[zero_mul,mul_zero,add_zero,zero_add,B,J] using U
 let b:=g*d.P^2*rationalDerivative (d.a*d.P)
 have xn:b≠0:=mul_ne_zero (mul_ne_zero s (pow_ne_zero _ d.pn)) an
 have xd:jO b=2*jO d.P+jO (rationalDerivative (d.a*d.P)):=by
  unfold b
  rw[EU (mul_ne_zero s (pow_ne_zero _ d.pn)) an,EU s (pow_ne_zero _ d.pn),El d.pn,dg]
  norm_num
 have bn:rationalDerivative B≠0:=by
  intro z
  rcases g5 with g5|W
  ·rw[z,zero_add] at c
   have m:=ujh J (by rw[←c];exact xn)
   change b=rationalDerivative J at c
   rw[←c] at m
   clear*-m al xd nc cf jd g5
   omega
  apply W
  have y:H*(d.R*d.P)=B:=by
   rw[mul_left_comm,N]
   unfold B;ring
  have ly:rationalDerivative H=0:=by
   rw[←y,TA,fr,mul_zero,add_zero] at z
   exact(mul_eq_zero.mp z).resolve_right (mul_ne_zero d.rn d.pn)
  refine we dn S v on wn cc oo N ly nc ?_
  have yn:=mul_ne_zero on A
  have yy:(O*F)^2=d.o*d.V:=by rw[mul_pow,oo,ff]
  have jy:J*(O*F)=H*d.P^2:=by
   rw[show J*(O*F)=J*F*O by ring,show J*F=C*d.P from div_mul_cancel₀ _ A,
    show C*d.P*O=C*O*d.P by ring,←N];ring
  have dy:=congrArg rationalDerivative jy
  rw[TA,TA H,ly,uhJ,zero_mul,mul_zero,add_zero] at dy
  rw[z,zero_add] at c
  change b=rationalDerivative J at c
  rw[←c] at dy
  have yd:rationalDerivative (O*F)≠0:=by
   intro h0
   rw[h0,mul_zero,add_zero] at dy
   exact mul_ne_zero xn yn dy
  refine⟨O*F,yy,yd,?_⟩
  intro x
  have ke:jT x (b*(O*F))=jT x (J*rationalDerivative (O*F)):=by
   apply congrArg (jT x)
   exact add_right_cancel (dy.trans (CharTwo.add_self_eq_zero _).symm)
  have zy:=congrArg (jT x) yy
  have zj:=congrArg (jT x) jy
  have gg:=d.lo x
  rw[←gl,map_pow,tI x (abo s)] at gg
  change (2:ℕ)*jT x g=0 at gg
  rw[Mv x yn,Gf x d.onz d.vn] at zy
  rw[Gf x jn yn,Gf x wn (pow_ne_zero _ d.pn),Mv x d.pn] at zj
  rw[Gf x xn yn,Gf x jn yd] at ke
  unfold b at ke
  rw[Gf x (mul_ne_zero s (pow_ne_zero _ d.pn)) an,Gf x s (pow_ne_zero _ d.pn),Mv x d.pn] at ke
  have ap:=zls x (mul_ne_zero d.an d.pn) an
  rw[Gf x d.an d.pn] at ap
  norm_num only[Nat.cast_ofNat] at gg zj zy ke
  clear*-ke gg zy zj ap
  omega
 have hi:jO (rationalDerivative B)≤max (jO b) (jO J):=by
  change rationalDerivative B+b=rationalDerivative J at c
  by_cases q:rationalDerivative J=0
  ·rw[q] at c
   have u:rationalDerivative B=b:=add_right_cancel (c.trans (CharTwo.add_self_eq_zero b).symm)
   rw[u];exact le_max_left _ _
  have u:b+rationalDerivative J=rationalDerivative B:=by
   rw[←c,add_comm b,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have w:=ukm (show b+rationalDerivative J≠0 by rw[u];exact bn)
  rw[u] at w
  have z:=ujh J q
  clear*-z w
  omega
 have U:rationalDerivative H*(d.R*d.P)=rationalDerivative B:=by
  have y:H*(d.R*d.P)=B:=by
   rw[mul_left_comm,N]
   unfold B;ring
  rw[←y,TA,fr]
  ring
 have W:rationalDerivative H≠0:=fun z=>bn (by rw[←U,z,zero_mul])
 have wa:=congrArg jO U
 rw[EU W (mul_ne_zero d.rn d.pn),EU d.rn d.pn] at wa
 have wc:J*F=C*d.P:=div_mul_cancel₀ _ A
 have g0 (x:L):jT x g=0:=by
  have h:=d.lo x
  rw[←gl,map_pow,tI x (abo s)] at h
  unfold jT;omega
 rw[←U] at c
 have wl:=i4N d D M cap j wd fr dn S v on wn cc oo N s A jn ff wc W an c g0
 rw[Nat.cast_add] at wl
 have wf:=up an
 have p:2*jO (rationalDerivative H)+4*jO d.R≤4*jO d.P+t:=by
  clear*-wa wl wf hi nc cf jd xd g4
  omega
 apply g3
 ·clear*-p wl;omega
 refine wb dn S v on wn cc oo N W nc p ?_
 intro x
 refine⟨jT x J,?_,f1L d x (g0 x) s jn W an c⟩
 have jf:=congrArg (jT x) wc
 rw[Gf x jn A,Gf x v d.pn] at jf
 have vf:=congrArg (jT x) ff
 rw[Mv x A] at vf
 norm_num only[Nat.cast_ofNat] at vf
 linarith only[jf,vf]


