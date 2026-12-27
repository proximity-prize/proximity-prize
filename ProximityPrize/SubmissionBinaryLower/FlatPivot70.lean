import ProximityPrize.SubmissionBinaryLower.FlatLeading6430
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Flat70
open B6407ExteriorNative
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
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
theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
theorem sum_extension (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=spatialDegree u:=by
 rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact spatialDegree_extend jK u un
theorem Mn:planeMap Ndom≠0:=nz _ (fun z => by
 have h:=locator_degree
 rw[z,natDegree_zero] at h
 omega)

structure Data where
 a : E
 Q : E
 o : E
 k : E
 u : E
 R : E
 T : E
 lam : E
 an : a≠0
 qn : Q≠0
 onz : o≠0
 kn : k≠0
 un : u≠0
 rn : R≠0
 tn : T≠0
 ln : lam≠0
 lo : ∀x:L,ord x (ext lam)=0
 ld : spatialDegree lam=0
 rel : u=o*R^2+Q*T^2
 key : Q*u=k+lam*a^2*R^4
 od : rationalDerivative o=0

namespace Data
variable (d:Data)
noncomputable def P:E:=d.k*d.T
noncomputable def V:E:=d.k*d.u
noncomputable def den:E:=d.P^2+d.o*d.R^2*d.V
noncomputable def num:E:=d.o^2*d.V^4+d.lam*d.a^2*d.P^6
noncomputable def aux:E:=d.k*d.o^2*d.V^2+d.lam*d.a^2*d.P^2*d.den

theorem pn:d.P≠0:=mul_ne_zero d.kn d.tn
theorem vn:d.V≠0:=mul_ne_zero d.kn d.un

theorem pivot:d.V^2+d.lam*d.a^2*d.R^4*d.P^2=d.k*d.den:=by
 unfold den P V
 have e:=congrArg (·*d.u) d.rel
 have h:d.u^2=d.o*d.R^2*d.u+(d.k+d.lam*d.a^2*d.R^4)*d.T^2:=by
  rw[← d.key];linear_combination e
 linear_combination d.k^2*h + (d.k^2*d.lam*d.a^2*d.R^4*d.T^2)*CharTwo.two_eq_zero (R:=E)

theorem cancel:d.num=d.aux*d.den:=by
 have h:=d.pivot
 unfold aux num
 rw[add_mul,show d.k*d.o^2*d.V^2*d.den=d.o^2*d.V^2*(d.k*d.den) by ring,←h]
 unfold den
 rw[show d.lam*d.a^2*d.P^2*(d.P^2+d.o*d.R^2*d.V)*(d.P^2+d.o*d.R^2*d.V)=
    d.lam*d.a^2*d.P^2*(d.P^2+d.o*d.R^2*d.V)^2 by ring,add_pow_char _ _ 2]
 linear_combination -(d.o^2*d.V^2*d.lam*d.a^2*d.R^4*d.P^2)*CharTwo.two_eq_zero (R:=E)
end Data

theorem cost70 {a q o k u r t i l:ℤ}
  (lo:l=0∨l=1) (one:i=0∨i=1) (sub:i≤l)
  (ha:0≤a) (hq:0≤q) (ho:0≤o) (hk:-2*l≤k)
  (ek:k%2=0) (ev:(k+u)%2=0)
  (ht:-3*l≤k+t) (hv:i≤2*(k+u)+8*l+a)
  (fj:2*max 0 (-(a+2*r))≤a-a%2+2*l)
  (v0:-4*l≤k+u+max 0 (-(a+2*r)))
  (oq:min u (q+2*t)≤o+2*r)
  (qu:min k (2*a+4*r)≤q+u)
  (keep:a≤2*o+2) (eo:o%2=0):
  2*i-16*l-(k+u)≤k+2*o+2*(k+u) ∧ 2*i-16*l-(k+u)≤2*a+4*(k+t) ∧
  2*i-16*l-(k+u)≤2*a+2*(k+t)+o+2*r+(k+u):=by
 constructor
 ·by_cases x:-4*l≤k+u
  ·omega
  have h:a+2*r<0:=by omega
  by_cases g:k≤2*a+4*r <;> by_cases s:u≤q+2*t <;> omega
 constructor <;> omega

theorem costThree72 {a q o k u r t i l:ℤ}
  (lo:l=0∨l=1) (one:i=0∨i=1) (sub:i≤l)
  (ha:0≤a) (hq:0≤q) (ho:0≤o) (hk:4-3*l≤k)
  (ek:k%2=0) (ev:(k+u)%2=0)
  (ht:4-3*l≤k+t) (hv:i≤2*(k+u)+8*l+a)
  (fj:2*max 0 (-(a+2*r))≤a-a%2+2*l)
  (v0:4≤k+u+max 0 (-(a+2*r)))
  (oq:min u (q+2*t)≤o+2*r)
  (qu:min k (2*a+4*r)≤q+u)
  (keep:a≤2*o+2) (eo:o%2=0):
  2*i-16*l+16-(k+u)≤k+2*o+2*(k+u) ∧ 2*i-16*l+16-(k+u)≤2*a+4*(k+t) ∧
  2*i-16*l+16-(k+u)≤2*a+2*(k+t)+o+2*r+(k+u) :=by
 constructor
 ·by_cases x:4≤k+u
  ·omega
  have h:a+2*r<0:=by omega
  by_cases g:k≤2*a+4*r <;> by_cases s:u≤q+2*t <;> omega
 constructor <;> omega

theorem halfParity72 {y a o v p r w i l:ℤ}
  (lo:l=0∨l=1) (one:i=0∨i=1) (sub:i≤l)
  (ha:0≤a) (ho:0≤o) (eo:o%2=0) (ev:v%2=0)
  (ht:-3*l≤p) (hv:i≤2*v+8*l+a)
  (fj:2*max 0 (-(a+2*r))≤a-a%2+2*l)
  (v0:-4*l≤v+max 0 (-(a+2*r)))
  (reg:i=1→a=1→v= -4→0≤r)
  (rel:o+2*v=a+3*p)
  (deg:w=2*a+3*r+p-v)
  (ww:min 0 (a+v-p)≤2*w) (dy:2*y=w+o) (we:w%2=0):
  (y%2=0→3*i-2*(a-i)-2*(p+3*l)-2*(2*v+8*l+a-i)-6*(l-i)≤r) ∧
  2*i-(a-i)-(p+3*l)-(2*v+8*l+a-i)-4*(l-i)≤y-y%2:=by
 have nonneg:0≤y:=by
  clear * - lo sub ha ho hv ww rel dy one
  rcases le_total 0 (a+v-p) with h|h
  ·rw[min_eq_left h] at ww;omega
  rw[min_eq_right h] at ww
  have hl:l≤1:=by omega
  have hi:0≤ i:=by omega
  have b: -4≤12*y:=by linarith only [rel,ww,dy,ha,ho,hv,hi,hl]
  omega
 have rr: -a-l≤ r:=by clear * - fj ha lo;omega
 rcases one with rfl|rfl
 ·clear * - nonneg rr hv ht ha lo
  constructor <;> omega
 have eq:l=1:=by omega
 subst l
 by_cases tight:a=1 ∧ v= -4
 ·obtain ⟨rfl,rfl⟩:=tight
  have hh:=reg rfl rfl rfl
  clear * - hh ht ho rel deg dy nonneg we
  constructor <;> omega
 have strong:5≤2*(p+3)+2*(2*v+8+a-1)+a:=by
  clear * - ha ev ht hv rel ho eo tight
  by_cases big:6≤a
  ·omega
  have par:(a+p)%2=0:=by omega
  clear rel eo ho o
  by_cases p3:p= -3
  ·subst p
   interval_cases a <;> omega
  omega
 clear * - strong nonneg rr ha fj
 constructor <;> omega

theorem parity70 {a o v p r w i l:ℤ}
  (lo:l=0∨l=1) (one:i=0∨i=1) (sub:i≤l)
  (ha:0≤a) (ho:0≤o) (eo:o%2=0) (ev:v%2=0)
  (ht:-3*l≤p) (hv:i≤2*v+8*l+a)
  (fj:2*max 0 (-(a+2*r))≤a-a%2+2*l)
  (v0:-4*l≤v+max 0 (-(a+2*r)))
  (reg:i=1→a=1→v= -4→0≤r)
  (rel:o+2*v=a+3*p)
  (deg:w=2*a+3*r+p-v)
  (ww:min 0 (a+v-p)≤2*w):
  (w%2=0→2*i-2*(l-i)-a-2*(p+3*l)≤r) ∧
  4*i-(a-i)-2*(p+3*l)-(2*v+8*l+a-i)≤2*(w-w%2):=by
 rcases one with rfl|rfl
 ·constructor <;> omega
 have eq:l=1:=by omega
 subst l
 by_cases small:a=1
 ·subst a
  by_cases tight:v= -4
  ·have h:=reg rfl rfl tight
   constructor <;> omega
  constructor <;> omega
 constructor <;> omega

theorem en70 {z:E} (h:z≠0):ext z≠0:=(_root_.map_ne_zero ext).mpr h

theorem oa (x:L) {a b c:G} (cn:c≠0) (eq:c=a+b):
 min (ord x a) (ord x b) ≤ ord x c:=by
 rw[eq] at cn ⊢
 exact general_ord_add_lower x cn (.inr le_rfl) (.inr le_rfl)

theorem even70 (x:L) {z:E} (hn:z≠0) (hd:rationalDerivative z=0):
 ord x (ext z)%2=0:=by
 apply Companion32.flat_order (en70 hn)
 rw[rationalDerivative_extend,hd,map_zero]

namespace Data
variable (d:Data)
noncomputable def atX (x:L) (v:E):ℤ:=ord x (ext v)
structure Site (d:Data) (x:L) (i l:ℤ):Prop where
 lo:l=0∨l=1
 one:i=0∨i=1
 sub:i≤l
 ha:0≤atX x d.a
 hq:0≤atX x d.Q
 ho:0≤atX x d.o
 keep71:atX x d.a≤2*atX x d.o+2
 ek:atX x d.k%2=0
 ev:atX x d.V%2=0
 hk:-2*l≤atX x d.k
 ht:-3*l≤atX x d.P
 hv:i≤2*atX x d.V+8*l+atX x d.a
 fj:2*max 0 (-(atX x d.a+2*atX x d.R))≤atX x d.a-atX x d.a%2+2*l
 v0:-4*l≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R))
 reg:i=1→atX x d.a=1→atX x d.V= -4→0≤atX x d.R

theorem atV (x:L):atX x d.V=atX x d.k+atX x d.u:=by
 unfold V atX;rw[map_mul,ord_mul x (en70 d.kn) (en70 d.un)]
theorem atP (x:L):atX x d.P=atX x d.k+atX x d.T:=by
 unfold P atX;rw[map_mul,ord_mul x (en70 d.kn) (en70 d.tn)]

theorem bound (x:L) {i l:ℤ} (s:Site d x i l) (dn:d.den≠0) (hn:d.aux≠0)
  (j:ℤ) (credit:j=0 ∨ j=1 ∧ 4-3*l≤atX x d.k ∧ 4-3*l≤atX x d.P ∧
    4≤atX x d.V+max 0 (-(atX x d.a+2*atX x d.R))):
  2*i-16*l+16*j-atX x d.V≤atX x d.aux:=by
 have an:=en70 d.an;have kn:=en70 d.kn;have un:=en70 d.un
 have qn:=en70 d.qn;have rn:=en70 d.rn;have tn:=en70 d.tn
 have ln:=en70 d.ln;have onz:=en70 d.onz;have pn:=en70 d.pn;have vn:=en70 d.vn
 have dr:=en70 dn
 have o1:=oa x (mul_ne_zero onz (pow_ne_zero 2 rn)) (a:=ext d.u) (b:=ext d.Q*(ext d.T)^2) (by
  rw[d.rel,map_add,map_mul,map_mul,map_pow,map_pow,add_assoc,CharTwo.add_self_eq_zero,add_zero])
 have o2:=oa x (mul_ne_zero qn un) (a:=ext d.k) (b:=ext d.lam*(ext d.a)^2*(ext d.R)^4) (by
  rw[←map_mul,d.key,map_add,map_mul,map_mul,map_pow,map_pow])
 rw[ord_mul x onz (pow_ne_zero _ rn),ord_pow x rn,ord_mul x qn (pow_ne_zero _ tn),ord_pow x tn] at o1
 rw[ord_mul x qn un,ord_mul x (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ rn),
    ord_pow x rn,ord_mul x ln (pow_ne_zero _ an),ord_pow x an,d.lo] at o2
 norm_num only [Nat.cast_ofNat,zero_add] at o1 o2
 have h : 2*i-16*l+16*j-((atX x d.k)+(atX x d.u))≤(atX x d.k)+2*(atX x d.o)+2*((atX x d.k)+(atX x d.u)) ∧ 2*i-16*l+16*j-((atX x d.k)+(atX x d.u))≤2*(atX x d.a)+4*((atX x d.k)+(atX x d.T)) ∧
  2*i-16*l+16*j-((atX x d.k)+(atX x d.u))≤2*(atX x d.a)+2*((atX x d.k)+(atX x d.T))+(atX x d.o)+2*(atX x d.R)+((atX x d.k)+(atX x d.u)) :=by
  rcases credit with h0|⟨h1,hk,hp,hv⟩
  ·rw[h0,mul_zero,add_zero]
   exact cost70 (u:=atX x d.u) (t:=atX x d.T) s.lo s.one s.sub s.ha s.hq s.ho s.hk s.ek
      (by rw[←d.atV];exact s.ev) (by rw[←d.atP];exact s.ht)
      (by rw[←d.atV];exact s.hv) s.fj (by rw[←d.atV];exact s.v0) o1 o2 s.keep71 (even70 x d.onz d.od)
  rw[h1,mul_one]
  exact costThree72 (u:=atX x d.u) (t:=atX x d.T) s.lo s.one s.sub s.ha s.hq s.ho hk s.ek
      (by rw[←d.atV];exact s.ev) (by rw[←d.atP];exact hp)
      (by rw[←d.atV];exact s.hv) s.fj (by rw[←d.atV];exact hv) o1 o2 s.keep71 (even70 x d.onz d.od)
 have hD:=oa x dr (a:=(ext d.P)^2) (b:=ext d.o*(ext d.R)^2*ext d.V)
  (by unfold den;rw[map_add,map_pow,map_mul,map_mul,map_pow])
 rw[ord_pow x pn,ord_mul x (mul_ne_zero onz (pow_ne_zero _ rn)) vn,
  ord_mul x onz (pow_ne_zero _ rn),ord_pow x rn] at hD
 have hA:=oa x (en70 hn) (a:=ext d.k*(ext d.o)^2*(ext d.V)^2)
    (b:=ext d.lam*(ext d.a)^2*(ext d.P)^2*ext d.den)
    (by unfold aux;simp only[map_add,map_pow,map_mul])
 rw[ord_mul x (mul_ne_zero kn (pow_ne_zero _ onz)) (pow_ne_zero _ vn),
    ord_mul x kn (pow_ne_zero _ onz),ord_pow x onz,ord_pow x vn,
    ord_mul x (mul_ne_zero (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ pn)) dr,
    ord_mul x (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ pn),
    ord_mul x ln (pow_ne_zero _ an),ord_pow x an,ord_pow x pn,d.lo] at hA
 have pp:=d.atP x
 have vv:=d.atV x
 clear * - h hD hA pp vv
 unfold atX at *
 norm_num at hD hA
 omega
end Data
namespace Data
variable (d:Data)

theorem sqeq (a b:E) (h:a^2+b^2=0):a=b:=by
 have f:(a+b)^2=0:=by rw[add_pow_char _ _ 2,h]
 have e:=eq_zero_of_pow_eq_zero f
 calc
  a=a+(b+b):=by rw[CharTwo.add_self_eq_zero,add_zero]
  _=b:=by rw[←add_assoc,e,zero_add]

theorem spec (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam):
    d.o*d.V^2=g*d.a*d.P^3 ∧
    (d.lam*d.a^2*d.R^3*d.P/d.V)^2=d.Q*d.o+g*d.a*d.V/d.P:=by
 have r:d.o*d.V^2=g*d.a*d.P^3:=by
  apply sqeq
  unfold num at nn
  rw[mul_pow,mul_pow,mul_pow,gl,←pow_mul,←pow_mul];exact nn
 refine ⟨r,?_⟩
 have cp:d.V^2*d.den=d.k*d.P^4:=by
  apply mul_right_cancel₀ dn
  calc
   _=d.V^2*d.den^2:=by ring
   _=d.P^4*(d.V^2+d.lam*d.a^2*d.R^4*d.P^2):=by
    unfold den
    rw[add_pow_char _ _ 2,←gl]
    linear_combination (d.o*d.V^2+g*d.a*d.P^3)*d.R^4*r
   _=d.k*d.P^4*d.den:=by rw[d.pivot];ring
 have eq:d.k*d.P^2=d.V^2+g*d.a*d.R^2*d.P*d.V:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 d.pn)
  unfold den at cp
  linear_combination -cp + (d.R^2*d.V)*r
 let yy:=g*d.a*d.R^2
 have id:d.Q*d.V=d.k*(d.k+yy^2):=by
  unfold V yy
  rw[mul_pow,mul_pow,gl,←pow_mul,←d.key];ring
 have e1:d.Q*d.o*d.V^3=g*d.a*d.P^3*(d.k*(d.k+yy^2)):=by
  rw[←id,←r];ring
 have e2:(d.k*d.P^2)*(d.k*d.P^2+(yy*d.P)^2)=d.V^4+(yy*d.P)^3*d.V:=by
  rw[eq];change (d.V^2+yy*d.P*d.V)*(d.V^2+yy*d.P*d.V+(yy*d.P)^2)=_
  linear_combination (yy*d.P*d.V^3+yy^2*d.P^2*d.V^2)*CharTwo.two_eq_zero (R:=E)
 have e3:d.Q*d.o*d.V^3*d.P=g*d.a*(d.V^4+(yy*d.P)^3*d.V):=by
  rw[←e2,e1];ring
 rw[div_pow]
 have hh:=d.vn
 have hh2:=d.pn
 field_simp
 unfold yy at e3
 rw[←gl]
 apply mul_right_cancel₀ d.vn
 linear_combination -e3 - (g*d.a*d.V^4)*CharTwo.two_eq_zero (R:=E)
end Data
namespace Data
variable (d:Data)
noncomputable def root:E:=d.lam*d.a^2*d.R^3*d.P/d.V
theorem nzroot:d.root≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero
 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.rn)) d.pn) d.vn

theorem local_root (x:L) {i l:ℤ} (s:Site d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam):
  atX x d.a%2≤atX x d.P+4*l ∧
  (atX x d.root%2=0→2*i-2*(l-i)-atX x d.a-2*(atX x d.P+3*l)≤atX x d.R) ∧
  4*i-(atX x d.a-i)-2*(atX x d.P+3*l)-(2*atX x d.V+8*l+atX x d.a-i)≤
      2*(atX x d.root-atX x d.root%2):=by
 obtain ⟨r,eq⟩:=d.spec dn nn gl
 have gn:g≠0:=fun e=>d.ln (by rw[←gl,e];simp)
 have gx:=en70 gn;have ax:=en70 d.an;have vx:=en70 d.vn;have px:=en70 d.pn
 have ox:=en70 d.onz;have rx:=en70 d.rn;have lx:=en70 d.ln
 have go:ord x (ext g)=0:=by
  have gg:=d.lo x
  rw[←gl,map_pow,ord_pow x gx] at gg;omega
 have rel:=congrArg (fun u=>ord x (ext u)) r
 rw[map_mul,map_pow,map_mul,map_mul,map_pow,ord_mul x ox (pow_ne_zero _ vx),ord_pow x vx,
  ord_mul x (mul_ne_zero gx ax) (pow_ne_zero _ px),ord_mul x gx ax,ord_pow x px,go] at rel
 norm_num at rel
 have ww:=oa x (pow_ne_zero 2 (en70 d.nzroot)) (a:=ext d.Q*ext d.o)
    (b:=ext g*ext d.a*ext d.V/ext d.P)
    (by rw[←map_pow];unfold root;rw[eq,map_add,map_mul,map_div₀,map_mul,map_mul])
 rw[ord_pow x (en70 d.nzroot),ord_mul x (en70 d.qn) ox,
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
 constructor
 ·have hp:=s.ht
  have eo:=even70 x d.onz d.od
  have lo:=s.lo
  clear * - rel hp eo lo
  unfold atX at *
  omega
 apply parity70 s.lo s.one s.sub s.ha s.ho (even70 x d.onz d.od) s.ev s.ht s.hv s.fj s.v0 s.reg rel h
 have hq:=s.hq;have ho:=s.ho
 clear * - ww hq ho
 unfold atX at *
 omega

theorem root_bounds72 (x:L) {i l:ℤ} (s:Site d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam)
   (z:rationalDerivative d.root=0) {y₀:E} (yn:y₀≠0) (ys:d.root*d.o=y₀^2):
  (atX x y₀%2=0→3*i-2*(atX x d.a-i)-2*(atX x d.P+3*l)-
    2*(2*atX x d.V+8*l+atX x d.a-i)-6*(l-i)≤atX x d.R) ∧
  2*i-(atX x d.a-i)-(atX x d.P+3*l)-(2*atX x d.V+8*l+atX x d.a-i)-4*(l-i)≤
   atX x y₀-atX x y₀%2:=by
 obtain ⟨r,eq⟩:=d.spec dn nn gl
 have gn:g≠0:=fun e=>d.ln (by rw[←gl,e];simp)
 have gx:=en70 gn;have ax:=en70 d.an;have vx:=en70 d.vn;have px:=en70 d.pn
 have ox:=en70 d.onz;have rx:=en70 d.rn;have lx:=en70 d.ln
 have go:ord x (ext g)=0:=by
  have gg:=d.lo x
  rw[←gl,map_pow,ord_pow x gx] at gg;omega
 have rel:=congrArg (fun u=>ord x (ext u)) r
 rw[map_mul,map_pow,map_mul,map_mul,map_pow,ord_mul x ox (pow_ne_zero _ vx),ord_pow x vx,
  ord_mul x (mul_ne_zero gx ax) (pow_ne_zero _ px),ord_mul x gx ax,ord_pow x px,go] at rel
 norm_num at rel
 have ww:=oa x (pow_ne_zero 2 (en70 d.nzroot)) (a:=ext d.Q*ext d.o)
    (b:=ext g*ext d.a*ext d.V/ext d.P)
    (by rw[←map_pow];unfold root;rw[eq,map_add,map_mul,map_div₀,map_mul,map_mul])
 rw[ord_pow x (en70 d.nzroot),ord_mul x (en70 d.qn) ox,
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
 have dy:2*atX x y₀=atX x d.root+atX x d.o:=by
  unfold atX
  rw[←ord_mul x (en70 d.nzroot) ox,←map_mul,ys,map_pow,ord_pow x (en70 yn)]
  norm_num
 apply halfParity72 s.lo s.one s.sub s.ha s.ho (even70 x d.onz d.od) s.ev s.ht s.hv s.fj s.v0 s.reg rel h _ dy (even70 x d.nzroot z)
 have hq:=s.hq;have ho:=s.ho
 clear * - ww hq ho
 unfold atX at *
 omega

theorem simple (x:L) {i l:ℤ} (s:Site d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam) (z:rationalDerivative d.root=0):
   2*i-2*(l-i)-atX x d.a-2*(atX x d.P+3*l)≤atX x d.R:=
 (d.local_root x s dn nn gl).2.1 (even70 x d.nzroot z)

theorem ramified (x:L) {i l:ℤ} (s:Site d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam) (z:rationalDerivative d.root≠0):
   4*i-(atX x d.a-i)-2*(atX x d.P+3*l)-(2*atX x d.V+8*l+atX x d.a-i)≤
     2*atX x (rationalDerivative d.root):=by
 apply (d.local_root x s dn nn gl).2.2.trans
 apply mul_le_mul_of_nonneg_left _ (by decide)
 unfold atX
 rw[←rationalDerivative_extend]
 apply rational_derivative_lower_order x (en70 d.nzroot)
 rw[rationalDerivative_extend]
 exact en70 z
end Data

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Flat70
