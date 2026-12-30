import ProximityPrize.SubmissionBinaryLower.FlatLeading6430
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
lemma nz (p:K[X])(a:p≠0):planeMap p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
lemma ujZ (u:E)(un:u≠0)(s:Finset L)(h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=spatialDegree u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)];exact uec jK u un
lemma Mn:planeMap Ndom≠0:=nz _ (fun z=>by
 have h:=udu;rw[z,natDegree_zero] at h;omega)
structure Data where
 a:E
 Q:E
 o:E
 k:E
 u:E
 R:E
 T:E
 lam:E
 an : a≠0
 qn:Q≠0
 onz : o≠0
 kn : k≠0
 un : u≠0
 rn:R≠0
 tn:T≠0
 ln : lam≠0
 lo : ∀x:L,ord x (ext lam)=0
 ld : spatialDegree lam=0
 rel : u=o*R^2+Q*T^2
 key:Q*u=k+lam*a^2*R^4
 od : rationalDerivative o=0
namespace Data
variable (d:Data)
noncomputable def P:E:=d.k*d.T
noncomputable def V:E:=d.k*d.u
noncomputable def den:E:=d.P^2+d.o*d.R^2*d.V
noncomputable def num:E:=d.o^2*d.V^4+d.lam*d.a^2*d.P^6
noncomputable def aux:E:=d.k*d.o^2*d.V^2+d.lam*d.a^2*d.P^2*d.den
lemma pn:d.P≠0:=mul_ne_zero d.kn d.tn
lemma vn:d.V≠0:=mul_ne_zero d.kn d.un
lemma pivot:d.V^2+d.lam*d.a^2*d.R^4*d.P^2=d.k*d.den:=by
 unfold den P V
 have e:=congrArg (·*d.u) d.rel
 have h:d.u^2=d.o*d.R^2*d.u+(d.k+d.lam*d.a^2*d.R^4)*d.T^2:=by
  rw[<- d.key];linear_combination e
 linear_combination d.k^2*h + (d.k^2*d.lam*d.a^2*d.R^4*d.T^2)*CharTwo.two_eq_zero (R:=E)
lemma cancel:d.num=d.aux*d.den:=by
 have h:=d.pivot;unfold aux num;rw[add_mul,show d.k*d.o^2*d.V^2*d.den=d.o^2*d.V^2*(d.k*d.den) by ring,<-h]
 unfold den
 rw[show d.lam*d.a^2*d.P^2*(d.P^2+d.o*d.R^2*d.V)*(d.P^2+d.o*d.R^2*d.V)=
    d.lam*d.a^2*d.P^2*(d.P^2+d.o*d.R^2*d.V)^2 by ring,add_pow_char _ _ 2]
 linear_combination -(d.o^2*d.V^2*d.lam*d.a^2*d.R^4*d.P^2)*CharTwo.two_eq_zero (R:=E)
end Data
lemma cost70 {a q o k u r t i l:ℤ}(lo:l=0\/l=1)(c:i=0\/i=1)(d:i<=l)(n:0<=a)(w:0<=q)(v:0<=o)(p:-2*l<=k)(e:k%2=0)(j:(k+u)%2=0)(y:-3*l<=k+t)(z:i<=2*(k+u)+8*l+a)(m:2*max 0 (-(a+2*r))<=a-a%2+2*l)(v0:-4*l<=k+u+max 0 (-(a+2*r)))(oq:min u (q+2*t)<=o+2*r)(qu:min k (2*a+4*r)<=q+u)(b:a<=2*o+2)(f:o%2=0):
  2*i-16*l-(k+u)<=k+2*o+2*(k+u) /\ 2*i-16*l-(k+u)<=2*a+4*(k+t) /\
  2*i-16*l-(k+u)<=2*a+2*(k+t)+o+2*r+(k+u):=by
 constructor
 .by_cases x:-4*l<=k+u
  .omega
  have h:a+2*r<0:=by omega
  by_cases g:k<=2*a+4*r <;> by_cases s:u<=q+2*t <;> omega
 constructor <;> omega
lemma uBh7 {a q o k u r t i l:ℤ}(lo:l=0\/l=1)(c:i=0\/i=1)(d:i<=l)(n:0<=a)(w:0<=q)(v:0<=o)(p:4-3*l<=k)(e:k%2=0)(j:(k+u)%2=0)(y:4-3*l<=k+t)(z:i<=2*(k+u)+8*l+a)(m:2*max 0 (-(a+2*r))<=a-a%2+2*l)(v0:4<=k+u+max 0 (-(a+2*r)))(oq:min u (q+2*t)<=o+2*r)(qu:min k (2*a+4*r)<=q+u)(b:a<=2*o+2)(f:o%2=0):
  2*i-16*l+16-(k+u)<=k+2*o+2*(k+u) /\ 2*i-16*l+16-(k+u)<=2*a+4*(k+t) /\
  2*i-16*l+16-(k+u)<=2*a+2*(k+t)+o+2*r+(k+u):=by
 constructor
 .by_cases x:4<=k+u
  .omega
  have h:a+2*r<0:=by omega
  by_cases g:k<=2*a+4*r <;> by_cases s:u<=q+2*t <;> omega
 constructor <;> omega
lemma uCNP {y a o v p r w i l:ℤ}(m:l=0\/l=1)(q:i=0\/i=1)(ab:i<=l)(c:0<=a)(e:0<=o)(s:o%2=0)(ev:v%2=0)(k:-3*l<=p)(f:i<=2*v+8*l+a)(t:2*max 0 (-(a+2*r))<=a-a%2+2*l)(v0:-4*l<=v+max 0 (-(a+2*r)))(aa:i=1→a=1->v= -4->0<=r)(d:o+2*v=a+3*p)(deg:w=2*a+3*r+p-v)(g:min 0 (a+v-p)<=2*w)(dy:2*y=w+o)(we:w%2=0):
  (y%2=0->3*i-2*(a-i)-2*(p+3*l)-2*(2*v+8*l+a-i)-6*(l-i)<=r) /\
  2*i-(a-i)-(p+3*l)-(2*v+8*l+a-i)-4*(l-i)<=y-y%2:=by
 have j:0<=y:=by
  clear*-m ab c e f g d dy q;obtain h|h:=le_total 0 (a+v-p)
  .rw[min_eq_left h] at g;omega
  rw[min_eq_right h] at g;have hl:l<=1:=by omega
  have hi:0<= i:=by omega
  have b: -4<=12*y:=by linarith only[d,g,dy,c,e,f,hi,hl]
  omega
 have x: -a-l<= r:=by clear*-t c m;omega
 rcases q with rfl|rfl
 .clear*-j x f k c m
  constructor <;> omega
 have eq:l=1:=by omega
 subst l
 by_cases n:a=1 /\ v= -4
 .obtain ⟨rfl,rfl⟩:=n
  have hh:=aa rfl rfl rfl;clear*-hh k e d deg dy j we;constructor <;> omega
 have z:5<=2*(p+3)+2*(2*v+8+a-1)+a:=by
  clear*-c ev k f d e s n
  by_cases big:6<=a
  .omega
  have ac:(a+p)%2=0:=by omega
  clear d s e o
  by_cases p3:p= -3
  .subst p
   interval_cases a <;> omega
  omega
 clear*-z j x c t;constructor <;> omega
lemma uAjZ {a o v p r w i l:ℤ}(y:l=0\/l=1)(c:i=0\/i=1)(g:i<=l)(q:0<=a)(s:0<=o)(j:o%2=0)(m:v%2=0)(t:-3*l<=p)(x:i<=2*v+8*l+a)(n:2*max 0 (-(a+2*r))<=a-a%2+2*l)(z:-4*l<=v+max 0 (-(a+2*r)))(d:i=1→a=1->v= -4->0<=r)(f:o+2*v=a+3*p)(deg:w=2*a+3*r+p-v)(ww:min 0 (a+v-p)<=2*w):
  (w%2=0->2*i-2*(l-i)-a-2*(p+3*l)<=r) /\
  4*i-(a-i)-2*(p+3*l)-(2*v+8*l+a-i)<=2*(w-w%2):=by
 rcases c with rfl|rfl
 .constructor <;> omega
 have k:l=1:=by omega
 subst l
 by_cases e:a=1
 .subst a
  by_cases b:v= -4
  .have h:=d rfl rfl b
   constructor <;> omega
  constructor <;> omega
 constructor <;> omega
lemma en70 {z:E}(h:z≠0):ext z≠0:=(_root_.map_ne_zero ext).mpr h
lemma oa (x:L) {a b c:G}(d:c≠0)(e:c=a+b):
 min (ord x a) (ord x b) <= ord x c:=by
 rw[e] at d ⊢;exact uhn x d (.inr le_rfl) (.inr le_rfl)
lemma even70 (x:L) {z:E}(b:z≠0)(a:rationalDerivative z=0):
 ord x (ext z)%2=0:=by
 apply ucs.flat_order (en70 b);rw[uh8,a,map_zero]
namespace Data
variable (d:Data)
noncomputable def atX (x:L)(v:E):ℤ:=ord x (ext v)
structure Site (d:Data)(x:L)(i l:ℤ):Prop where
 lo:l=0\/l=1
 one:i=0\/i=1
 sub:i<=l
 ha:0<=atX x d.a
 hq:0<=atX x d.Q
 ho:0<=atX x d.o
 keep71:atX x d.a<=2*atX x d.o+2
 ek:atX x d.k%2=0
 ev:atX x d.V%2=0
 hk:-2*l<=atX x d.k
 ht:-3*l<=atX x d.P
 hv:i<=2*atX x d.V+8*l+atX x d.a
 fj:2*max 0 (-(atX x d.a+2*atX x d.R))<=atX x d.a-atX x d.a%2+2*l
 v0:-4*l<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R))
 reg:i=1->atX x d.a=1->atX x d.V= -4->0<=atX x d.R
 qord:atX x d.a-atX x d.a%2<=2*atX x d.Q
 neg:i=1->atX x d.a+2*atX x d.R< -1->atX x d.a+2*atX x d.R-2<=atX x d.V
lemma atV (x:L):atX x d.V=atX x d.k+atX x d.u:=by unfold V atX;rw[map_mul,ord_mul x (en70 d.kn) (en70 d.un)]
lemma atP (x:L):atX x d.P=atX x d.k+atX x d.T:=by unfold P atX;rw[map_mul,ord_mul x (en70 d.kn) (en70 d.tn)]
lemma bound (x:L) {i l:ℤ}(s:Site d x i l)(n:d.den≠0)(p:d.aux≠0)(j:ℤ)(credit:j=0 \/ j=1 /\ 4-3*l<=atX x d.k /\ 4-3*l<=atX x d.P /\
    4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R))):
  2*i-16*l+16*j-atX x d.V<=atX x d.aux:=by
 have an:=en70 d.an;have kn:=en70 d.kn;have un:=en70 d.un
 have qn:=en70 d.qn;have rn:=en70 d.rn;have tn:=en70 d.tn
 have ln:=en70 d.ln;have onz:=en70 d.onz;have pn:=en70 d.pn;have vn:=en70 d.vn
 have m:=en70 n
 have c:=oa x (mul_ne_zero onz (pow_ne_zero 2 rn)) (a:=ext d.u) (b:=ext d.Q*(ext d.T)^2) (by
  rw[d.rel,map_add,map_mul,map_mul,map_pow,map_pow,add_assoc,CharTwo.add_self_eq_zero,add_zero])
 have e:=oa x (mul_ne_zero qn un) (a:=ext d.k) (b:=ext d.lam*(ext d.a)^2*(ext d.R)^4) (by
  rw[<-map_mul,d.key,map_add,map_mul,map_mul,map_pow,map_pow])
 rw[ord_mul x onz (pow_ne_zero _ rn),ord_pow x rn,ord_mul x qn (pow_ne_zero _ tn),ord_pow x tn] at c
 rw[ord_mul x qn un,ord_mul x (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ rn),
    ord_pow x rn,ord_mul x ln (pow_ne_zero _ an),ord_pow x an,d.lo] at e
 norm_num only [Nat.cast_ofNat,zero_add] at c e
 have h : 2*i-16*l+16*j-((atX x d.k)+(atX x d.u))<=(atX x d.k)+2*(atX x d.o)+2*((atX x d.k)+(atX x d.u)) /\ 2*i-16*l+16*j-((atX x d.k)+(atX x d.u))<=2*(atX x d.a)+4*((atX x d.k)+(atX x d.T)) /\
  2*i-16*l+16*j-((atX x d.k)+(atX x d.u))<=2*(atX x d.a)+2*((atX x d.k)+(atX x d.T))+(atX x d.o)+2*(atX x d.R)+((atX x d.k)+(atX x d.u)):=by
  rcases credit with h0|⟨h1,hk,hp,hv⟩
  .rw[h0,mul_zero,add_zero]
   exact cost70 (u:=atX x d.u) (t:=atX x d.T) s.lo s.one s.sub s.ha s.hq s.ho s.hk s.ek
      (by rw[<-d.atV];exact s.ev) (by rw[<-d.atP];exact s.ht)
      (by rw[<-d.atV];exact s.hv) s.fj (by rw[<-d.atV];exact s.v0) c e s.keep71 (even70 x d.onz d.od)
  rw[h1,mul_one]
  exact uBh7 (u:=atX x d.u) (t:=atX x d.T) s.lo s.one s.sub s.ha s.hq s.ho hk s.ek
      (by rw[<-d.atV];exact s.ev) (by rw[<-d.atP];exact hp)
      (by rw[<-d.atV];exact s.hv) s.fj (by rw[<-d.atV];exact hv) c e s.keep71 (even70 x d.onz d.od)
 have g:=oa x m (a:=(ext d.P)^2) (b:=ext d.o*(ext d.R)^2*ext d.V)
  (by unfold den;rw[map_add,map_pow,map_mul,map_mul,map_pow])
 rw[ord_pow x pn,ord_mul x (mul_ne_zero onz (pow_ne_zero _ rn)) vn,
  ord_mul x onz (pow_ne_zero _ rn),ord_pow x rn] at g
 have f:=oa x (en70 p) (a:=ext d.k*(ext d.o)^2*(ext d.V)^2)
    (b:=ext d.lam*(ext d.a)^2*(ext d.P)^2*ext d.den)
    (by unfold aux;simp only[map_add,map_pow,map_mul])
 rw[ord_mul x (mul_ne_zero kn (pow_ne_zero _ onz)) (pow_ne_zero _ vn),
    ord_mul x kn (pow_ne_zero _ onz),ord_pow x onz,ord_pow x vn,
    ord_mul x (mul_ne_zero (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ pn)) m,
    ord_mul x (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ pn),
    ord_mul x ln (pow_ne_zero _ an),ord_pow x an,ord_pow x pn,d.lo] at f
 have q:=d.atP x;have r:=d.atV x;clear*-h g f q r;unfold atX at *;norm_num at g f;omega
end Data
namespace Data
variable (d:Data)
lemma sqeq (a b:E)(h:a^2+b^2=0):a=b:=by
 have f:(a+b)^2=0:=by rw[add_pow_char _ _ 2,h]
 have e:=eq_zero_of_pow_eq_zero f
 calc
  a=a+(b+b):=by rw[CharTwo.add_self_eq_zero,add_zero]
  _=b:=by rw[<-add_assoc,e,zero_add]
lemma spec (h:d.den≠0)(f:d.num=0) {g:E}(b:g^2=d.lam):
    d.o*d.V^2=g*d.a*d.P^3 /\
    (d.lam*d.a^2*d.R^3*d.P/d.V)^2=d.Q*d.o+g*d.a*d.V/d.P:=by
 have r:d.o*d.V^2=g*d.a*d.P^3:=by
  apply sqeq
  unfold num at f
  rw[mul_pow,mul_pow,mul_pow,b,<-pow_mul,<-pow_mul];exact f
 refine ⟨r,?_⟩
 have c:d.V^2*d.den=d.k*d.P^4:=by
  apply mul_right_cancel₀ h
  calc
   _=d.V^2*d.den^2:=by ring
   _=d.P^4*(d.V^2+d.lam*d.a^2*d.R^4*d.P^2):=by
    unfold den
    rw[add_pow_char _ _ 2,<-b]
    linear_combination (d.o*d.V^2+g*d.a*d.P^3)*d.R^4*r
   _=d.k*d.P^4*d.den:=by rw[d.pivot];ring
 have eq:d.k*d.P^2=d.V^2+g*d.a*d.R^2*d.P*d.V:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 d.pn)
  unfold den at c
  linear_combination -c + (d.R^2*d.V)*r
 let yy:=g*d.a*d.R^2
 have id:d.Q*d.V=d.k*(d.k+yy^2):=by
  unfold V yy
  rw[mul_pow,mul_pow,b,<-pow_mul,<-d.key];ring
 have i:d.Q*d.o*d.V^3=g*d.a*d.P^3*(d.k*(d.k+yy^2)):=by
  rw[<-id,<-r];ring
 have j:(d.k*d.P^2)*(d.k*d.P^2+(yy*d.P)^2)=d.V^4+(yy*d.P)^3*d.V:=by
  rw[eq];change (d.V^2+yy*d.P*d.V)*(d.V^2+yy*d.P*d.V+(yy*d.P)^2)=_
  linear_combination (yy*d.P*d.V^3+yy^2*d.P^2*d.V^2)*CharTwo.two_eq_zero (R:=E)
 have e:d.Q*d.o*d.V^3*d.P=g*d.a*(d.V^4+(yy*d.P)^3*d.V):=by
  rw[<-j,i];ring
 rw[div_pow]
 have m:=d.vn
 have l:=d.pn
 field_simp
 unfold yy at e
 rw[<-b]
 apply mul_right_cancel₀ d.vn
 linear_combination -e - (g*d.a*d.V^4)*CharTwo.two_eq_zero (R:=E)
end Data
namespace Data
variable (d:Data)
noncomputable def root:E:=d.lam*d.a^2*d.R^3*d.P/d.V
lemma nzroot:d.root≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero
 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.rn)) d.pn) d.vn
lemma local_root (x:L) {i l:ℤ}(s:Site d x i l)(w:d.den≠0)(nn:d.num=0) {g:E}(q:g^2=d.lam):
  atX x d.a%2<=atX x d.P+4*l /\
  (atX x d.root%2=0->2*i-2*(l-i)-atX x d.a-2*(atX x d.P+3*l)<=atX x d.R) /\
  4*i-(atX x d.a-i)-2*(atX x d.P+3*l)-(2*atX x d.V+8*l+atX x d.a-i)<=
      2*(atX x d.root-atX x d.root%2):=by
 obtain ⟨r,eq⟩:=d.spec w nn q;have z:g≠0:=fun e=>d.ln (by rw[<-q,e];simp)
 have f:=en70 z;have c:=en70 d.an;have k:=en70 d.vn;have j:=en70 d.pn
 have t:=en70 d.onz;have p:=en70 d.rn;have n:=en70 d.ln
 have go:ord x (ext g)=0:=by
  have y:=d.lo x;rw[<-q,map_pow,ord_pow x f] at y;omega
 have m:=congrArg (fun u=>ord x (ext u)) r
 rw[map_mul,map_pow,map_mul,map_mul,map_pow,ord_mul x t (pow_ne_zero _ k),ord_pow x k,
  ord_mul x (mul_ne_zero f c) (pow_ne_zero _ j),ord_mul x f c,ord_pow x j,go] at m
 norm_num at m
 have v:=oa x (pow_ne_zero 2 (en70 d.nzroot)) (a:=ext d.Q*ext d.o)
    (b:=ext g*ext d.a*ext d.V/ext d.P)
    (by rw[<-map_pow];unfold root;rw[eq,map_add,map_mul,map_div₀,map_mul,map_mul])
 rw[ord_pow x (en70 d.nzroot),ord_mul x (en70 d.qn) t,
     ord_div x (mul_ne_zero (mul_ne_zero f c) k) j,
     ord_mul x (mul_ne_zero f c) k,ord_mul x f c,go] at v
 have h:atX x d.root=2*atX x d.a+3*atX x d.R+atX x d.P-atX x d.V:=by
  unfold atX root
  rw[map_div₀,map_mul,map_mul,map_mul,map_pow,map_pow,
     ord_div x (mul_ne_zero (mul_ne_zero (mul_ne_zero n (pow_ne_zero _ c)) (pow_ne_zero _ p)) j) k,
     ord_mul x (mul_ne_zero (mul_ne_zero n (pow_ne_zero _ c)) (pow_ne_zero _ p)) j,
     ord_mul x (mul_ne_zero n (pow_ne_zero _ c)) (pow_ne_zero _ p),
     ord_mul x n (pow_ne_zero _ c),ord_pow x c,ord_pow x p,d.lo]
  norm_num
 constructor
 .have hp:=s.ht
  have eo:=even70 x d.onz d.od;have lo:=s.lo;clear*-m hp eo lo;unfold atX at *;omega
 apply uAjZ s.lo s.one s.sub s.ha s.ho (even70 x d.onz d.od) s.ev s.ht s.hv s.fj s.v0 s.reg m h;have hq:=s.hq;have ho:=s.ho
 clear*-v hq ho;unfold atX at *;omega
lemma uDIJ (x:L) {i l:ℤ}(s:Site d x i l)(y:d.den≠0)(nn:d.num=0) {g:E}(t:g^2=d.lam)(z:rationalDerivative d.root=0) {f:E}(yn:f≠0)(ys:d.root*d.o=f^2):
  (atX x f%2=0->3*i-2*(atX x d.a-i)-2*(atX x d.P+3*l)-
    2*(2*atX x d.V+8*l+atX x d.a-i)-6*(l-i)<=atX x d.R) /\
  2*i-(atX x d.a-i)-(atX x d.P+3*l)-(2*atX x d.V+8*l+atX x d.a-i)-4*(l-i)<=
   atX x f-atX x f%2:=by
 obtain ⟨r,eq⟩:=d.spec y nn t;have gn:g≠0:=fun e=>d.ln (by rw[<-t,e];simp)
 have j:=en70 gn;have c:=en70 d.an;have m:=en70 d.vn;have k:=en70 d.pn
 have v:=en70 d.onz;have p:=en70 d.rn;have n:=en70 d.ln
 have go:ord x (ext g)=0:=by
  have gg:=d.lo x;rw[<-t,map_pow,ord_pow x j] at gg;omega
 have q:=congrArg (fun u=>ord x (ext u)) r
 rw[map_mul,map_pow,map_mul,map_mul,map_pow,ord_mul x v (pow_ne_zero _ m),ord_pow x m,
  ord_mul x (mul_ne_zero j c) (pow_ne_zero _ k),ord_mul x j c,ord_pow x k,go] at q
 norm_num at q
 have w:=oa x (pow_ne_zero 2 (en70 d.nzroot)) (a:=ext d.Q*ext d.o)
    (b:=ext g*ext d.a*ext d.V/ext d.P)
    (by rw[<-map_pow];unfold root;rw[eq,map_add,map_mul,map_div₀,map_mul,map_mul])
 rw[ord_pow x (en70 d.nzroot),ord_mul x (en70 d.qn) v,
     ord_div x (mul_ne_zero (mul_ne_zero j c) m) k,
     ord_mul x (mul_ne_zero j c) m,ord_mul x j c,go] at w
 have h:atX x d.root=2*atX x d.a+3*atX x d.R+atX x d.P-atX x d.V:=by
  unfold atX root
  rw[map_div₀,map_mul,map_mul,map_mul,map_pow,map_pow,
     ord_div x (mul_ne_zero (mul_ne_zero (mul_ne_zero n (pow_ne_zero _ c)) (pow_ne_zero _ p)) k) m,
     ord_mul x (mul_ne_zero (mul_ne_zero n (pow_ne_zero _ c)) (pow_ne_zero _ p)) k,
     ord_mul x (mul_ne_zero n (pow_ne_zero _ c)) (pow_ne_zero _ p),
     ord_mul x n (pow_ne_zero _ c),ord_pow x c,ord_pow x p,d.lo]
  norm_num
 have dy:2*atX x f=atX x d.root+atX x d.o:=by
  unfold atX;rw[<-ord_mul x (en70 d.nzroot) v,<-map_mul,ys,map_pow,ord_pow x (en70 yn)];norm_num
 apply uCNP s.lo s.one s.sub s.ha s.ho (even70 x d.onz d.od) s.ev s.ht s.hv s.fj s.v0 s.reg q h _ dy (even70 x d.nzroot z);have hq:=s.hq;have ho:=s.ho
 clear*-w hq ho;unfold atX at *;omega
lemma simple (x:L) {i l:ℤ}(s:Site d x i l)(b:d.den≠0)(e:d.num=0) {g:E}(c:g^2=d.lam)(z:rationalDerivative d.root=0):
   2*i-2*(l-i)-atX x d.a-2*(atX x d.P+3*l)<=atX x d.R:=
 (d.local_root x s b e c).2.1 (even70 x d.nzroot z)
end Data
end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
