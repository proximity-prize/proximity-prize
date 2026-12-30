import ProximityPrize.SubmissionBinaryLower.FlatLeading6430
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
theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
theorem ujZ (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=Mb u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
theorem Mn:KT LY≠0:=nz _ (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
structure Data where
 a:E
 Q:E
 o:E
 k:E
 u:E
 R:E
 T:E
 lam:E
 an:a≠0
 qn:Q≠0
 onz:o≠0
 kn:k≠0
 un:u≠0
 rn:R≠0
 tn:T≠0
 ln:lam≠0
 lo:∀x:L,ord x (ext lam)=0
 ld:Mb lam=0
 rel:u=o*R^2+Q*T^2
 key:Q*u=k+lam*a^2*R^4
 od:Ou o=0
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
  rw[<-d.key];linear_combination e
 linear_combination d.k^2*h+(d.k^2*d.lam*d.a^2*d.R^4*d.T^2)*CharTwo.two_eq_zero (R:=E)
theorem cancel:d.num=d.aux*d.den:=by
 have h:=d.pivot
 unfold aux num
 rw[add_mul,show d.k*d.o^2*d.V^2*d.den=d.o^2*d.V^2*(d.k*d.den) by ring,<-h]
 unfold den
 rw[show d.lam*d.a^2*d.P^2*(d.P^2+d.o*d.R^2*d.V)*(d.P^2+d.o*d.R^2*d.V)=
    d.lam*d.a^2*d.P^2*(d.P^2+d.o*d.R^2*d.V)^2 by ring,add_pow_char _ _ 2]
 linear_combination -(d.o^2*d.V^2*d.lam*d.a^2*d.R^4*d.P^2)*CharTwo.two_eq_zero (R:=E)
end Data
theorem Oyl {a q o k u r t i l:ℤ}
  (lo:l=0\/l=1) (one:i=0\/i=1) (sub:i<=l)
  (ha:0<=a) (hq:0<=q) (ho:0<=o) (hk:-2*l<=k)
  (ek:k%2=0) (ev:(k+u)%2=0)
  (ht:-3*l<=k+t) (hv:i<=2*(k+u)+8*l+a)
  (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
  (v0:-4*l<=k+u+max 0 (-(a+2*r)))
  (oq:min u (q+2*t)<=o+2*r)
  (qu:min k (2*a+4*r)<=q+u)
  (keep:a<=2*o+2) (eo:o%2=0):
  2*i-16*l-(k+u)<=k+2*o+2*(k+u)/\ 2*i-16*l-(k+u)<=2*a+4*(k+t)/\
  2*i-16*l-(k+u)<=2*a+2*(k+t)+o+2*r+(k+u):=by
 constructor
 .by_cases x:-4*l<=k+u
  .omega
  have h:a+2*r<0:=by omega
  by_cases g:k<=2*a+4*r<;>by_cases s:u<=q+2*t<;>omega
 constructor<;>omega
theorem RqP {a q o k u r t i l:ℤ}
  (lo:l=0\/l=1) (one:i=0\/i=1) (sub:i<=l)
  (ha:0<=a) (hq:0<=q) (ho:0<=o) (hk:4-3*l<=k)
  (ek:k%2=0) (ev:(k+u)%2=0)
  (ht:4-3*l<=k+t) (hv:i<=2*(k+u)+8*l+a)
  (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
  (v0:4<=k+u+max 0 (-(a+2*r)))
  (oq:min u (q+2*t)<=o+2*r)
  (qu:min k (2*a+4*r)<=q+u)
  (keep:a<=2*o+2) (eo:o%2=0):
  2*i-16*l+16-(k+u)<=k+2*o+2*(k+u)/\ 2*i-16*l+16-(k+u)<=2*a+4*(k+t)/\
  2*i-16*l+16-(k+u)<=2*a+2*(k+t)+o+2*r+(k+u):=by
 constructor
 .by_cases x:4<=k+u
  .omega
  have h:a+2*r<0:=by omega
  by_cases g:k<=2*a+4*r<;>by_cases s:u<=q+2*t<;>omega
 constructor<;>omega
theorem SLI {y a o v p r w i l:ℤ}
  (lo:l=0\/l=1) (one:i=0\/i=1) (sub:i<=l)
  (ha:0<=a) (ho:0<=o) (eo:o%2=0) (ev:v%2=0)
  (ht:-3*l<=p) (hv:i<=2*v+8*l+a)
  (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
  (v0:-4*l<=v+max 0 (-(a+2*r)))
  (reg:i=1→a=1->v= -4->0<=r)
  (rel:o+2*v=a+3*p)
  (deg:w=2*a+3*r+p-v)
  (ww:min 0 (a+v-p)<=2*w) (dy:2*y=w+o) (we:w%2=0):
  (y%2=0->3*i-2*(a-i)-2*(p+3*l)-2*(2*v+8*l+a-i)-6*(l-i)<=r)/\
  2*i-(a-i)-(p+3*l)-(2*v+8*l+a-i)-4*(l-i)<=y-y%2:=by
 have nonneg:0<=y:=by
  clear * - lo sub ha ho hv ww rel dy one
  obtain h|h:=le_total 0 (a+v-p)
  .rw[min_eq_left h] at ww;omega
  rw[min_eq_right h] at ww
  have hl:l<=1:=by omega
  have hi:0<=i:=by omega
  have b: -4<=12*y:=by linarith only [rel,ww,dy,ha,ho,hv,hi,hl]
  omega
 have rr: -a-l<= r:=by clear * - fj ha lo;omega
 rcases one with rfl|rfl
 .clear * - nonneg rr hv ht ha lo
  constructor<;>omega
 have eq:l=1:=by omega
 subst l
 by_cases AD1:a=1/\ v= -4
 .obtain ⟨rfl,rfl⟩:=AD1
  have hh:=reg rfl rfl rfl
  clear * - hh ht ho rel deg dy nonneg we
  constructor<;>omega
 have AA0:5<=2*(p+3)+2*(2*v+8+a-1)+a:=by
  clear * - ha ev ht hv rel ho eo AD1
  by_cases Qm:6<=a
  .omega
  have par:(a+p)%2=0:=by omega
  clear rel eo ho o
  by_cases p3:p= -3
  .subst p
   interval_cases a<;>omega
  omega
 clear * - AA0 nonneg rr ha fj
 constructor<;>omega
theorem JqI {a o v p r w i l:ℤ}
  (lo:l=0\/l=1) (one:i=0\/i=1) (sub:i<=l)
  (ha:0<=a) (ho:0<=o) (eo:o%2=0) (ev:v%2=0)
  (ht:-3*l<=p) (hv:i<=2*v+8*l+a)
  (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
  (v0:-4*l<=v+max 0 (-(a+2*r)))
  (reg:i=1→a=1->v= -4->0<=r)
  (rel:o+2*v=a+3*p)
  (deg:w=2*a+3*r+p-v)
  (ww:min 0 (a+v-p)<=2*w):
  (w%2=0->2*i-2*(l-i)-a-2*(p+3*l)<=r)/\
  4*i-(a-i)-2*(p+3*l)-(2*v+8*l+a-i)<=2*(w-w%2):=by
 rcases one with rfl|rfl
 .constructor<;>omega
 have eq:l=1:=by omega
 subst l
 by_cases small:a=1
 .subst a
  by_cases AD1:v= -4
  .have h:=reg rfl rfl AD1
   constructor<;>omega
  constructor<;>omega
 constructor<;>omega
theorem AQs {z:E} (h:z≠0):ext z≠0:=(_root_.map_ne_zero ext).mpr h
theorem oa (x:L) {a b c:G} (cn:c≠0) (eq:c=a+b):
 min (ord x a) (ord x b)<=ord x c:=by
 rw[eq] at cn ⊢
 exact uhn x cn (.inr le_rfl) (.inr le_rfl)
theorem AqY (x:L) {z:E} (hn:z≠0) (hd:Ou z=0):
 ord x (ext z)%2=0:=by
 apply ucs.Bxu (AQs hn)
 rw[uh8,hd,map_zero]
namespace Data
variable (d:Data)
noncomputable def So (x:L) (v:E):ℤ:=ord x (ext v)
structure YC (d:Data) (x:L) (i l:ℤ):Prop where
 lo:l=0\/l=1
 one:i=0\/i=1
 sub:i<=l
 ha:0<=So x d.a
 hq:0<=So x d.Q
 ho:0<=So x d.o
 B9M:So x d.a<=2*So x d.o+2
 ek:So x d.k%2=0
 ev:So x d.V%2=0
 hk:-2*l<=So x d.k
 ht:-3*l<=So x d.P
 hv:i<=2*So x d.V+8*l+So x d.a
 fj:2*max 0 (-(So x d.a+2*So x d.R))<=So x d.a-So x d.a%2+2*l
 v0:-4*l<=So x d.V+max 0 (-(So x d.a+2*So x d.R))
 reg:i=1->So x d.a=1->So x d.V= -4->0<=So x d.R
 Cfr:So x d.a-So x d.a%2<=2*So x d.Q
 neg:i=1->So x d.a+2*So x d.R< -1->So x d.a+2*So x d.R-2<=So x d.V
theorem atV (x:L):So x d.V=So x d.k+So x d.u:=by
 unfold V So;rw[map_mul,Tp x (AQs d.kn) (AQs d.un)]
theorem atP (x:L):So x d.P=So x d.k+So x d.T:=by
 unfold P So;rw[map_mul,Tp x (AQs d.kn) (AQs d.tn)]
theorem bound (x:L) {i l:ℤ} (s:YC d x i l) (dn:d.den≠0) (hn:d.aux≠0)
  (j:ℤ) (AFp:j=0 \/j=1/\ 4-3*l<=So x d.k/\ 4-3*l<=So x d.P/\
    4<=So x d.V+max 0 (-(So x d.a+2*So x d.R))):
  2*i-16*l+16*j-So x d.V<=So x d.aux:=by
 have an:=AQs d.an;have kn:=AQs d.kn;have un:=AQs d.un
 have qn:=AQs d.qn;have rn:=AQs d.rn;have tn:=AQs d.tn
 have ln:=AQs d.ln;have onz:=AQs d.onz;have pn:=AQs d.pn;have vn:=AQs d.vn
 have dr:=AQs dn
 have o1:=oa x (mul_ne_zero onz (pow_ne_zero 2 rn)) (a:=ext d.u) (b:=ext d.Q*(ext d.T)^2) (by
  rw[d.rel,map_add,map_mul,map_mul,map_pow,map_pow,add_assoc,CharTwo.add_self_eq_zero,add_zero])
 have o2:=oa x (mul_ne_zero qn un) (a:=ext d.k) (b:=ext d.lam*(ext d.a)^2*(ext d.R)^4) (by
  rw[<-map_mul,d.key,map_add,map_mul,map_mul,map_pow,map_pow])
 rw[Tp x onz (pow_ne_zero _ rn),Vj x rn,Tp x qn (pow_ne_zero _ tn),Vj x tn] at o1
 rw[Tp x qn un,Tp x (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ rn),
    Vj x rn,Tp x ln (pow_ne_zero _ an),Vj x an,d.lo] at o2
 norm_num only [Nat.cast_ofNat,zero_add] at o1 o2
 have h:2*i-16*l+16*j-((So x d.k)+(So x d.u))<=(So x d.k)+2*(So x d.o)+2*((So x d.k)+(So x d.u))/\ 2*i-16*l+16*j-((So x d.k)+(So x d.u))<=2*(So x d.a)+4*((So x d.k)+(So x d.T))/\
  2*i-16*l+16*j-((So x d.k)+(So x d.u))<=2*(So x d.a)+2*((So x d.k)+(So x d.T))+(So x d.o)+2*(So x d.R)+((So x d.k)+(So x d.u)):=by
  rcases AFp with h0|⟨h1,hk,hp,hv⟩
  .rw[h0,mul_zero,add_zero]
   exact Oyl (u:=So x d.u) (t:=So x d.T) s.lo s.one s.sub s.ha s.hq s.ho s.hk s.ek
      (by rw[<-d.atV];exact s.ev) (by rw[<-d.atP];exact s.ht)
      (by rw[<-d.atV];exact s.hv) s.fj (by rw[<-d.atV];exact s.v0) o1 o2 s.B9M (AqY x d.onz d.od)
  rw[h1,mul_one]
  exact RqP (u:=So x d.u) (t:=So x d.T) s.lo s.one s.sub s.ha s.hq s.ho hk s.ek
      (by rw[<-d.atV];exact s.ev) (by rw[<-d.atP];exact hp)
      (by rw[<-d.atV];exact s.hv) s.fj (by rw[<-d.atV];exact hv) o1 o2 s.B9M (AqY x d.onz d.od)
 have hD:=oa x dr (a:=(ext d.P)^2) (b:=ext d.o*(ext d.R)^2*ext d.V)
  (by unfold den;rw[map_add,map_pow,map_mul,map_mul,map_pow])
 rw[Vj x pn,Tp x (mul_ne_zero onz (pow_ne_zero _ rn)) vn,
  Tp x onz (pow_ne_zero _ rn),Vj x rn] at hD
 have hA:=oa x (AQs hn) (a:=ext d.k*(ext d.o)^2*(ext d.V)^2)
    (b:=ext d.lam*(ext d.a)^2*(ext d.P)^2*ext d.den)
    (by unfold aux;simp only[map_add,map_pow,map_mul])
 rw[Tp x (mul_ne_zero kn (pow_ne_zero _ onz)) (pow_ne_zero _ vn),
    Tp x kn (pow_ne_zero _ onz),Vj x onz,Vj x vn,
    Tp x (mul_ne_zero (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ pn)) dr,
    Tp x (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ pn),
    Tp x ln (pow_ne_zero _ an),Vj x an,Vj x pn,d.lo] at hA
 have pp:=d.atP x
 have vv:=d.atV x
 clear * - h hD hA pp vv
 unfold So at*
 norm_num at hD hA
 omega
end Data
namespace Data
variable (d:Data)
theorem F8v (a b:E) (h:a^2+b^2=0):a=b:=by
 have f:(a+b)^2=0:=by rw[add_pow_char _ _ 2,h]
 have e:=eq_zero_of_pow_eq_zero f
 calc
  a=a+(b+b):=by rw[CharTwo.add_self_eq_zero,add_zero]
  _=b:=by rw[<-add_assoc,e,zero_add]
theorem spec (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam):
    d.o*d.V^2=g*d.a*d.P^3/\
    (d.lam*d.a^2*d.R^3*d.P/d.V)^2=d.Q*d.o+g*d.a*d.V/d.P:=by
 have r:d.o*d.V^2=g*d.a*d.P^3:=by
  apply F8v
  unfold num at nn
  rw[mul_pow,mul_pow,mul_pow,gl,<-pow_mul,<-pow_mul];exact nn
 refine ⟨r,?_⟩
 have cp:d.V^2*d.den=d.k*d.P^4:=by
  apply mul_right_cancel₀ dn
  calc
   _=d.V^2*d.den^2:=by ring
   _=d.P^4*(d.V^2+d.lam*d.a^2*d.R^4*d.P^2):=by
    unfold den
    rw[add_pow_char _ _ 2,<-gl]
    linear_combination (d.o*d.V^2+g*d.a*d.P^3)*d.R^4*r
   _=d.k*d.P^4*d.den:=by rw[d.pivot];ring
 have eq:d.k*d.P^2=d.V^2+g*d.a*d.R^2*d.P*d.V:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 d.pn)
  unfold den at cp
  linear_combination -cp+(d.R^2*d.V)*r
 let yy:=g*d.a*d.R^2
 have id:d.Q*d.V=d.k*(d.k+yy^2):=by
  unfold V yy
  rw[mul_pow,mul_pow,gl,<-pow_mul,<-d.key];ring
 have e1:d.Q*d.o*d.V^3=g*d.a*d.P^3*(d.k*(d.k+yy^2)):=by
  rw[<-id,<-r];ring
 have e2:(d.k*d.P^2)*(d.k*d.P^2+(yy*d.P)^2)=d.V^4+(yy*d.P)^3*d.V:=by
  rw[eq];change (d.V^2+yy*d.P*d.V)*(d.V^2+yy*d.P*d.V+(yy*d.P)^2)=_
  linear_combination (yy*d.P*d.V^3+yy^2*d.P^2*d.V^2)*CharTwo.two_eq_zero (R:=E)
 have e3:d.Q*d.o*d.V^3*d.P=g*d.a*(d.V^4+(yy*d.P)^3*d.V):=by
  rw[<-e2,e1];ring
 rw[div_pow]
 have hh:=d.vn
 have hh2:=d.pn
 field_simp
 unfold yy at e3
 rw[<-gl]
 apply mul_right_cancel₀ d.vn
 linear_combination -e3 -(g*d.a*d.V^4)*CharTwo.two_eq_zero (R:=E)
end Data
namespace Data
variable (d:Data)
noncomputable def root:E:=d.lam*d.a^2*d.R^3*d.P/d.V
theorem DE9:d.root≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero
 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.rn)) d.pn) d.vn
theorem Oep (x:L) {i l:ℤ} (s:YC d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam):
  So x d.a%2<=So x d.P+4*l/\
  (So x d.root%2=0->2*i-2*(l-i)-So x d.a-2*(So x d.P+3*l)<=So x d.R)/\
  4*i-(So x d.a-i)-2*(So x d.P+3*l)-(2*So x d.V+8*l+So x d.a-i)<=
      2*(So x d.root-So x d.root%2):=by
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
 constructor
 .have hp:=s.ht
  have eo:=AqY x d.onz d.od
  have lo:=s.lo
  clear * - rel hp eo lo
  unfold So at*
  omega
 apply JqI s.lo s.one s.sub s.ha s.ho (AqY x d.onz d.od) s.ev s.ht s.hv s.fj s.v0 s.reg rel h
 have hq:=s.hq;have ho:=s.ho
 clear * - ww hq ho
 unfold So at*
 omega
theorem Sjx (x:L) {i l:ℤ} (s:YC d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam)
   (z:Ou d.root=0) {y₀:E} (yn:y₀≠0) (ys:d.root*d.o=y₀^2):
  (So x y₀%2=0->3*i-2*(So x d.a-i)-2*(So x d.P+3*l)-
    2*(2*So x d.V+8*l+So x d.a-i)-6*(l-i)<=So x d.R)/\
  2*i-(So x d.a-i)-(So x d.P+3*l)-(2*So x d.V+8*l+So x d.a-i)-4*(l-i)<=
   So x y₀-So x y₀%2:=by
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
 have dy:2*So x y₀=So x d.root+So x d.o:=by
  unfold So
  rw[<-Tp x (AQs d.DE9) ox,<-map_mul,ys,map_pow,Vj x (AQs yn)]
  norm_num
 apply SLI s.lo s.one s.sub s.ha s.ho (AqY x d.onz d.od) s.ev s.ht s.hv s.fj s.v0 s.reg rel h _ dy (AqY x d.DE9 z)
 have hq:=s.hq;have ho:=s.ho
 clear * - ww hq ho
 unfold So at*
 omega
theorem simple (x:L) {i l:ℤ} (s:YC d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam) (z:Ou d.root=0):
   2*i-2*(l-i)-So x d.a-2*(So x d.P+3*l)<=So x d.R:=
 (d.Oep x s dn nn gl).2.1 (AqY x d.DE9 z)
end Data
end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
