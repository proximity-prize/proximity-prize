import ProximityPrize.SubmissionBinaryLower.FlatLeading6430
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
lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
lemma ujZ(u:E)(a:u≠0)(s:Finset L)(h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=jO u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u a
lemma Mn:ji jF≠0:=nz _ (fun z=>by
 have h:=UZ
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
 lo: ∀x:L,ord x (ext lam)=0
 ld:jO lam=0
 rel:u=o*R^2+Q*T^2
 key:Q*u=k+lam*a^2*R^4
 od:rationalDerivative o=0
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
 linear_combination d.k^2*h+(d.k^2*d.lam*d.a^2*d.R^4*d.T^2)*CharTwo.two_eq_zero (R:=E)
lemma cancel:d.num=d.aux*d.den:=by
 have h:=d.pivot
 unfold aux num
 rw[add_mul,show d.k*d.o^2*d.V^2*d.den=d.o^2*d.V^2*(d.k*d.den) by ring,<-h]
 unfold den
 rw[show d.lam*d.a^2*d.P^2*(d.P^2+d.o*d.R^2*d.V)*(d.P^2+d.o*d.R^2*d.V)=
  d.lam*d.a^2*d.P^2*(d.P^2+d.o*d.R^2*d.V)^2 by ring,add_pow_char _ _ 2]
 linear_combination -(d.o^2*d.V^2*d.lam*d.a^2*d.R^4*d.P^2)*CharTwo.two_eq_zero (R:=E)
end Data
lemma i5W{a q o k u r t i l:ℤ}
  (A:l=0\/l=1)(c:i=0\/i=1)(d:i<=l)
  (n:0<=a)(w:0<=q)(v:0<=o)(p:-2*l<=k)
  (e:k%2=0)(j:(k+u)%2=0)
  (y:-3*l<=k+t)(z:i<=2*(k+u)+8*l+a)
  (m:2*max 0 (-(a+2*r))<=a-a%2+2*l)
  (D:-4*l<=k+u+max 0 (-(a+2*r)))
  (B:min u (q+2*t)<=o+2*r)
  (C:min k (2*a+4*r)<=q+u)
  (b:a<=2*o+2)(f:o%2=0):
  2*i-16*l-(k+u)<=k+2*o+2*(k+u)/\2*i-16*l-(k+u)<=2*a+4*(k+t) /\
  2*i-16*l-(k+u)<=2*a+2*(k+t)+o+2*r+(k+u):=by
 constructor
 ·by_cases x:-4*l<=k+u
  ·omega
  have h:a+2*r<0:=by omega
  by_cases g:k<=2*a+4*r<;>by_cases s:u<=q+2*t<;>omega
 constructor<;>omega
lemma lrw{a q o k u r t i l:ℤ}
  (A:l=0\/l=1)(c:i=0\/i=1)(d:i<=l)
  (n:0<=a)(w:0<=q)(v:0<=o)(p:4-3*l<=k)
  (e:k%2=0)(j:(k+u)%2=0)
  (y:4-3*l<=k+t)(z:i<=2*(k+u)+8*l+a)
  (m:2*max 0 (-(a+2*r))<=a-a%2+2*l)
  (D:4<=k+u+max 0 (-(a+2*r)))
  (B:min u (q+2*t)<=o+2*r)
  (C:min k (2*a+4*r)<=q+u)
  (b:a<=2*o+2)(f:o%2=0):
  2*i-16*l+16-(k+u)<=k+2*o+2*(k+u)/\2*i-16*l+16-(k+u)<=2*a+4*(k+t) /\
  2*i-16*l+16-(k+u)<=2*a+2*(k+t)+o+2*r+(k+u):=by
 constructor
 ·by_cases x:4<=k+u
  ·omega
  have h:a+2*r<0:=by omega
  by_cases g:k<=2*a+4*r<;>by_cases s:u<=q+2*t<;>omega
 constructor<;>omega
lemma lW0{y a o v p r w i l:ℤ}
  (s:l=0\/l=1)(k:i=0\/i=1)(u:i<=l)
  (g:0<=a)(j:0<=o)(x:o%2=0)(C:v%2=0)
  (q:-3*l<=p)(m:i<=2*v+8*l+a)
  (z:2*max 0 (-(a+2*r))<=a-a%2+2*l)
  (Q:-4*l<=v+max 0 (-(a+2*r)))
  (t:i=1->a=1->v= -4->0<=r)
  (d:o+2*v=a+3*p)
  (deg:w=2*a+3*r+p-v)
  (n:min 0 (a+v-p)<=2*w)(dy:2*y=w+o)(N:w%2=0):
  (y%2=0->3*i-2*(a-i)-2*(p+3*l)-2*(2*v+8*l+a-i)-6*(l-i)<=r) /\
  2*i-(a-i)-(p+3*l)-(2*v+8*l+a-i)-4*(l-i)<=y-y%2:=by
 have c:0<=y:=by
  clear*-s u g j m n d dy k
  obtain h|h:=le_total 0 (a+v-p)
  ·rw[min_eq_left h] at n;omega
  rw[min_eq_right h] at n
  have J:l<=1:=by omega
  have H:0<=i:=by omega
  have b: -4<=12*y:=by linarith only[d,n,dy,g,j,m,H,J]
  omega
 have A: -a-l<=r:=by clear*-z g s;omega
 rcases k with rfl|rfl
 ·clear*-c A m q g s
  constructor<;>omega
 have O:l=1:=by omega
 subst l
 by_cases e:a=1/\v= -4
 ·obtain⟨rfl,rfl⟩:=e
  have D:=t rfl rfl rfl
  clear*-D q j d deg dy c N
  constructor<;>omega
 have f:5<=2*(p+3)+2*(2*v+8+a-1)+a:=by
  clear*-g C q m d j x e
  by_cases B:6<=a
  ·omega
  have M:(a+p)%2=0:=by omega
  clear d x j o
  by_cases P:p= -3
  ·subst p
   interval_cases a<;>omega
  omega
 clear*-f c A g z
 constructor<;>omega
lemma abo{z:E}(h:z≠0):ext z≠0:=(_root_.map_ne_zero ext).mpr h
lemma oa(x:L){a b c:G}(d:c≠0)(e:c=a+b):
 min (ord x a) (ord x b)<=ord x c:=by
 rw[e] at d ⊢
 exact uhn x d (.inr le_rfl) (.inr le_rfl)
lemma adL(x:L){z:E}(b:z≠0)(a:rationalDerivative z=0):
 ord x (ext z)%2=0:=by
 apply O5.aCB (abo b)
 rw[uh8,a,map_zero]
namespace Data
variable (d:Data)
noncomputable def jT (x:L)(v:E):ℤ:=ord x (ext v)
structure Site (d:Data)(x:L)(i l:ℤ):Prop where
 lo:l=0\/l=1
 one:i=0\/i=1
 sub:i<=l
 ha:0<=jT x d.a
 hq:0<=jT x d.Q
 ho:0<=jT x d.o
 keep71:jT x d.a<=2*jT x d.o+2
 ek:jT x d.k%2=0
 ev:jT x d.V%2=0
 hk:-2*l<=jT x d.k
 ht:-3*l<=jT x d.P
 hv:i<=2*jT x d.V+8*l+jT x d.a
 fj:2*max 0 (-(jT x d.a+2*jT x d.R))<=jT x d.a-jT x d.a%2+2*l
 v0:-4*l<=jT x d.V+max 0 (-(jT x d.a+2*jT x d.R))
 reg:i=1->jT x d.a=1->jT x d.V= -4->0<=jT x d.R
 qord:jT x d.a-jT x d.a%2<=2*jT x d.Q
 neg:i=1->jT x d.a+2*jT x d.R< -1->jT x d.a+2*jT x d.R-2<=jT x d.V
lemma atV(x:L):jT x d.V=jT x d.k+jT x d.u:=by
 unfold V jT;rw[map_mul,sC x (abo d.kn) (abo d.un)]
lemma atP(x:L):jT x d.P=jT x d.k+jT x d.T:=by
 unfold P jT;rw[map_mul,sC x (abo d.kn) (abo d.tn)]
lemma bound(x:L){i l:ℤ}(s:Site d x i l)(n:d.den≠0)(r:d.aux≠0)
  (j:ℤ)(OT:j=0\/j=1/\4-3*l<=jT x d.k/\4-3*l<=jT x d.P /\
    4<=jT x d.V+max 0 (-(jT x d.a+2*jT x d.R))):
  2*i-16*l+16*j-jT x d.V<=jT x d.aux:=by
 have an:=abo d.an;have kn:=abo d.kn;have un:=abo d.un
 have qn:=abo d.qn;have rn:=abo d.rn;have tn:=abo d.tn
 have ln:=abo d.ln;have onz:=abo d.onz;have pn:=abo d.pn;have vn:=abo d.vn
 have m:=abo n
 have c:=oa x (mul_ne_zero onz (pow_ne_zero 2 rn)) (a:=ext d.u) (b:=ext d.Q*(ext d.T)^2) (by
  rw[d.rel,map_add,map_mul,map_mul,map_pow,map_pow,add_assoc,CharTwo.add_self_eq_zero,add_zero])
 have e:=oa x (mul_ne_zero qn un) (a:=ext d.k) (b:=ext d.lam*(ext d.a)^2*(ext d.R)^4) (by
  rw[<-map_mul,d.key,map_add,map_mul,map_mul,map_pow,map_pow])
 rw[sC x onz (pow_ne_zero _ rn),tI x rn,sC x qn (pow_ne_zero _ tn),tI x tn] at c
 rw[sC x qn un,sC x (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ rn),
    tI x rn,sC x ln (pow_ne_zero _ an),tI x an,d.lo] at e
 norm_num only[Nat.cast_ofNat,zero_add] at c e
 have h:2*i-16*l+16*j-((jT x d.k)+(jT x d.u))<=(jT x d.k)+2*(jT x d.o)+2*((jT x d.k)+(jT x d.u))/\2*i-16*l+16*j-((jT x d.k)+(jT x d.u))<=2*(jT x d.a)+4*((jT x d.k)+(jT x d.T)) /\
  2*i-16*l+16*j-((jT x d.k)+(jT x d.u))<=2*(jT x d.a)+2*((jT x d.k)+(jT x d.T))+(jT x d.o)+2*(jT x d.R)+((jT x d.k)+(jT x d.u)):=by
  rcases OT with p|⟨q,hk,v,hv⟩
  ·rw[p,mul_zero,add_zero]
   exact i5W (u:=jT x d.u) (t:=jT x d.T) s.lo s.one s.sub s.ha s.hq s.ho s.hk s.ek
      (by rw[<-d.atV];exact s.ev) (by rw[<-d.atP];exact s.ht)
      (by rw[<-d.atV];exact s.hv) s.fj (by rw[<-d.atV];exact s.v0) c e s.keep71 (adL x d.onz d.od)
  rw[q,mul_one]
  exact lrw (u:=jT x d.u) (t:=jT x d.T) s.lo s.one s.sub s.ha s.hq s.ho hk s.ek
      (by rw[<-d.atV];exact s.ev) (by rw[<-d.atP];exact v)
      (by rw[<-d.atV];exact s.hv) s.fj (by rw[<-d.atV];exact hv) c e s.keep71 (adL x d.onz d.od)
 have g:=oa x m (a:=(ext d.P)^2) (b:=ext d.o*(ext d.R)^2*ext d.V)
  (by unfold den;rw[map_add,map_pow,map_mul,map_mul,map_pow])
 rw[tI x pn,sC x (mul_ne_zero onz (pow_ne_zero _ rn)) vn,
  sC x onz (pow_ne_zero _ rn),tI x rn] at g
 have f:=oa x (abo r) (a:=ext d.k*(ext d.o)^2*(ext d.V)^2)
    (b:=ext d.lam*(ext d.a)^2*(ext d.P)^2*ext d.den)
    (by unfold aux;simp only[map_add,map_pow,map_mul])
 rw[sC x (mul_ne_zero kn (pow_ne_zero _ onz)) (pow_ne_zero _ vn),
    sC x kn (pow_ne_zero _ onz),tI x onz,tI x vn,
    sC x (mul_ne_zero (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ pn)) m,
    sC x (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ pn),
    sC x ln (pow_ne_zero _ an),tI x an,tI x pn,d.lo] at f
 have w:=d.atP x
 have y:=d.atV x
 clear*-h g f w y
 unfold jT at *
 norm_num at g f
 omega
end Data
namespace Data
variable (d:Data)
lemma cKQ(a b:E)(h:a^2+b^2=0):a=b:=by
 have f:(a+b)^2=0:=by rw[add_pow_char _ _ 2,h]
 have e:=eq_zero_of_pow_eq_zero f
 calc
  a=a+(b+b):=by rw[CharTwo.add_self_eq_zero,add_zero]
  _=b:=by rw[<-add_assoc,e,zero_add]
lemma spec(j:d.den≠0)(h:d.num=0){g:E}(c:g^2=d.lam):
    d.o*d.V^2=g*d.a*d.P^3 /\
    (d.lam*d.a^2*d.R^3*d.P/d.V)^2=d.Q*d.o+g*d.a*d.V/d.P:=by
 have r:d.o*d.V^2=g*d.a*d.P^3:=by
  apply cKQ
  unfold num at h
  rw[mul_pow,mul_pow,mul_pow,c,<-pow_mul,<-pow_mul];exact h
 refine⟨r,?_⟩
 have e:d.V^2*d.den=d.k*d.P^4:=by
  apply mul_right_cancel₀ j
  calc
   _=d.V^2*d.den^2:=by ring
   _=d.P^4*(d.V^2+d.lam*d.a^2*d.R^4*d.P^2):=by
    unfold den
    rw[add_pow_char _ _ 2,<-c]
    linear_combination (d.o*d.V^2+g*d.a*d.P^3)*d.R^4*r
   _=d.k*d.P^4*d.den:=by rw[d.pivot];ring
 have n:d.k*d.P^2=d.V^2+g*d.a*d.R^2*d.P*d.V:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 d.pn)
  unfold den at e
  linear_combination -e+(d.R^2*d.V)*r
 let b:=g*d.a*d.R^2
 have q:d.Q*d.V=d.k*(d.k+b^2):=by
  unfold V b
  rw[mul_pow,mul_pow,c,<-pow_mul,<-d.key];ring
 have l:d.Q*d.o*d.V^3=g*d.a*d.P^3*(d.k*(d.k+b^2)):=by
  rw[<-q,<-r];ring
 have m:(d.k*d.P^2)*(d.k*d.P^2+(b*d.P)^2)=d.V^4+(b*d.P)^3*d.V:=by
  rw[n];change (d.V^2+b*d.P*d.V)*(d.V^2+b*d.P*d.V+(b*d.P)^2)=_
  linear_combination (b*d.P*d.V^3+b^2*d.P^2*d.V^2)*CharTwo.two_eq_zero (R:=E)
 have f:d.Q*d.o*d.V^3*d.P=g*d.a*(d.V^4+(b*d.P)^3*d.V):=by
  rw[<-m,l];ring
 rw[div_pow]
 have s:=d.vn
 have p:=d.pn
 field_simp
 unfold b at f
 rw[<-c]
 apply mul_right_cancel₀ d.vn
 linear_combination -f-(g*d.a*d.V^4)*CharTwo.two_eq_zero (R:=E)
end Data
namespace Data
variable (d:Data)
noncomputable def root:E:=d.lam*d.a^2*d.R^3*d.P/d.V
lemma blI:d.root≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero
 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.rn)) d.pn) d.vn
lemma mla(x:L){i l:ℤ}(s:Site d x i l)
   (A:d.den≠0)(H:d.num=0){g:E}(t:g^2=d.lam)
   (z:rationalDerivative d.root=0){c:E}(yn:c≠0)(J:d.root*d.o=c^2):
  (jT x c%2=0->3*i-2*(jT x d.a-i)-2*(jT x d.P+3*l)-
    2*(2*jT x d.V+8*l+jT x d.a-i)-6*(l-i)<=jT x d.R) /\
  2*i-(jT x d.a-i)-(jT x d.P+3*l)-(2*jT x d.V+8*l+jT x d.a-i)-4*(l-i)<=
   jT x c-jT x c%2:=by
 obtain⟨r,eq⟩:=d.spec A H t
 have D:g≠0:=fun e=>d.ln (by rw[<-t,e];simp)
 have k:=abo D;have f:=abo d.an;have n:=abo d.vn;have m:=abo d.pn
 have v:=abo d.onz;have q:=abo d.rn;have p:=abo d.ln
 have w:ord x (ext g)=0:=by
  have C:=d.lo x
  rw[<-t,map_pow,tI x k] at C;omega
 have j:=congrArg (fun u=>ord x (ext u)) r
 rw[map_mul,map_pow,map_mul,map_mul,map_pow,sC x v (pow_ne_zero _ n),tI x n,
  sC x (mul_ne_zero k f) (pow_ne_zero _ m),sC x k f,tI x m,w] at j
 norm_num at j
 have y:=oa x (pow_ne_zero 2 (abo d.blI)) (a:=ext d.Q*ext d.o)
    (b:=ext g*ext d.a*ext d.V/ext d.P)
    (by rw[<-map_pow];unfold root;rw[eq,map_add,map_mul,map_div₀,map_mul,map_mul])
 rw[tI x (abo d.blI),sC x (abo d.qn) v,
     Xq x (mul_ne_zero (mul_ne_zero k f) n) m,
     sC x (mul_ne_zero k f) n,sC x k f,w] at y
 have h:jT x d.root=2*jT x d.a+3*jT x d.R+jT x d.P-jT x d.V:=by
  unfold jT root
  rw[map_div₀,map_mul,map_mul,map_mul,map_pow,map_pow,
     Xq x (mul_ne_zero (mul_ne_zero (mul_ne_zero p (pow_ne_zero _ f)) (pow_ne_zero _ q)) m) n,
     sC x (mul_ne_zero (mul_ne_zero p (pow_ne_zero _ f)) (pow_ne_zero _ q)) m,
     sC x (mul_ne_zero p (pow_ne_zero _ f)) (pow_ne_zero _ q),
     sC x p (pow_ne_zero _ f),tI x f,tI x q,d.lo]
  norm_num
 have B:2*jT x c=jT x d.root+jT x d.o:=by
  unfold jT
  rw[<-sC x (abo d.blI) v,<-map_mul,J,map_pow,tI x (abo yn)]
  norm_num
 apply lW0 s.lo s.one s.sub s.ha s.ho (adL x d.onz d.od) s.ev s.ht s.hv s.fj s.v0 s.reg j h _ B (adL x d.blI z)
 have hq:=s.hq;have ho:=s.ho
 clear*-y hq ho
 unfold jT at *
 omega
