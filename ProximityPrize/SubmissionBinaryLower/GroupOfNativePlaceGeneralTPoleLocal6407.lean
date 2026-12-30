import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralPolarMassLocal6407
set_option Elab.async false
set_option linter.all false
section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
set_option maxHeartbeats 2800000
set_option maxRecDepth 5800
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma uATl (x:F) {q v p M J:E}(a:q≠0)(b:v≠0)(j:M≠0)(c:M*J=q*v+p)(i:p=0\/ord x q+ord x v< ord x p) :
  J≠0/\ord x J=ord x q+ord x v-ord x M:=by
 have f:=mul_ne_zero a b
 have d:q*v+p≠0/\ord x (q*v+p)=ord x q+ord x v:=by
  by_cases z:p=0
  .rw[z,add_zero,ord_mul x a b]
   exact ⟨f,rfl⟩
  have h:=i.resolve_left z;rw[<-ord_mul x a b] at h;obtain ⟨n,o⟩:=uiJ x f z h;exact ⟨n,o.trans (ord_mul x a b)⟩
 have g:J≠0:=fun e=>d.1 (by rw[<-c,e,mul_zero])
 have o:=d.2;rw[<-c,ord_mul x j g] at o;exact ⟨g,by omega⟩
lemma uAwJ (x:F) {q v r M U:E}(f:q≠0)(a:M≠0)(c:U≠0)(e:ord x M=1)(j:0<= ord x q)(i:r=0\/2<= ord x r)(d:v=0\/1<= ord x v)(b:M^2*U=r+q*v^2):0<= ord x U:=by
 have g:q*v^2=0\/2<= ord x (q*v^2):=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
  rw[ord_mul x f (pow_ne_zero _ z),ord_pow x z];exact Or.inr (by have h:=d.resolve_left z;omega)
 have h:=uhn x (b ▸ mul_ne_zero (pow_ne_zero _ a) c) i g;rw[min_self,<-b,ord_mul x (pow_ne_zero _ a) c,ord_pow x a,e] at h;omega
lemma uAwK (x:F) {q v r M U:E}(g:q≠0)(e:v≠0)(b:M≠0)(d:U≠0)(f:ord x M=1)(j:r=0\/2<= ord x r)(c:M^2*U=r+q*v^2) :
  min 0 (ord x q+2*ord x v-2)<= ord x U:=by
 have i:q*v^2=0\/ord x q+2*ord x v<= ord x (q*v^2):=by
  rw[ord_mul x g (pow_ne_zero _ e),ord_pow x e];exact Or.inr (by omega)
 have h:=uhn x (c ▸ mul_ne_zero (pow_ne_zero _ b) d) j i;rw[<-c,ord_mul x (pow_ne_zero _ b) d,ord_pow x b,f] at h;rcases le_total (2:ℤ) (ord x q+2*ord x v) with a|a
 .rw[min_eq_left a] at h
  rw[min_eq_left (by omega)]
  omega
 .rw[min_eq_right a] at h
  rw[min_eq_right (by omega)]
  omega
lemma uCIK (x:F) {p q r v M J k U:E}(l:q≠0)(f:M≠0)(t:U≠0)(n:M*J=q*v+p)(o:M^2*U=r+q*v^2)(e:ℤ)(e0:0<= e)(i:ord x M=e)(p0:0<= ord x p)(y:0<= ord x q)(r0:0<= ord x r)(w:max 0 (-ord x v)-2*e<= ord x k) :
  -4*e<= ord x k+max 0 (-ord x J)+ord x U:=by
 let m:=max 0 (-ord x v);let θ:=ord x q;have m0:0<= m:=le_max_left _ _;have c:ord x q=θ:=rfl;have a:=uATm x l f t o (le_max_right _ _) (Or.inr r0);rw[i] at a;change min 0 (θ-2*m)-2*e<= ord x U at a;change m-2*e<= ord x k at w;have s:0<= max 0 (-ord x J):=le_max_left _ _
 by_cases case:θ< m
 .have d:0< m:=lt_of_le_of_lt y case
  have b:ord x v= -m:=by
   unfold m at d ⊢
   have aa:ord x v<0:=by
    by_contra! h
    rw[max_eq_left (by omega)] at d
    omega
   rw[max_eq_right (by omega),neg_neg]
  have vn:v≠0:=fun z=>by rw[z,uli] at b;omega
  have j:=(uATl x l vn f n (Or.inr (by rw[c,b];omega))).2
  rw[i,c,b] at j;rw[max_eq_right (by omega)] at s ⊢
  rw[min_eq_right (by omega)] at a
  omega
 .rcases le_total (0:ℤ) (θ-2*m) with g|g
  .rw[min_eq_left g] at a
   omega
  .rw[min_eq_right g] at a
   omega
lemma uCIL (x:F) {p q r v M J k U:E}(i:q≠0)(e:M≠0)(o:U≠0)(l:M*J=q*v+p)(n:M^2*U=r+q*v^2)(f:ord x M=1)(p0:0<= ord x p)(t:0<= ord x q)(w:0<= ord x r)(s:max 0 (-ord x v)-2<= ord x k)(aa:ord x J<0) :
  -3<= ord x k+(-ord x J)+ord x U:=by
 let m:=max 0 (-ord x v);let θ:=ord x q;have m0:0<= m:=le_max_left _ _;have c:ord x q=θ:=rfl;have a:=uATm x i e o n (le_max_right _ _) (Or.inr w);rw[f] at a;change min 0 (θ-2*m)-2<= ord x U at a;change m-2<= ord x k at s
 by_cases case:θ< m
 .have d:0< m:=lt_of_le_of_lt t case
  have b:ord x v= -m:=by
   unfold m at d ⊢
   have neg:ord x v<0:=by
    by_contra! h
    rw[max_eq_left (by omega)] at d
    omega
   rw[max_eq_right (by omega),neg_neg]
  have y:v≠0:=fun z=>by rw[z,uli] at b;omega
  have j:=(uATl x i y e l (Or.inr (by rw[c,b];omega))).2
  rw[f,c,b] at j;rw[min_eq_right (by omega)] at a
  omega
 .rcases le_total (0:ℤ) (θ-2*m) with g|g
  .rw[min_eq_left g] at a
   omega
  .rw[min_eq_right g] at a
   omega
lemma uCIJ (x:F) {p q r V M J k U:E}(f:q≠0)(c:M≠0)(l:U≠0)(o:M*J=q*V+p)(i:M^2*U=r+q*V^2)(b:ord x M=1)(s:0<= ord x q)(m:r=0\/2<= ord x r)(y:0<= ord x k)(n:V≠0 -> ord x V<=0 -> (p=0\/3<=2*ord x p+ord x V)/\1-ord x V<= ord x k) :
  0<= ord x k+max 0 (-ord x J)+ord x U:=by
 have v:0<= max 0 (-ord x J):=le_max_left _ _
 by_cases a:V=0\/1<= ord x V
 .have w:=uAwJ x f c l b s m a i
  omega
 have g:V≠0:=fun z=>a (Or.inl z)
 have t:ord x V<=0:=by by_contra! h;exact a (Or.inr (by omega))
 obtain ⟨pp,kk⟩:=n g t;have d:=uAwK x f g c l b m i
 by_cases h:ord x q+ord x V<=0
 .have j:=(uATl x f g c o (pp.imp_right (by omega))).2
  rw[b] at j;rw[max_eq_right (by omega)]
  rw[min_eq_right (by omega)] at d
  omega
 .rcases le_total (0:ℤ) (ord x q+2*ord x V-2) with e|e
  .rw[min_eq_left e] at d
   omega
  .rw[min_eq_right e] at d
   omega
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
set_option maxHeartbeats 3300000
set_option maxRecDepth 6300
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private lemma uAPt (x:F) {u v w:E} {s:ℤ}(d:u+v+w≠0)(a:u=0\/s<= ord x u)(b:v=0\/s<= ord x v)(c:w=0\/s<= ord x w) :
  s<= ord x (u+v+w):=by
 by_cases e:u+v=0
 .rw[e,zero_add] at d ⊢
  exact c.resolve_left d
 have h:=uhn x e a b;rw[min_self] at h;simpa only [min_self] using uhn x d (Or.inr h) c
lemma u4a (x:F) {a H M R T:E}(m:a≠0)(d:M≠0)(c:T≠0)(l:rationalDerivative M≠0)(unit:ord x (rationalDerivative M)=0)(k:H/a=M^3*R^4+M^4*T^4) :
  H≠0/\ord x H-ord x a<=3*ord x M+4*ord x T+1:=by
 let W:=(R/T)^4+M
 have j:rationalDerivative W=rationalDerivative M:=by
  unfold W;rw[ufR,u5L,zero_add]
 have g:rationalDerivative W≠0:=j.symm ▸ l;have e:W≠0:=fun z=>g (by rw[z,umm])
 have upper:ord x W<=1:=by
  by_contra! h
  have b:=usS x e g 2 (by omega)
  rw[j,unit] at b;omega
 have f:H/a=M^3*T^4*W:=by
  rw[k];unfold W;rw[div_pow,mul_add,mul_assoc (M^3),mul_comm (T^4),div_mul_cancel₀ _ (pow_ne_zero _ c)];ring
 have i:H≠0:=fun z=>(mul_ne_zero (mul_ne_zero (pow_ne_zero _ d) (pow_ne_zero _ c)) e)
  (by rw[<-f,z,zero_div])
 have o:=congrArg (ord x) f
 rw[ord_div x i m,ord_mul x (mul_ne_zero (pow_ne_zero _ d) (pow_ne_zero _ c)) e,
  ord_mul x (pow_ne_zero _ d) (pow_ne_zero _ c),ord_pow x d,ord_pow x c] at o
 exact ⟨i,by omega⟩
private lemma uAWa (x:F) {a b c v H:E}(g:a≠0)(e:H≠0)(d:H=a*v^4+b*v^2+c)(l:0<= ord x b)(n:0<= ord x c) :
  let m:=max 0 (-ord x v)
  min (ord x a-4*m) (-2*m)<= ord x H:=by
 let m:=max 0 (-ord x v);let s:=min (ord x a-4*m) (-2*m);have m0:0<= m:=le_max_left _ _;have k : -ord x v<= m:=le_max_right _ _
 have f:a*v^4=0\/s<= ord x (a*v^4):=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(4:ℕ)≠0),mul_zero])
  rw[ord_mul x g (pow_ne_zero _ z),ord_pow x z];have h:s<= ord x a-4*m:=min_le_left _ _;exact Or.inr (by omega)
 have i:b*v^2=0\/s<= ord x (b*v^2):=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
  by_cases zb:b=0
  .exact Or.inl (by rw[zb,zero_mul])
  rw[ord_mul x zb (pow_ne_zero _ z),ord_pow x z];have h:s<=-2*m:=min_le_right _ _;exact Or.inr (by omega)
 have j:c=0\/s<= ord x c:=by
  have h:s<=-2*m:=min_le_right _ _;exact Or.inr (by omega)
 change s<= ord x H;rw[d];exact uAPt x (d ▸ e) f i j
lemma uCIG (x:F) {a b c v H M R T k:E}(g:a≠0)(n:M≠0)(o:T≠0)(l:rationalDerivative M≠0)(unit:ord x (rationalDerivative M)=0)(h:H/a=M^3*R^4+M^4*T^4)(i:H=a*v^4+b*v^2+c)(t:0<= ord x a)(p:0<= ord x b)(q:0<= ord x c)(e:ℤ)(d:e=0\/e=1)(r:ord x M=e)(j:max 0 (-ord x v)-2*e<= ord x k) :
  2*max 0 (-ord x T)<=2*ord x k+ord x a+6*e:=by
 let m:=max 0 (-ord x v);have m0:0<= m:=le_max_left _ _;change m-2*e<= ord x k at j;obtain ⟨Hn,cap⟩:=u4a x g n o l unit h;rw[r] at cap;have f:=uAWa x g Hn i p q;change min (ord x a-4*m) (-2*m)<= ord x H at f
 by_cases s:ord x T<0
 .rw[max_eq_right (by omega)]
  obtain low|low:=le_total (ord x a-4*m) (-2*m)
  .rw[min_eq_left low] at f
   rcases d with rfl|rfl<;>omega
  .rw[min_eq_right low] at f
   rcases d with rfl|rfl<;>omega
 .rw[max_eq_left (by omega),mul_zero]
  rcases d with rfl|rfl<;>omega
lemma uCID (x:F) {a b c V H M R T k:E}(g:a≠0)(m:M≠0)(n:T≠0)(l:rationalDerivative M≠0)(unit:ord x (rationalDerivative M)=0)(j:H/a=M^3*R^4+M^4*T^4)(f:H=a*V^4+b*V^2+c)(a0:0<= ord x a)(r:1<= ord x b)(i:c=0\/3<= ord x c)(me:ord x M=1)(k0:0<= ord x k)(y:V≠0 -> ord x V<=0 -> 1-ord x V<= ord x k) :
  2*max 0 (-ord x T)<=2*ord x k+ord x a:=by
 obtain ⟨Hn,cap⟩:=u4a x g m n l unit j;rw[me] at cap
 have w:0<= ord x c:=by
  obtain z|z:=i
  .rw[z,uli]
  .omega
 by_cases tp:ord x T<0
 .rw[max_eq_right (by omega)]
  by_cases d:V=0\/1<= ord x V
  .have q:a*V^4=0\/3<= ord x (a*V^4):=by
    by_cases z:V=0
    .exact Or.inl (by rw[z,zero_pow (by decide:(4:ℕ)≠0),mul_zero])
    rw[ord_mul x g (pow_ne_zero _ z),ord_pow x z];exact Or.inr (by have v:=d.resolve_left z;omega)
   have t:b≠0:=fun z=>by rw[z,uli] at r;omega
   have s:b*V^2=0\/3<= ord x (b*V^2):=by
    by_cases z:V=0
    .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
    rw[ord_mul x t (pow_ne_zero _ z),ord_pow x z];exact Or.inr (by have v:=d.resolve_left z;omega)
   have o:=uAPt x (f ▸ Hn) q s i;rw[<-f] at o;omega
  .have p:V≠0:=fun z=>d (Or.inl z)
   have v0:ord x V<=0:=by by_contra! h;exact d (Or.inr (by omega))
   have e:=uAWa x g Hn f (by omega) w
   dsimp only at e;rw[max_eq_right (by omega)] at e
   have ks:=y p v0;obtain low|low:=le_total (ord x a-4*(-ord x V)) (-2*(-ord x V))
   .rw[min_eq_left low] at e
    omega
   .rw[min_eq_right low] at e
    omega
 .rw[max_eq_left (by omega),mul_zero]
  omega
lemma uCII (x:F) {a b c p q r v H M J k U R T:E}(y:a≠0)(qn:q≠0)(i:M≠0)(s:T≠0)(t:U≠0)(o:rationalDerivative M≠0)(unit:ord x (rationalDerivative M)=0)(j:H/a=M^3*R^4+M^4*T^4)(l:H=a*v^4+b*v^2+c)(m:M*J=q*v+p)(n:M^2*U=r+q*v^2)(w:0<= ord x a)(z:0<= ord x b)(c0:0<= ord x c)(p0:0<= ord x p)(q0:0<= ord x q)(r0:0<= ord x r)(e:ℤ)(g:e=0\/e=1)(f:ord x M=e)(d:max 0 (-ord x v)-2*ord x M<= ord x k) :
  -4*e<= ord x k+max 0 (-ord x J)+ord x U /\
  2*max 0 (-ord x T)<=2*ord x k+ord x a+6*e:=by
 rw[f] at d;have nn:0<= e:=by rcases g with h|h<;>omega
 exact ⟨uCIK x qn i t m n e nn f p0 q0 r0 d,
  uCIG x y i s o unit j l w z c0 e g f d⟩
lemma uCIH (x:F) {a b c v H M R T k:E}(g:a≠0)(n:M≠0)(o:T≠0)(l:rationalDerivative M≠0)(unit:ord x (rationalDerivative M)=0)(h:H/a=M^3*R^4+M^4*T^4)(i:H=a*v^4+b*v^2+c)(t:0<= ord x a)(p:0<= ord x b)(q:0<= ord x c)(e:ℤ)(d:e=0\/e=1)(r:ord x M=e)(j:max 0 (-ord x v)-2*e<= ord x k)(w:ord x a/2-2*e<= ord x k) :
  max 0 (-ord x T)<= ord x k+3*e:=by
 let m:=max 0 (-ord x v);have m0:0<= m:=le_max_left _ _;change m-2*e<= ord x k at j;obtain ⟨Hn,cap⟩:=u4a x g n o l unit h;rw[r] at cap;have f:=uAWa x g Hn i p q;change min (ord x a-4*m) (-2*m)<= ord x H at f
 by_cases s:ord x T<0
 .rw[max_eq_right (by omega)]
  obtain low|low:=le_total (ord x a-4*m) (-2*m)
  .rw[min_eq_left low] at f
   rcases d with rfl|rfl<;>omega
  .rw[min_eq_right low] at f
   rcases d with rfl|rfl<;>omega
 .rw[max_eq_left (by omega)]
  rcases d with rfl|rfl<;>omega
lemma uCIE (x:F) {a b c V H M R T k:E}(g:a≠0)(m:M≠0)(n:T≠0)(l:rationalDerivative M≠0)(unit:ord x (rationalDerivative M)=0)(j:H/a=M^3*R^4+M^4*T^4)(f:H=a*V^4+b*V^2+c)(a0:0<= ord x a)(r:1<= ord x b)(i:c=0\/3<= ord x c)(me:ord x M=1)(k0:0<= ord x k)(y:V≠0 -> ord x V<=0 -> 1-ord x V<= ord x k)(ka:(ord x a+1)/2<= ord x k) :
  max 0 (-ord x T)<= ord x k:=by
 obtain ⟨Hn,cap⟩:=u4a x g m n l unit j;rw[me] at cap
 have w:0<= ord x c:=by
  obtain z|z:=i
  .rw[z,uli]
  .omega
 by_cases tp:ord x T<0
 .rw[max_eq_right (by omega)]
  by_cases d:V=0\/1<= ord x V
  .have q:a*V^4=0\/3<= ord x (a*V^4):=by
    by_cases z:V=0
    .exact Or.inl (by rw[z,zero_pow (by decide:(4:ℕ)≠0),mul_zero])
    rw[ord_mul x g (pow_ne_zero _ z),ord_pow x z];exact Or.inr (by have v:=d.resolve_left z;omega)
   have t:b≠0:=fun z=>by rw[z,uli] at r;omega
   have s:b*V^2=0\/3<= ord x (b*V^2):=by
    by_cases z:V=0
    .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
    rw[ord_mul x t (pow_ne_zero _ z),ord_pow x z];exact Or.inr (by have v:=d.resolve_left z;omega)
   have o:=uAPt x (f ▸ Hn) q s i;rw[<-f] at o;omega
  .have p:V≠0:=fun z=>d (Or.inl z)
   have v0:ord x V<=0:=by by_contra! h;exact d (Or.inr (by omega))
   have e:=uAWa x g Hn f (by omega) w
   dsimp only at e;rw[max_eq_right (by omega)] at e
   have ks:=y p v0;obtain low|low:=le_total (ord x a-4*(-ord x V)) (-2*(-ord x V))
   .rw[min_eq_left low] at e
    omega
   .rw[min_eq_right low] at e
    omega
 .rw[max_eq_left (by omega)]
  omega
lemma uCIF (x:F) {a b c V H M R T k:E}(j:a≠0)(t:M≠0)(w:T≠0)(r:rationalDerivative M≠0)(unit:ord x (rationalDerivative M)=0)(q:H/a=M^3*R^4+M^4*T^4)(f:H=a*V^4+b*V^2+c)(a1:1<= ord x a)(y:3<= ord x b)(p:c=0\/5<= ord x c)(me:ord x M=1)(k4:4<= ord x k)(km:V≠0 -> ord x V<=0 -> 5-ord x V<= ord x k)(ka:(ord x a+3)/2+2<= ord x k) :
  max 0 (-ord x T)<= ord x k-4:=by
 obtain ⟨Hn,cap⟩:=u4a x j t w r unit q;rw[me] at cap;have n:b≠0:=fun z=>by rw[z,uli] at y;omega
 by_cases tp:ord x T<0
 .rw[max_eq_right (by omega)]
  by_cases g:V=0\/1<= ord x V
  .have i:a*V^4=0\/5<= ord x (a*V^4):=by
    by_cases z:V=0
    .exact Or.inl (by rw[z,zero_pow (by decide:(4:ℕ)≠0),mul_zero])
    rw[ord_mul x j (pow_ne_zero _ z),ord_pow x z];exact Or.inr (by have v:=g.resolve_left z;omega)
   have l:b*V^2=0\/5<= ord x (b*V^2):=by
    by_cases z:V=0
    .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
    rw[ord_mul x n (pow_ne_zero _ z),ord_pow x z];exact Or.inr (by have v:=g.resolve_left z;omega)
   have o:=uAPt x (f ▸ Hn) i l p;rw[<-f] at o;omega
  .have e:V≠0:=fun z=>g (Or.inl z)
   have v0:ord x V<=0:=by by_contra! h;exact g (Or.inr (by omega))
   let s:=min (ord x a+4*ord x V) (3+2*ord x V)
   have i:a*V^4=0\/s<= ord x (a*V^4):=by
    rw[ord_mul x j (pow_ne_zero _ e),ord_pow x e];have d:s<= ord x a+4*ord x V:=min_le_left _ _;exact Or.inr (by omega)
   have l:b*V^2=0\/s<= ord x (b*V^2):=by
    rw[ord_mul x n (pow_ne_zero _ e),ord_pow x e];have d:s<=3+2*ord x V:=min_le_right _ _;exact Or.inr (by omega)
   have cB:c=0\/s<= ord x c :=
    p.imp_right (fun hc=>by
     have d:s<=3+2*ord x V:=min_le_right _ _;omega)
   have m:s<= ord x H:=by
    rw[f];exact uAPt x (f ▸ Hn) i l cB
   have ks:=km e v0;obtain low|low:=le_total (ord x a+4*ord x V) (3+2*ord x V)
   .have d:s=ord x a+4*ord x V:=min_eq_left low
    rw[d] at m;omega
   .have d:s=3+2*ord x V:=min_eq_right low
    rw[d] at m;omega
 .rw[max_eq_left (by omega)]
  omega
end ProximityPrize.SubmissionBinaryLower.ubQ
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucP ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom
noncomputable def ukS {D:ubN}(S:ubh D)(p q:K[X]):E :=
 (planeMap q*planeValue S+planeMap p)/planeMap Ndom
noncomputable def uCZX {D:ubN}(S:ubh D)(p q:K[X]):ℕ :=
 (ratModel (ext (ukS S p q))).denom.natDegree
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0 :=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private lemma Mn:planeMap Ndom≠0:=nz _ (fun z=>by
 have h:=udu;rw[z,natDegree_zero] at h;omega)
lemma uCaT {D:ubN}(S:ubh D)(p q r:K[X])(bn:D.gj 1≠0)(qn:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(c:q^2=(D.gj 2*D.gj 1).derivative)(f:r^2=(D.gj 1*D.gj 0).derivative)(cap:∀ i,D.k i<=3)(x:L) :
  2*max 0 (-ord x (ext (ukS S p q)))<=
   ord x (ext (udG p q r))+4*ucY D x:=by
 let P:=ext (planeMap p);let Q:=ext (planeMap q);let R:=ext (planeMap r);let M:=ext (planeMap Ndom);let J:=ext (ukS S p q);let v:=ext (planeValue S);let k:=ext (udG p q r);have Qn:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn);have l:M≠0:=(_root_.map_ne_zero ext).mpr Mn;have kn:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 c f)
 have j:M*J=Q*v+P:=by
  have h:planeMap Ndom*ukS S p q=planeMap q*planeValue S+planeMap p:=by
   unfold ukS;rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
  simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have m:M^2*k=P^2+Q*R:=by
  have h:(planeMap Ndom)^2*udG p q r=
    (planeMap p)^2+planeMap q*planeMap r:=by
   unfold udG;rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,R,map_mul,map_pow,map_add] using congrArg ext h
 have P0:0<= ord x P:=by dsimp only[P];rw[ucj];positivity
 have w:0<= ord x Q:=by dsimp only[Q];rw[ucj];positivity
 have R0:0<= ord x R:=by dsimp only[R];rw[ucj];positivity
 have Pv:0<= ord x (P^2*v):=umt S 2 0 p p2 x;have Qv:0<= ord x (Q^2*v):=umt S 2 1 q c x;have Rv:0<= ord x (R^2*v):=umt S 1 0 r f x;change 2*max 0 (-ord x J)<= ord x k+4*ucY D x
 have o (e:ℤ) (e0:0<= e) (me:ord x M=e) (p:ucY D x=e) :
   2*max 0 (-ord x J)<= ord x k+4*ucY D x:=by
  rw[p];exact uCIP x Qn l kn j m e e0 me P0 w R0 Pv Qv Rv
 by_cases g:∃ i:I,x=jK (BinaryIRSProfile.domain i)
 .obtain ⟨i,ix⟩:=g
  have b:ord x M=1:=ulo x ⟨i,ix⟩
  by_cases hi:2<= D.k i
  .have al:ucY D x=0:=by
    unfold ucY;apply if_neg;intro hx;obtain ⟨n,h,eq⟩:=Finset.mem_map.mp hx;change jK (BinaryIRSProfile.domain n)=x at eq;have ni:=BinaryIRSProfile.domain.injective ((jK).injective (eq.trans ix));have t:=(Finset.mem_filter.mp h).2;rw[ni] at t;omega
   let y:=C (D.y i);let V:=ext (planeValue S+planeMap y);let a:=ext (planeMap (p+q*y));let R₀:=ext (planeMap (r+q*y^2));have Ve:V=v+ext (planeMap y):=by simp only[V,v,map_add]
   have s:a=P+Q*ext (planeMap y):=by simp only[a,P,Q,map_add,map_mul]
   have Re:R₀=R+Q*(ext (planeMap y))^2:=by simp only[R₀,R,Q,map_add,map_mul,map_pow]
   obtain ⟨e₁,e₂,_⟩:=uuy Q P R v (ext (planeMap y));have aa:M*J=Q*V+a:=by rw[Ve,s,e₁];exact j
   have ab:M^2*k=a^2+Q*R₀:=by rw[s,Re,e₂];exact m
   have P1:a=0\/1<= ord x a:=by
    rw[ix];apply uqD _ _ 1;have d:=(uAGg i hi p q r p2 c f).1;exact d.imp (by intro z;rw[z,map_zero]) (by intro z;rw[ord_algebraMap];exact_mod_cast z)
   obtain ⟨R2,mixed⟩:=uAH0 S p q r qn bn p2 c f i hi (cap i) x ix;have h:=uCIO x Qn l kn aa ab b w P1 R2 mixed;rw[al,mul_zero,add_zero];exact h
  .have al:ucY D x=1:=by
    unfold ucY;apply if_pos;exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   exact o 1 (by decide) b al
 .have b:=usX x g
  have al:ucY D x=0:=by
   unfold ucY;apply if_neg;intro h;obtain ⟨n,_,eq⟩:=Finset.mem_map.mp h;exact g ⟨n,eq.symm⟩
  exact o 0 (by decide) b al
