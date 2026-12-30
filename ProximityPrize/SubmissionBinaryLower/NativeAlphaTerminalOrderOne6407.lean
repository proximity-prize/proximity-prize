import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalData6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaSecondInfinity6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.NativeAlphaData
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 5900
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0 :=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T} {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
lemma TerminalData.det_ne (d:TerminalData A B r) :
  udG p q r≠0 :=
 d.det.symm ▸ pow_ne_zero _ d.root_ne
lemma TerminalData.S_ne (d:TerminalData A B r):d.S≠0:=mul_ne_zero d.det_ne d.direction_ne
lemma TerminalData.direction_degrees (d:TerminalData A B r)(g:D.gj 1≠0)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402) :
  let k:=spatialDegree (udG p q r);let h:=spatialDegree (rationalOdd A.layer.next);let d₂:=spatialDegree B.next
  spatialDegree d.S=k+spatialDegree d.direction /\
   2*spatialDegree d.S=2*k+2*spatialDegree R-1048576-h+d₂:=by
 let k:=udG p q r;let z:=planeMap (A.secondG B);have i:=nz _ d.secondG_ne;have f:=(A.uln B g width).2;have a:=congrArg spatialDegree d.R_eq;rw[uc8 i d.direction_ne,spatialDegree_algebraMap,f] at a;have b:=congrArg spatialDegree B.odd_eq;have e:=nz _ B.den_ne;rw[uc8 B.next_ne (pow_ne_zero _ e),udA e,spatialDegree_algebraMap] at b
 have c:spatialDegree d.S=spatialDegree k+spatialDegree d.direction :=
  uc8 d.det_ne d.direction_ne
 refine ⟨c,?_⟩;rw[c]
 push_cast at a b
 change 2*(spatialDegree k+spatialDegree d.direction)=
  2*spatialDegree k+2*spatialDegree R-1048576-spatialDegree (rationalOdd A.layer.next)+spatialDegree B.next
 linarith only[a,b]
lemma TerminalData.signed_degree_rows (d:TerminalData A B r)(bn:D.gj 1≠0)(t:q≠0)(q2:q^2=(D.gj 2*D.gj 1).derivative)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402) :
  let k:=spatialDegree (udG p q r);let e:=spatialDegree (planeMap q*ud5 s q r);let φ:=spatialDegree (rationalOdd (udN D));let d₁:=spatialDegree A.layer.next;let d₂:=spatialDegree B.next;let o:=spatialDegree A.P
  e=1048576+φ+d₁+o-d₂+2*spatialDegree d.S-2*k /\
   2*spatialDegree (A.terminalD B)=o+d₂ /\
   k=2*spatialDegree A.terminalK:=by
 let W:=planeMap (A.cross B);let g:=planeMap (C A.gamma);let c:=planeMap A.G;let E₀:=planeMap q*ud5 s q r;let k:=udG p q r;have a:=nz _ d.cross_ne;have gn:=nz _ (C_ne_zero.mpr A.gamma_ne);have qN:=nz _ t;have y:planeMap q=A.layer.next*c^2:=A.layer.wronskian;have l:c≠0:=fun z=>qN (by rw[y,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have n:A.phi≠0:=d.phi_eq.symm ▸ mul_ne_zero (mul_ne_zero gn a) d.direction_ne;have b:=congrArg spatialDegree (A.cross_eq B);change spatialDegree A.P=spatialDegree (B.next*W^2) at b;rw[uc8 B.next_ne (pow_ne_zero _ a),udA a] at b;have m:spatialDegree g=0:=by dsimp only[g];rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 have v:spatialDegree c=524288+(A.layer.den.natDegree:ℤ):=by
  dsimp only[c];rw[spatialDegree_algebraMap,A.G_degree bn t q2 width]
  push_cast
  ring
 have i:=congrArg spatialDegree d.phi_eq;change spatialDegree A.phi=spatialDegree (g*W*d.direction) at i;rw[uc8 (mul_ne_zero gn a) d.direction_ne,uc8 gn a,m,zero_add] at i;have f:=congrArg spatialDegree d.E_eq;change spatialDegree E₀=spatialDegree ((A.layer.next*c*A.phi)^2) at f
 rw[udA (mul_ne_zero (mul_ne_zero A.layer.next_ne l) n),
  uc8 (mul_ne_zero A.layer.next_ne l) n,uc8 A.layer.next_ne l,v] at f
 have h:=congrArg spatialDegree A.layer.odd_eq;have yn:=nz _ A.layer.den_ne;rw[uc8 A.layer.next_ne (pow_ne_zero _ yn),udA yn,spatialDegree_algebraMap] at h;have j:=congrArg spatialDegree d.det;rw[udA d.root_ne] at j
 have w:spatialDegree (A.terminalD B)=spatialDegree B.next+spatialDegree W:=by
  unfold terminalD terminalCross;rw[uc8 B.next_ne (mul_ne_zero gn a),uc8 gn a,m,zero_add]
 have x:spatialDegree d.S=spatialDegree k+spatialDegree d.direction :=
  uc8 d.det_ne d.direction_ne
 refine ⟨?_,?_,?_⟩
 .change spatialDegree E₀=1048576+spatialDegree (rationalOdd (udN D))+
   spatialDegree A.layer.next+spatialDegree A.P-spatialDegree B.next+2*spatialDegree d.S-2*spatialDegree k
  push_cast at f b h
  linarith only[f,i,b,h,x]
 .rw[w]
  push_cast at b
  linarith only[b]
 .push_cast at j
  exact j
lemma TerminalData.resultant_degree_cap (d:TerminalData A B r)(p2:p^2=(D.gj 2*D.gj 0).derivative)(f:q^2=(D.gj 2*D.gj 1).derivative)(g:r^2=(D.gj 1*D.gj 0).derivative) :
  ((D.gj 2).natDegree:ℤ)+spatialDegree A.layer.next-2*spatialDegree B.next+
   4*spatialDegree d.S+2097176<=9*((D.W_F:ℤ)-5242874):=by
 let c:=alphaY (C A.eta) B.num B.den;have un:planeMap c≠0:=nz _ (uic B.coprime).ne_zero;have an:=nz _ D.ucc
 have b:planeMap Ndom≠0:=nz _ (fun z=>by
  have l:=udu;rw[z,natDegree_zero] at l;omega)
 have a:=nz _ (C_ne_zero.mpr A.gamma_ne)
 have j:5242874<= D.W_F:=by
  have h:=D.hWF_lo;change 5242875<= D.W_F+1 at h;omega
 have yd:=congrArg spatialDegree B.factor;change spatialDegree A.layer.next=spatialDegree (B.next^2*planeMap c) at yd
 rw[uc8 (pow_ne_zero 2 B.next_ne) un,udA B.next_ne,
  spatialDegree_algebraMap] at yd
 have e:=congrArg spatialDegree (d.resultant p2 f g)
 change spatialDegree (planeMap D.ResY)=spatialDegree
  ((planeMap (C A.gamma))^4*(planeMap Ndom)^11*planeMap (D.gj 2)*planeMap c*d.S^4) at e
 rw[uc8 (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (pow_ne_zero 4 a) (pow_ne_zero 11 b)) an) un) (pow_ne_zero 4 d.S_ne),
  uc8 (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 a) (pow_ne_zero 11 b)) an) un,
  uc8 (mul_ne_zero (pow_ne_zero 4 a) (pow_ne_zero 11 b)) an,
  uc8 (pow_ne_zero 4 a) (pow_ne_zero 11 b),
  udA a,udA b,udA d.S_ne,
  spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
  spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,udu] at e
 have i:=D.uABI;change D.ResY.natDegree<=9*D.W_F-26214375+5 at i
 push_cast at yd e
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.NativeAlphaData
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5700
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private lemma uDil (x:F) {u v w:E}(n:ℤ)(d:u+v+w≠0)(a:u=0\/n<=ord x u)(b:v=0\/n<=ord x v)(c:w=0\/n<=ord x w) :
  n<=ord x (u+v+w):=by by_cases z:u+v=0;{rw[z,zero_add] at d ⊢;exact c.resolve_left d};have h:=uhn x z a b;rw[min_self] at h;simpa only[min_self] using uhn x d (Or.inr h) c
lemma uARi (x:F) {a b c V H M R T:E}(g:a≠0)(bn:b≠0)(k:M≠0)(Tn:T≠0)(Md:rationalDerivative M≠0)(y:ord x (rationalDerivative M)=0)(norm:H/a=M^3*R^4+M^4*T^4)(p:H=a*V^4+b*V^2+c)(e i m:ℤ)(r:ord x M=e)(s:V=0\/e-i-m<=ord x V)(cO:c=0\/3*(e-i)<=ord x c) :
  let α:=ord x a;let h:=ord x b-e;let d:=max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h));let W:=R^4+M*T^4
  W≠0 /\ -d<=ord x W /\ -(d+1)<=4*ord x T:=by
 let α:=ord x a;let h:=ord x b-e;let d:=max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h));let W:=R^4+M*T^4;let n:=α+3*e-d;obtain ⟨Hn,TH⟩:=u4a x g k Tn Md y norm;rw[r] at TH;have t:α+3*i<=d:=le_max_left _ _;have v:4*m+4*i-e<=d:=(le_max_left _ _).trans (le_max_right _ _);have w:2*m+α+2*i-h<=d:=(le_max_right _ _).trans (le_max_right _ _)
 have aV:a*V^4=0\/n<=ord x (a*V^4):=by
  by_cases z:V=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(4:ℕ)≠0),mul_zero])
  rw[ord_mul x g (pow_ne_zero _ z),ord_pow x z];have j:=s.resolve_left z
  right
  change n<=α+4*ord x V;unfold n;linarith only[j,v]
 have bV:b*V^2=0\/n<=ord x (b*V^2):=by
  by_cases z:V=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
  rw[ord_mul x bn (pow_ne_zero _ z),ord_pow x z];have j:=s.resolve_left z
  right
  have bh:ord x b=h+e:=by unfold h;ring
  change n<=ord x b+2*ord x V;unfold n;linarith only[j,w,bh]
 have c':c=0\/n<=ord x c:=cO.imp_right (by
  intro h;unfold n;linarith only[t,h])
 have f:=uDil x n (p ▸ Hn) aV bV c';rw[<-p] at f;have o:H/a=M^3*W:=by unfold W;rw[norm];ring
 have q:W≠0:=fun z=>div_ne_zero Hn g (by rw[o,z,mul_zero])
 have l:=congrArg (ord x) o;rw[ord_div x Hn g,ord_mul x (pow_ne_zero _ k) q,ord_pow x k,r] at l;change ord x H-α=3*e+ord x W at l;refine ⟨q,?_,?_⟩
 .change -d<=ord x W
  unfold n at f;linarith only[l,f]
 .change -(d+1)<=4*ord x T
  change ord x H-α<=3*e+4*ord x T+1 at TH;unfold n at f;linarith only[TH,f]
lemma uAo7 (x:F) {R T W d num source lam Φ:E}(m:R≠0)(c:T≠0)(n:W≠0)(e:d≠0)(l:num≠0)(g:source≠0)(i:lam≠0)(Φn:Φ≠0)(k:Φ=d*R+num*T)(o:Φ^4+lam*source*T^4=d^4*W)(p:ord x lam=0)(b:ℤ)(bound : -b<=ord x W) :
  let a:=max 0 (-ord x Φ)
  0<a ->
   a <= max (-(ord x d+ord x R)) (-(ord x num+ord x T)) /\
   4*a <= max (b-4*ord x d) (-ord x source-4*ord x T):=by
 let a:=max 0 (-ord x Φ)
 change 0<a ->
  a <= max (-(ord x d+ord x R)) (-(ord x num+ord x T)) /\
   4*a <= max (b-4*ord x d) (-ord x source-4*ord x T)
 intro q;have z:a= -ord x Φ:=by unfold a;rw[max_eq_right (by unfold a at q;omega)]
 have f:=ulG x (mul_ne_zero e m) (mul_ne_zero l c)
  (k ▸ Φn)
 rw[<-k,ord_mul x e m,ord_mul x l c] at f;have four:Φ^4=d^4*W+lam*source*T^4:=by rw[<-o,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have upper:=ulG x (mul_ne_zero (pow_ne_zero _ e) n)
  (mul_ne_zero (mul_ne_zero i g) (pow_ne_zero _ c)) (four ▸ pow_ne_zero _ Φn)
 rw[<-four,ord_mul x (pow_ne_zero _ e) n,ord_mul x (mul_ne_zero i g) (pow_ne_zero _ c),
  ord_mul x i g,ord_pow x e,ord_pow x c,ord_pow x Φn,p,zero_add] at upper
 have j:min (4*ord x d-b) (ord x source+4*ord x T)<=4*ord x Φ :=
  (min_le_min (by omega) (by omega)).trans upper
 refine ⟨?_,?_⟩
 .rw[z]
  obtain h|h:=le_total (ord x d+ord x R) (ord x num+ord x T)
  .rw[min_eq_left h] at f
   exact (by omega : -ord x Φ <= -(ord x d+ord x R)).trans (le_max_left _ _)
  .rw[min_eq_right h] at f
   exact (by omega : -ord x Φ <= -(ord x num+ord x T)).trans (le_max_right _ _)
 .rw[z]
  obtain h|h:=le_total (4*ord x d-b) (ord x source+4*ord x T)
  .rw[min_eq_left h] at j
   exact (by omega:4*(-ord x Φ)<=b-4*ord x d).trans (le_max_left _ _)
  .rw[min_eq_right h] at j
   exact (by omega:4*(-ord x Φ) <= -ord x source-4*ord x T).trans (le_max_right _ _)
lemma uAZc (x:F) {a p q v M gamma R:E}(d:a≠0)(l:q≠0)(b:M≠0)(γn:gamma≠0)(c:R≠0)(γ0:ord x gamma=0)(g:q*v+p=M*a*(gamma*R)^2)(e i m:ℤ)(j:ord x M=e)(m0:0 <= m)(w:0<=ord x q)(s:v=0\/e-i-m<=ord x v)(k:p=0\/(m+1)/2+(e-i)<=ord x p)(n:0 < m -> v≠0/\ord x v=e-i-m) :
  min ((m+1)/2) (ord x q-m)-i<=ord x a+2*ord x R /\
  (ord x q-m<(m+1)/2 -> ord x q-m-i-ord x a=2*ord x R):=by
 have r:q*v=0\/ord x q+e-i-m<=ord x (q*v):=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,mul_zero])
  have h:=s.resolve_left z;rw[ord_mul x l z];exact Or.inr (by omega)
 have f:=uhn x (g.symm ▸
  mul_ne_zero (mul_ne_zero b d) (pow_ne_zero _ (mul_ne_zero γn c))) r k
 rw[g,ord_mul x (mul_ne_zero b d) (pow_ne_zero _ (mul_ne_zero γn c)),
  ord_mul x b d,ord_pow x (mul_ne_zero γn c),ord_mul x γn c,γ0,zero_add,j] at f
 constructor
 .obtain h|h:=le_total (ord x q-m) ((m+1)/2)
  .rw[min_eq_right h]
   rw[min_eq_left (by omega)] at f
   omega
  .rw[min_eq_left h]
   rw[min_eq_right (by omega)] at f
   omega
 .intro h
  have o:0 < m:=by omega
  obtain ⟨vn,vo⟩:=n o;have t:p=0\/ord x q+ord x v<ord x p:=k.imp_right (by rw[vo];omega)
  have eq:=(uAAp x l vn b d γn γ0 g t).2;rw[vo,j] at eq;omega
end
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4700
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma u85 (x:F) {u p:E}(c:rationalDerivative u=p^2)(n:ℤ)(d:u=0\/n<= ord x u):p=0\/n/2<= ord x p:=by by_cases a:p=0;{exact Or.inl a};have b:rationalDerivative u≠0:=c.symm ▸ pow_ne_zero 2 a;have un:u≠0:=fun z=>b (by rw[z,umm]);have bound:=usS x un b n (d.resolve_left un);rw[c,ord_pow x a] at bound;exact Or.inr (by omega)
lemma uAPx (x:F) {p q r M k:E}(i:q≠0)(b:M≠0)(d:k≠0)(c:M^2*k=p^2+q*r)(a:ℤ)(g:p=0\/a<=2*ord x p)(h:r=0\/a<= ord x q+ord x r) :
  a-2*ord x M<= ord x k:=by
 have e:p^2=0\/a<= ord x (p^2):=by
  by_cases z:p=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[ord_pow x z];exact Or.inr (g.resolve_left z)
 have f:q*r=0\/a<= ord x (q*r):=by
  by_cases z:r=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x i z];exact Or.inr (h.resolve_left z)
 have s:=uhn x (c ▸ mul_ne_zero (pow_ne_zero _ b) d) e f;rw[min_self,<-c,ord_mul x (pow_ne_zero _ b) d,ord_pow x b] at s;omega
lemma uDiA (a h m k u z e i:ℤ)(b:i=0\/i=1)(g:0<= e)(m0:0 <= m)(j : -i<= h)(l:m<= k+2*i)(f:a/2<= k+2*i)(n:z<=1)(c : -(max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h)))<= z+4*u) :
  -3*i<= k+u:=by
 have d:0<= k+2*i:=by omega
 have bound:(max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h)))<=4*(k+2*i)+1+3*i:=by
  apply max_le
  .omega
  apply max_le
  .rcases b with z|z<;>omega
  .omega
 rcases b with z|z<;>omega
lemma uBO8 (a h m k u z:ℤ)(m0:0 <= m)(h0 : -1<= h)(g:z<=1)(f:m<= k+2)(e:a/2<= k+2)(b :
   (m<= k+1 /\ -(max (a+2) (max (4*m+3) (2*m+a+2-h)))<= z+4*u) \/
   (-(a+2)<= z+4*u/\(k= -2 -> a+z<=1))) :
  -2<= k+u:=by
 rcases b with ⟨mB,ord⟩|⟨ord,except⟩
 .have d:0<= k+1:=by omega
  have up:max (a+2) (max (4*m+3) (2*m+a+2-h))<=4*(k+2)+2:=by
   apply max_le<;>try omega
  omega
 .by_cases c:k= -2
  .have h:=except c
   omega
  .omega
private lemma uBPC (x:F) {a b c v H:E}(k:a≠0)(m:b≠0)(f:H≠0)(d:H=a*v^4+b*v^2+c)(n e:ℤ)(h:v=0\/e<= ord x v)(o:n<= ord x a+4*e)(p:n<= ord x b+2*e)(g:c=0\/n<= ord x c) :
  n<= ord x H:=by
 have j:a*v^4=0\/n<= ord x (a*v^4):=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(4:ℕ)≠0),mul_zero])
  rw[ord_mul x k (pow_ne_zero 4 z),ord_pow x z];have v:=h.resolve_left z;exact Or.inr (by omega)
 have l:b*v^2=0\/n<= ord x (b*v^2):=by
  by_cases z:v=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
  rw[ord_mul x m (pow_ne_zero 2 z),ord_pow x z];have v:=h.resolve_left z;exact Or.inr (by omega)
 by_cases z:a*v^4+b*v^2=0
 .rw[d,z,zero_add] at f ⊢
  exact g.resolve_left f
 have left:=uhn x z j l;rw[min_self] at left;have i:=uhn x (d ▸ f) (Or.inr left) g;rwa[min_self,<-d] at i
lemma uDh9 (x:F) {a b c v p q r M k U H:E}(f:a≠0)(i:b≠0)(d:q≠0)(t:M≠0)(n:k≠0)(hn:H≠0)(aa:H=a*v^4+b*v^2+c)(l:M^2*k=p^2+q*r)(s:ord x M=1)(a0:0<= ord x a)(b0:0<= ord x b)(j:c=0\/1<= ord x c)(pd:rationalDerivative (a*c)=p^2)(qd:rationalDerivative (a*b)=q^2)(rd:rationalDerivative (b*c)=r^2)(qV:0<= ord x (q^2*v))(ae:v≠0 -> (p=0\/1<=2*ord x p+ord x v)/\(r=0\/1<=2*ord x r+ord x v))(o g y z ad:ℤ)(o0 : -1<= o)(g0:0<= g)(y0:0<= y)(y1:y<=1)(z1:z<=1)(fB:o=2*ad+z)(fA:ord x a+ord x b-1=2*o+y)(qB:ord x q=o+2*g)(hB:ord x H=ord x a+3+z+4*ord x U) :
  -2<= ord x k+ord x U:=by
 let α:=ord x a;let β:=ord x b;let θ:=ord x q;let h:=β-1;have af:0<=α:=a0;have ag:0<=β:=b0
 have pC:p=0\/(α+1)/2<= ord x p:=by
  apply u85 x pd
  by_cases z:c=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x f z];have cO:=j.resolve_left z;exact Or.inr (by unfold α;omega)
 have qC:(α+β)/2<=θ:=(u85 x qd (α+β)
  (Or.inr (by rw[ord_mul x f i]))).resolve_left d
 have rC:r=0\/(β+1)/2<= ord x r:=by
  apply u85 x rd
  by_cases z:c=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x i z];have cO:=j.resolve_left z;exact Or.inr (by unfold β;omega)
 have kC:=uAPx x d t n l (α/2)
  (pC.imp_right (by omega)) (rC.imp_right (by intro rO;change _<=θ+_;omega))
 rw[s] at kC
 have ab (fit:v=0\/1<= ord x v) : -2<= ord x k+ord x U:=by
  have lo:=uBPC x f i hn aa 1 1 fit
   (by omega) (by omega) j
  rw[hB] at lo
  have ex (k2:ord x k= -2):α+z<=1:=by
   by_contra! ex
   have a1:α=1:=by omega
   have ah:z=1:=by omega
   change α+β-1=2*o+y at fA;have op:1<= o:=by omega
   have bp:2<=β:=by omega
   have qp:1<=θ:=by change θ=o+2*g at qB;omega
   have kd:=uAPx x d t n l 2
    (pC.imp_right (by omega)) (rC.imp_right (by intro rO;change _<=θ+_;omega))
   rw[s,k2] at kd;omega
  have h' : -(α+2)<= z+4*ord x U:=by change 1<=α+3+z+4*ord x U at lo;omega
  exact uBO8 α h 0 (ord x k) (ord x U) z (by omega)
   (by unfold h;omega) z1 (by omega) (by omega) (Or.inr ⟨h',ex⟩)
 by_cases fit:v=0\/1<= ord x v
 .exact ab fit
 have vn:v≠0:=fun e=>fit (Or.inl e)
 have v0:ord x v<=0:=by by_contra! h;exact fit (Or.inr (by omega))
 let m:=-ord x v;have w:ord x v= -m:=by unfold m;ring
 have m0:0 <= m:=by unfold m;omega
 obtain ⟨pV,rV⟩:=ae vn;rw[ord_mul x (pow_ne_zero _ d) vn,ord_pow x d,w] at qV;rw[w] at pV rV
 have ac:=uAPx x d t n l (m+1)
  (pV.imp_right (by omega)) (rV.imp_right (by omega))
 rw[s] at ac;let P:=max (α+2) (max (4*m+3) (2*m+α+2-h));have aP:α+2<= P:=le_max_left _ _;have mP:4*m+3<= P:=(le_max_left _ _).trans (le_max_right _ _);have bP:2*m+α+2-h<= P:=(le_max_right _ _).trans (le_max_right _ _)
 have wO:α+3-P<= ord x H:=by
  apply uBPC x f i hn aa _ (-m) (Or.inr (by rw[w]))
  .change α+3-P<=α+4*(-m)
   omega
  .change α+3-P<=β+2*(-m)
   unfold h at bP;omega
  .exact j.imp_right (by omega)
 rw[hB] at wO;have uC : -P<= z+4*ord x U:=by change α+3-P<=α+3+z+4*ord x U at wO;omega
 exact uBO8 α h m (ord x k) (ord x U) z m0
  (by unfold h;omega) z1 (by omega) (by omega) (Or.inl ⟨by omega,uC⟩)
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open ubl ucP
open Polynomial ubY ujA udk ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 5800
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
lemma uDLs {D:ubN}(s:ubh D)(i j:Fin 3)(p:K[X])(b:p^2=(D.gj i*D.gj j).derivative)(y:K[X])(x:L):
  0<= ord x ((ext (planeMap p))^2*ext (planeValue s+planeMap y)):=by
 have h:=uy7 s i j;rw[<-b,map_pow] at h
 have a:(planeMap p)^2*(planeValue s+planeMap y)=
  planeMap (D.gj i*(D.Pj j).comp (X^2)+D.gj j*(D.Pj i).comp (X^2)+p^2*y):=by
  simp only[mul_add,h,map_add,map_mul,map_pow]
 have m:=congrArg (ord x ∘ ext) a;simp only[Function.comp_apply,map_pow,map_mul,ucj] at m;rw[m];positivity
lemma uBGE {D:ubN}(p q r d:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(e:q^2=(D.gj 2*D.gj 1).derivative)(f:r^2=(D.gj 1*D.gj 0).derivative):
  let a:=ext (planeMap (D.gj 2));let b:=ext (planeMap (D.gj 1));let c:=ext (planeMap (D.f1.eval d))
  rationalDerivative (a*c)=(ext (planeMap (p+q*d)))^2 /\
  rationalDerivative (a*b)=(ext (planeMap q))^2 /\
  rationalDerivative (b*c)=(ext (planeMap (r+q*d^2)))^2:=by
 have g:(p+q*d)^2=(D.gj 2*D.f1.eval d).derivative:=
  (urZ p q r d p2 e f).1
 have rA:(r+q*d^2)^2=(D.gj 1*D.f1.eval d).derivative:=
  (urZ p q r d p2 e f).2
 dsimp only;constructor
 .rw[<-map_mul,<-map_mul,uh8,ufU,<-g,map_pow,map_pow]
 constructor
 .rw[<-map_mul,<-map_mul,uh8,ufU,<-e,map_pow,map_pow]
 .rw[<-map_mul,<-map_mul,uh8,ufU,<-rA,map_pow,map_pow]
lemma uDiK {F:Type*} [Field F] [CharP F 2](M k p q r y:F)(a:M^2*k=p^2+q*r):
  M^2*k=(p+q*y)^2+q*(r+q*y^2):=by rw[add_pow_char _ _ 2];linear_combination a-(q^2*y^2)*CharTwo.two_eq_zero (R:=F)
lemma uAGq (p q r y:K[X]):
  (ext (planeMap Ndom))^2*ext (udG p q r)=
   (ext (planeMap (p+q*y)))^2+ext (planeMap q)*ext (planeMap (r+q*y^2)):=by
 have b:Ndom≠0:=fun z=> by
  have h:=udu;rw[z,natDegree_zero] at h;omega
 have h:(planeMap Ndom)^2*udG p q r=(planeMap p)^2+planeMap q*planeMap r:=by
  unfold udG;rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ (nz _ b))]
 have a:=congrArg ext h;simp only[map_add,map_mul,map_pow] at a ⊢;exact uDiK _ _ _ _ _ _ a
private lemma uCdD {D:ubN}(s:ubh D)(i:I)(e:D.k i=1)(p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(l:q^2=(D.gj 2*D.gj 1).derivative)(m:r^2=(D.gj 1*D.gj 0).derivative)(o:planeValue s+planeMap (C (D.y i))≠0):
  let x:=BinaryIRSProfile.domain i;let y:=C (D.y i);let V:=planeValue s+planeMap y;let P:=planeMap (p+q*y);let R:=planeMap (r+q*y^2)
  (P=0\/1<=2*ord x P+ord x V)/\(R=0\/1<=2*ord x R+ord x V):=by
 let x:=BinaryIRSProfile.domain i;let y:=C (D.y i);let c:=D.f1.eval y;let δ:=s.p.comp (X^2);let u:=s.R+δ*y;let V:=planeValue s+planeMap y;have f:δ≠0:=fun z=> s.hp ((uhb _).mp z)
 have g:V=planeMap u/planeMap δ:=by
  unfold V u;change planeMap s.R/planeMap δ+planeMap y=_;rw[map_add,map_mul,add_div];field_simp[nz _ f]<;>ring
 have un:u≠0:=fun z=> o (by change V=0;rw[g,z,map_zero,zero_div])
 have n:(X-C x)^8∣y-C (D.y i):=by unfold y;rw[sub_self];exact dvd_zero _
 obtain ⟨dc,db,da⟩:=u0q s i (by omega) y derivative_C n
 have d (b w:K[X]) (sq:w^2=(b*c).derivative) (j:ℕ)
   (dw:(X-C x)^j*δ∣(b*u).derivative):
   planeMap w=0\/1<=2*ord x (planeMap w)+ord x V:=by
  by_cases a:w=0
  .exact Or.inl (by rw[a,map_zero])
  have t:c≠0:=fun z=> pow_ne_zero 2 a (by rw[sq,z,mul_zero,derivative_zero])
  have v:1<= c.rootMultiplicity x:=by
   have c:=(le_rootMultiplicity_iff t).mpr (uqS i);rw[e] at c;exact c
  have h:=uw6 x b c u δ w j (2*D.k i) un f a sq dw dc;rw[<-g,e] at h
  right
  rw[ord_algebraMap];exact (le_min (by omega) (by omega)).trans h
 exact ⟨d _ _ (urZ p q r y p2 l m).1 _ da,
  d _ _ (urZ p q r y p2 l m).2 _ db⟩
lemma uAVf {D:ubN}(s:ubh D)(i:I)(b:D.k i=1)(p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(c:q^2=(D.gj 2*D.gj 1).derivative)(d:r^2=(D.gj 1*D.gj 0).derivative)(x:L)(ix:x=jK (BinaryIRSProfile.domain i)):
  let y:=C (D.y i);let V:=ext (planeValue s+planeMap y);let P:=ext (planeMap (p+q*y));let R:=ext (planeMap (r+q*y^2))
  V≠0->(P=0\/1<=2*ord x P+ord x V)/\(R=0\/1<=2*ord x R+ord x V):=by dsimp only;intro f;have a:planeValue s+planeMap (C (D.y i))≠0:=fun e=> f (by rw[e,map_zero]);obtain ⟨pa,ra⟩:=uCdD s i b p q r p2 c d a;rw[ix,ord_extend jK _ _ a];constructor;{by_cases z:planeMap (p+q*C (D.y i))=0;{exact Or.inl (by rw[z,map_zero])};exact Or.inr (by rw[ord_extend jK _ _ z];exact pa.resolve_left z)};{by_cases z:planeMap (r+q*(C (D.y i))^2)=0;{exact Or.inl (by rw[z,map_zero])};exact Or.inr (by rw[ord_extend jK _ _ z];exact ra.resolve_left z)}
