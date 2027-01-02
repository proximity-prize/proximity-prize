import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalData6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaSecondInfinity6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.CQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 5900
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}{B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
lemma OR.bis(d:OR A B r):
  PE p q r≠0:=
 d.det.symm ▸ pow_ne_zero _ d.root_ne
lemma OR.aL9(d:OR A B r):d.S≠0:=mul_ne_zero d.bis d.direction_ne
lemma OR.ib0(d:OR A B r)(h:D.gj 1≠0)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681):
  let k:=jO (PE p q r)
  let j:=jO (Hj A.lU.next)
  let f:=jO B.next
  jO d.S=k+jO d.direction /\
   2*jO d.S=2*k+2*jO R-1048576-j+f:=by
 let k:=PE p q r
 let z:=ji (A.tA B)
 have l:=nz _ d.secondG_ne
 have c:=(A.uln B h width).2
 have a:=congrArg jO d.R_eq
 rw[EU l d.direction_ne,spatialDegree_algebraMap,c] at a
 have b:=congrArg jO B.odd_eq
 have g:=nz _ B.abU
 rw[EU B.next_ne (pow_ne_zero _ g),El g,spatialDegree_algebraMap] at b
 have e:jO d.S=jO k+jO d.direction:=
  EU d.bis d.direction_ne
 refine⟨e,?_⟩
 rw[e]
 push_cast at a b
 change 2*(jO k+jO d.direction)=
  2*jO k+2*jO R-1048576-jO (Hj A.lU.next)+jO B.next
 linarith only[a,b]
lemma OR.elq(d:OR A B r)(Q:D.gj 1≠0)(N:q≠0)
  (R:q^2=(D.gj 2*D.gj 1).derivative)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681):
  let k:=jO (PE p q r)
  let e:=jO (ji q*Uy s q r)
  let φ:=jO (Hj (St D))
  let w:=jO A.lU.next
  let l:=jO B.next
  let M:=jO A.P
  e=1048576+φ+w+M-l+2*jO d.S-2*k /\
   2*jO (A.aeo B)=M+l /\
   k=2*jO A.adO:=by
 let W:=ji (A.ab7 B)
 let g:=ji (C A.gamma)
 let y:=ji A.G
 let j:=ji q*Uy s q r
 let k:=PE p q r
 have o:=nz _ d.a2g
 have x:=nz _ (C_ne_zero.mpr A.gamma_ne)
 have T:=nz _ N
 have J:ji q=A.lU.next*y^2:=A.lU.wronskian
 have H:y≠0:=fun z=>T (by rw[J,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have n:A.phi≠0:=d.amv.symm ▸ mul_ne_zero (mul_ne_zero x o) d.direction_ne
 have a:=congrArg jO (A.aIC B)
 change jO A.P=jO (B.next*W^2) at a
 rw[EU B.next_ne (pow_ne_zero _ o),El o] at a
 have m:jO g=0:=by dsimp only[g];rw[spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
 have t:jO y=524288+(A.lU.den.natDegree:ℤ):=by
  dsimp only[y]
  rw[spatialDegree_algebraMap,A.cuo Q N R width]
  push_cast
  ring
 have c:=congrArg jO d.amv
 change jO A.phi=jO (g*W*d.direction) at c
 rw[EU (mul_ne_zero x o) d.direction_ne,EU x o,m,zero_add] at c
 have f:=congrArg jO d.E_eq
 change jO j=jO ((A.lU.next*y*A.phi)^2) at f
 rw[El (mul_ne_zero (mul_ne_zero A.lU.next_ne H) n),
  EU (mul_ne_zero A.lU.next_ne H) n,EU A.lU.next_ne H,t] at f
 have b:=congrArg jO A.lU.odd_eq
 have O:=nz _ A.lU.abU
 rw[EU A.lU.next_ne (pow_ne_zero _ O),El O,spatialDegree_algebraMap] at b
 have h:=congrArg jO d.det
 rw[El d.root_ne] at h
 have u:jO (A.aeo B)=jO B.next+jO W:=by
  unfold aeo arz
  rw[EU B.next_ne (mul_ne_zero x o),EU x o,m,zero_add]
 have v:jO d.S=jO k+jO d.direction:=
  EU d.bis d.direction_ne
 refine⟨?_,?_,?_⟩
 ·change jO j=1048576+jO (Hj (St D))+
   jO A.lU.next+jO A.P-jO B.next+2*jO d.S-2*jO k
  push_cast at f a b
  linarith only[f,c,a,b,v]
 ·rw[u]
  push_cast at a
  linarith only[a]
 ·push_cast at h
  exact h
lemma OR.ibk(d:OR A B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (k:q^2=(D.gj 2*D.gj 1).derivative)(m:r^2=(D.gj 1*D.gj 0).derivative):
  ((D.gj 2).natDegree:ℤ)+jO A.lU.next-2*jO B.next+
   4*jO d.S+2097176<=9*((D.W_F:ℤ)-5242874):=by
 let a:=Kr (C A.eta) B.num B.den
 have g:ji a≠0:=nz _ (uic B.coprime).ne_zero
 have e:=nz _ D.GV
 have c:ji jF≠0:=nz _ (fun z=>by
  have l:=UZ
  rw[z,natDegree_zero] at l
  omega)
 have b:=nz _ (C_ne_zero.mpr A.gamma_ne)
 have o:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  change 5242875<=D.W_F+1 at h
  omega
 have j:=congrArg jO B.factor
 change jO A.lU.next=jO (B.next^2*ji a) at j
 rw[EU (pow_ne_zero 2 B.next_ne) g,El B.next_ne,
  spatialDegree_algebraMap] at j
 have f:=congrArg jO (d.resultant p2 k m)
 change jO (ji D.ResY)=jO
  ((ji (C A.gamma))^4*(ji jF)^11*ji (D.gj 2)*ji a*d.S^4) at f
 rw[EU (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (pow_ne_zero 4 b) (pow_ne_zero 11 c)) e) g) (pow_ne_zero 4 d.aL9),
  EU (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 b) (pow_ne_zero 11 c)) e) g,
  EU (mul_ne_zero (pow_ne_zero 4 b) (pow_ne_zero 11 c)) e,
  EU (pow_ne_zero 4 b) (pow_ne_zero 11 c),
  El b,El c,El d.aL9,
  spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
  spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,UZ] at f
 have n:=D.cLK
 change D.ResY.natDegree<=9*D.W_F-26214375+5 at n
 push_cast at j f
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.CQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5700
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private lemma nWy(x:F){u v w:E}(n:ℤ)(d:u+v+w≠0)
  (a:u=0\/n<=ord x u)(b:v=0\/n<=ord x v)(c:w=0\/n<=ord x w):
  n<=ord x (u+v+w):=by
 by_cases z:u+v=0
 ·rw[z,zero_add] at d ⊢
  exact c.resolve_left d
 have h:=uhn x z a b
 rw[min_self] at h
 simpa only[min_self] using uhn x d (Or.inr h) c
lemma edA(x:F){a b c V H M R T:E}
  (q:a≠0)(G:b≠0)(s:M≠0)(A:T≠0)
  (y:rationalDerivative M≠0)(r:ord x (rationalDerivative M)=0)
  (norm:H/a=M^3*R^4+M^4*T^4)(k:H=a*V^4+b*V^2+c)
  (e i m:ℤ)(v:ord x M=e)
  (w:V=0\/e-i-m<=ord x V)(N:c=0\/3*(e-i)<=ord x c):
  let α:=ord x a
  let h:=ord x b-e
  let d:=max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
  let W:=R^4+M*T^4
  W≠0/\-d<=ord x W/\-(d+1)<=4*ord x T:=by
 let α:=ord x a
 let h:=ord x b-e
 let d:=max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
 let W:=R^4+M*T^4
 let n:=α+3*e-d
 obtain⟨Hn,TH⟩:=u4a x q s A y r norm
 rw[v] at TH
 have l:α+3*i<=d:=le_max_left _ _
 have o:4*m+4*i-e<=d:=(le_max_left _ _).trans (le_max_right _ _)
 have p:2*m+α+2*i-h<=d:=(le_max_right _ _).trans (le_max_right _ _)
 have B:a*V^4=0\/n<=ord x (a*V^4):=by
  by_cases z:V=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(4:ℕ)≠0),mul_zero])
  rw[sC x q (pow_ne_zero _ z),tI x z]
  have f:=w.resolve_left z
  right
  change n<=α+4*ord x V
  unfold n
  linarith only[f,o]
 have C:b*V^2=0\/n<=ord x (b*V^2):=by
  by_cases z:V=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
  rw[sC x G (pow_ne_zero _ z),tI x z]
  have f:=w.resolve_left z
  right
  have D:ord x b=h+e:=by unfold h;ring
  change n<=ord x b+2*ord x V
  unfold n
  linarith only[f,p,D]
 have J:c=0\/n<=ord x c:=N.imp_right (by
  intro h
  unfold n
  linarith only[l,h])
 have g:=nWy x n (k ▸ Hn) B C J
 rw[<-k] at g
 have j:H/a=M^3*W:=by unfold W;rw[norm];ring
 have u:W≠0:=fun z=>div_ne_zero Hn q (by rw[j,z,mul_zero])
 have t:=congrArg (ord x) j
 rw[Xq x Hn q,sC x (pow_ne_zero _ s) u,tI x s,v] at t
 change ord x H-α=3*e+ord x W at t
 refine⟨u,?_,?_⟩
 ·change -d<=ord x W
  unfold n at g
  linarith only[t,g]
 ·change -(d+1)<=4*ord x T
  change ord x H-α<=3*e+4*ord x T+1 at TH
  unfold n at g
  linarith only[TH,g]
lemma uAo7(x:F){R T W d num source lam Φ:E}
  (r:R≠0)(l:T≠0)(s:W≠0)(m:d≠0)(q:num≠0)
  (o:source≠0)(p:lam≠0)(Φn:Φ≠0)
  (f:Φ=d*R+num*T)(j:Φ^4+lam*source*T^4=d^4*W)
  (n:ord x lam=0)(a:ℤ)(bound:-a<=ord x W):
  let b:=max 0 (-ord x Φ)
  0<b ->
   b<=max (-(ord x d+ord x R)) (-(ord x num+ord x T)) /\
   4*b<=max (a-4*ord x d) (-ord x source-4*ord x T):=by
 let b:=max 0 (-ord x Φ)
 change 0<b ->
  b<=max (-(ord x d+ord x R)) (-(ord x num+ord x T)) /\
   4*b<=max (a-4*ord x d) (-ord x source-4*ord x T)
 intro t
 have z:b= -ord x Φ:=by unfold b;rw[max_eq_right (by unfold b at t;omega)]
 have e:=ulG x (mul_ne_zero m r) (mul_ne_zero q l)
  (f ▸ Φn)
 rw[<-f,sC x m r,sC x q l] at e
 have k:Φ^4=d^4*W+lam*source*T^4:=by rw[<-j,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have g:=ulG x (mul_ne_zero (pow_ne_zero _ m) s)
  (mul_ne_zero (mul_ne_zero p o) (pow_ne_zero _ l)) (k ▸ pow_ne_zero _ Φn)
 rw[<-k,sC x (pow_ne_zero _ m) s,sC x (mul_ne_zero p o) (pow_ne_zero _ l),
  sC x p o,tI x m,tI x l,tI x Φn,n,zero_add] at g
 have c:min (4*ord x d-a) (ord x source+4*ord x T)<=4*ord x Φ:=
  (min_le_min (by omega) (by omega)).trans g
 refine⟨?_,?_⟩
 ·rw[z]
  obtain h|h:=le_total (ord x d+ord x R) (ord x num+ord x T)
  ·rw[min_eq_left h] at e
   exact(by omega:-ord x Φ <=-(ord x d+ord x R)).trans (le_max_left _ _)
  ·rw[min_eq_right h] at e
   exact(by omega:-ord x Φ <=-(ord x num+ord x T)).trans (le_max_right _ _)
 ·rw[z]
  obtain h|h:=le_total (4*ord x d-a) (ord x source+4*ord x T)
  ·rw[min_eq_left h] at c
   exact(by omega:4*(-ord x Φ)<=a-4*ord x d).trans (le_max_left _ _)
  ·rw[min_eq_right h] at c
   exact(by omega:4*(-ord x Φ) <=-ord x source-4*ord x T).trans (le_max_right _ _)
lemma fm2(x:F){a p q v M gamma R:E}
  (j:a≠0)(n:q≠0)(f:M≠0)(γn:gamma≠0)(g:R≠0)
  (γ0:ord x gamma=0)(d:q*v+p=M*a*(gamma*R)^2)
  (e i m:ℤ)(k:ord x M=e)(m0:0<=m)(w:0<=ord x q)
  (u:v=0\/e-i-m<=ord x v)(l:p=0\/(m+1)/2+(e-i)<=ord x p)
  (c:0 < m->v≠0/\ord x v=e-i-m):
  min ((m+1)/2) (ord x q-m)-i<=ord x a+2*ord x R /\
  (ord x q-m<(m+1)/2->ord x q-m-i-ord x a=2*ord x R):=by
 have s:q*v=0\/ord x q+e-i-m<=ord x (q*v):=by
  by_cases z:v=0
  ·exact Or.inl (by rw[z,mul_zero])
  have h:=u.resolve_left z
  rw[sC x n z]
  exact Or.inr (by omega)
 have b:=uhn x (d.symm ▸
  mul_ne_zero (mul_ne_zero f j) (pow_ne_zero _ (mul_ne_zero γn g))) s l
 rw[d,sC x (mul_ne_zero f j) (pow_ne_zero _ (mul_ne_zero γn g)),
  sC x f j,tI x (mul_ne_zero γn g),sC x γn g,γ0,zero_add,k] at b
 constructor
 ·obtain h|h:=le_total (ord x q-m) ((m+1)/2)
  ·rw[min_eq_right h]
   rw[min_eq_left (by omega)] at b
   omega
  ·rw[min_eq_left h]
   rw[min_eq_right (by omega)] at b
   omega
 ·intro h
  have r:0 < m:=by omega
  obtain⟨vn,vo⟩:=c r
  have t:p=0\/ord x q+ord x v<ord x p:=l.imp_right (by rw[vo];omega)
  have o:=(cLt x n vn f j γn γ0 d t).2
  rw[vo,k] at o
  omega
end
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 4700
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma u85(x:F){u p:E}(e:rationalDerivative u=p^2)
  (n:ℤ)(b:u=0\/n<=ord x u):p=0\/n/2<=ord x p:=by
 by_cases c:p=0
 ·exact Or.inl c
 have d:rationalDerivative u≠0:=e.symm ▸ pow_ne_zero 2 c
 have f:u≠0:=fun z=>d (by rw[z,umm])
 have a:=usS x f d n (b.resolve_left f)
 rw[e,tI x c] at a
 exact Or.inr (by omega)
lemma drB(x:F){p q r M k:E}
  (j:q≠0)(b:M≠0)(f:k≠0)(e:M^2*k=p^2+q*r)
  (a:ℤ)(g:p=0\/a<=2*ord x p)(h:r=0\/a<=ord x q+ord x r):
  a-2*ord x M<=ord x k:=by
 have c:p^2=0\/a<=ord x (p^2):=by
  by_cases z:p=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[tI x z]
  exact Or.inr (g.resolve_left z)
 have d:q*r=0\/a<=ord x (q*r):=by
  by_cases z:r=0
  ·exact Or.inl (by rw[z,mul_zero])
  rw[sC x j z]
  exact Or.inr (h.resolve_left z)
 have s:=uhn x (e ▸ mul_ne_zero (pow_ne_zero _ b) f) c d
 rw[min_self,<-e,sC x (pow_ne_zero _ b) f,tI x b] at s
 omega
lemma mLl(a h m k u z e i:ℤ)
  (b:i=0\/i=1)(j:0<=e)(m0:0<=m)(l:-i<=h)
  (mk:m<=k+2*i)(g:a/2<=k+2*i)(n:z<=1)
  (c:-(max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h)))<=z+4*u):
  -3*i<=k+u:=by
 have f:0<=k+2*i:=by omega
 have d:(max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h)))<=4*(k+2*i)+1+3*i:=by
  apply max_le
  ·omega
  apply max_le
  ·rcases b with z|z<;>omega
  ·omega
 rcases b with z|z<;>omega
lemma hSR(a h m k u z:ℤ)
  (m0:0<=m)(h0:-1<=h)(n:z<=1)
  (mk:m<=k+2)(g:a/2<=k+2)
  (b:
   (m<=k+1/\-(max (a+2) (max (4*m+3) (2*m+a+2-h)))<=z+4*u) \/
   (-(a+2)<=z+4*u/\(k= -2->a+z<=1))):
  -2<=k+u:=by
 rcases b with ⟨j,e⟩|⟨e,c⟩
 ·have f:0<=k+1:=by omega
  have l:max (a+2) (max (4*m+3) (2*m+a+2-h))<=4*(k+2)+2:=by
   apply max_le<;>try omega
  omega
 ·by_cases d:k= -2
  ·have h:=c d
   omega
  ·omega
private lemma nqw(x:F){a b c v H:E}
  (l:a≠0)(o:b≠0)(f:H≠0)(d:H=a*v^4+b*v^2+c)
  (n e:ℤ)(j:v=0\/e<=ord x v)
  (p:n<=ord x a+4*e)(q:n<=ord x b+2*e)(h:c=0\/n<=ord x c):
  n<=ord x H:=by
 have k:a*v^4=0\/n<=ord x (a*v^4):=by
  by_cases z:v=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(4:ℕ)≠0),mul_zero])
  rw[sC x l (pow_ne_zero 4 z),tI x z]
  have v:=j.resolve_left z
  exact Or.inr (by omega)
 have m:b*v^2=0\/n<=ord x (b*v^2):=by
  by_cases z:v=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
  rw[sC x o (pow_ne_zero 2 z),tI x z]
  have v:=j.resolve_left z
  exact Or.inr (by omega)
 by_cases z:a*v^4+b*v^2=0
 ·rw[d,z,zero_add] at f ⊢
  exact h.resolve_left f
 have left:=uhn x z k m
 rw[min_self] at left
 have g:=uhn x (d ▸ f) (Or.inr left) h
 rwa [min_self,<-d] at g
lemma mKp(x:F){a b c v p q r M k U H:E}
  (t:a≠0)(u:b≠0)(n:q≠0)(D:M≠0)(A:k≠0)
  (O:H≠0)(j:H=a*v^4+b*v^2+c)
  (l:M^2*k=p^2+q*r)(B:ord x M=1)
  (i:0<=ord x a)(b0:0<=ord x b)(w:c=0\/1<=ord x c)
  (pd:rationalDerivative (a*c)=p^2)(qd:rationalDerivative (a*b)=q^2)
  (rd:rationalDerivative (b*c)=r^2)
  (qV:0<=ord x (q^2*v))
  (C:v≠0->(p=0\/1<=2*ord x p+ord x v)/\(r=0\/1<=2*ord x r+ord x v))
  (o g y z s:ℤ)(o0:-1<=o)(g0:0<=g)(y0:0<=y)(y1:y<=1)(W:z<=1)
  (fB:o=2*s+z)(fA:ord x a+ord x b-1=2*o+y)
  (qB:ord x q=o+2*g)(N:ord x H=ord x a+3+z+4*ord x U):
  -2<=ord x k+ord x U:=by
 let α:=ord x a
 let β:=ord x b
 let θ:=ord x q
 let h:=β-1
 have wa:0<=α:=i
 have wb:0<=β:=b0
 have R:p=0\/(α+1)/2<=ord x p:=by
  apply u85 x pd
  by_cases z:c=0
  ·exact Or.inl (by rw[z,mul_zero])
  rw[sC x t z]
  have cO:=w.resolve_left z
  exact Or.inr (by unfold α;omega)
 have qC:(α+β)/2<=θ:=(u85 x qd (α+β)
  (Or.inr (by rw[sC x t u]))).resolve_left n
 have S:r=0\/(β+1)/2<=ord x r:=by
  apply u85 x rd
  by_cases z:c=0
  ·exact Or.inl (by rw[z,mul_zero])
  rw[sC x u z]
  have cO:=w.resolve_left z
  exact Or.inr (by unfold β;omega)
 have kC:=drB x n D A l (α/2)
  (R.imp_right (by omega)) (S.imp_right (by intro rO;change _<=θ+_;omega))
 rw[B] at kC
 have d (fit:v=0\/1<=ord x v):-2<=ord x k+ord x U:=by
  have Q:=nqw x t u O j 1 1 fit
   (by omega) (by omega) w
  rw[N] at Q
  have J (k2:ord x k= -2):α+z<=1:=by
   by_contra! J
   have a1:α=1:=by omega
   have wc:z=1:=by omega
   change α+β-1=2*o+y at fA
   have op:1<=o:=by omega
   have bp:2<=β:=by omega
   have qp:1<=θ:=by change θ=o+2*g at qB;omega
   have kd:=drB x n D A l 2
    (R.imp_right (by omega)) (S.imp_right (by intro rO;change _<=θ+_;omega))
   rw[B,k2] at kd
   omega
  have h':-(α+2)<=z+4*ord x U:=by change 1<=α+3+z+4*ord x U at Q;omega
  exact hSR α h 0 (ord x k) (ord x U) z (by omega)
   (by unfold h;omega) W (by omega) (by omega) (Or.inr ⟨h',J⟩)
 by_cases fit:v=0\/1<=ord x v
 ·exact d fit
 have T:v≠0:=fun e=>fit (Or.inl e)
 have v0:ord x v<=0:=by by_contra! h;exact fit (Or.inr (by omega))
 let m:= -ord x v
 have G:ord x v= -m:=by unfold m;ring
 have m0:0<=m:=by unfold m;omega
 obtain⟨pV,rV⟩:=C T
 rw[sC x (pow_ne_zero _ n) T,tI x n,G] at qV
 rw[G] at pV rV
 have f:=drB x n D A l (m+1)
  (pV.imp_right (by omega)) (rV.imp_right (by omega))
 rw[B] at f
 let P:=max (α+2) (max (4*m+3) (2*m+α+2-h))
 have aP:α+2<=P:=le_max_left _ _
 have mP:4*m+3<=P:=(le_max_left _ _).trans (le_max_right _ _)
 have bP:2*m+α+2-h<=P:=(le_max_right _ _).trans (le_max_right _ _)
 have V:α+3-P<=ord x H:=by
  apply nqw x t u O j _ (-m) (Or.inr (by rw[G]))
  ·change α+3-P<=α+4*(-m)
   omega
  ·change α+3-P<=β+2*(-m)
   unfold h at bP
   omega
  ·exact w.imp_right (by omega)
 rw[N] at V
 have uC:-P<=z+4*ord x U:=by change α+3-P<=α+3+z+4*ord x U at V;omega
 exact hSR α h m (ord x k) (ord x U) z m0
  (by unfold h;omega) W (by omega) (by omega) (Or.inl ⟨by omega,uC⟩)
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open ubl Hv
open Polynomial lY ujA VE Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 5800
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority:=high) "X" => Polynomial.X
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
lemma mnc{D:kA}(s:pX D)
  (i j:Fin 3)(p:K[X])(b:p^2=(D.gj i*D.gj j).derivative)
  (y:K[X])(x:L):
  0<=ord x ((ext (ji p))^2*ext (Ec s+ji y)):=by
 have h:=uy7 s i j
 rw[<-b,map_pow] at h
 have a:(ji p)^2*(Ec s+ji y)=
  ji (D.gj i*(D.Pj j).comp (X^2)+D.gj j*(D.Pj i).comp (X^2)+p^2*y):=by
  simp only[mul_add,h,map_add,map_mul,map_pow]
 have m:=congrArg (ord x∘ext) a
 simp only[Function.comp_apply,map_pow,map_mul,LD] at m
 rw[m]
 positivity
lemma hSm{D:kA}(p q r d:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (e:q^2=(D.gj 2*D.gj 1).derivative)(f:r^2=(D.gj 1*D.gj 0).derivative):
  let a:=ext (ji (D.gj 2))
  let b:=ext (ji (D.gj 1))
  let c:=ext (ji (D.f1.eval d))
  rationalDerivative (a*c)=(ext (ji (p+q*d)))^2 /\
  rationalDerivative (a*b)=(ext (ji q))^2 /\
  rationalDerivative (b*c)=(ext (ji (r+q*d^2)))^2:=by
 have g:(p+q*d)^2=(D.gj 2*D.f1.eval d).derivative:=
  (urZ p q r d p2 e f).1
 have h:(r+q*d^2)^2=(D.gj 1*D.f1.eval d).derivative:=
  (urZ p q r d p2 e f).2
 dsimp only
 constructor
 ·rw[<-map_mul,<-map_mul,uh8,ufU,<-g,map_pow,map_pow]
 constructor
 ·rw[<-map_mul,<-map_mul,uh8,ufU,<-e,map_pow,map_pow]
 ·rw[<-map_mul,<-map_mul,uh8,ufU,<-h,map_pow,map_pow]
lemma mLv{F:Type*} [Field F] [CharP F 2]
  (M k p q r y:F)(a:M^2*k=p^2+q*r):
  M^2*k=(p+q*y)^2+q*(r+q*y^2):=by
 rw[add_pow_char _ _ 2]
 linear_combination a-(q^2*y^2)*CharTwo.two_eq_zero (R:=F)
lemma uAGq(p q r y:K[X]):
  (ext (ji jF))^2*ext (PE p q r)=
   (ext (ji (p+q*y)))^2+ext (ji q)*ext (ji (r+q*y^2)):=by
 have b:jF≠0:=fun z=>by
  have h:=UZ
  rw[z,natDegree_zero] at h
  omega
 have h:(ji jF)^2*PE p q r=(ji p)^2+ji q*ji r:=by
  unfold PE
  rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ (nz _ b))]
 have a:=congrArg ext h
 simp only[map_add,map_mul,map_pow] at a ⊢
 exact mLv _ _ _ _ _ _ a
private lemma nUk{D:kA}(s:pX D)(i:I)(d:D.k i=1)
  (p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)
  (m:q^2=(D.gj 2*D.gj 1).derivative)(n:r^2=(D.gj 1*D.gj 0).derivative)
  (o:Ec s+ji (C (D.y i))≠0):
  let x:=BinaryIRSProfile.domain i
  let y:=C (D.y i)
  let V:=Ec s+ji y
  let P:=ji (p+q*y)
  let R:=ji (r+q*y^2)
  (P=0\/1<=2*ord x P+ord x V)/\(R=0\/1<=2*ord x R+ord x V):=by
 let x:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let c:=D.f1.eval y
 let δ:=s.p.comp (X^2)
 let u:=s.R+δ*y
 let V:=Ec s+ji y
 have g:δ≠0:=fun z=>s.hp ((uhb _).mp z)
 have l:V=ji u/ji δ:=by
  unfold V u
  change ji s.R/ji δ+ji y=_
  rw[map_add,map_mul,add_div]
  field_simp[nz _ g]<;>ring
 have v:u≠0:=fun z=>o (by change V=0;rw[l,z,map_zero,zero_div])
 have e:(X-C x)^8∣y-C (D.y i):=by unfold y;rw[sub_self];exact dvd_zero _
 obtain⟨dc,db,da⟩:=u0q s i (by omega) y derivative_C e
 have a (b w:K[X])(sq:w^2=(b*c).derivative)(j:ℕ)
   (dw:(X-C x)^j*δ∣(b*u).derivative):
   ji w=0\/1<=2*ord x (ji w)+ord x V:=by
  by_cases f:w=0
  ·exact Or.inl (by rw[f,map_zero])
  have t:c≠0:=fun z=>pow_ne_zero 2 f (by rw[sq,z,mul_zero,derivative_zero])
  have A:1<=c.rootMultiplicity x:=by
   have c:=(le_rootMultiplicity_iff t).mpr (uqS i)
   rw[d] at c
   exact c
  have h:=uw6 x b c u δ w j (2*D.k i) v g f sq dw dc
  rw[<-l,d] at h
  right
  rw[ord_algebraMap]
  exact(le_min (by omega) (by omega)).trans h
 exact⟨a _ _ (urZ p q r y p2 m n).1 _ da,
  a _ _ (urZ p q r y p2 m n).2 _ db⟩
lemma eg0{D:kA}(s:pX D)
  (i:I)(a:D.k i=1)(p q r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (c:q^2=(D.gj 2*D.gj 1).derivative)(d:r^2=(D.gj 1*D.gj 0).derivative)
  (x:L)(ix:x=jK (BinaryIRSProfile.domain i)):
  let y:=C (D.y i)
  let V:=ext (Ec s+ji y)
  let P:=ext (ji (p+q*y))
  let R:=ext (ji (r+q*y^2))
  V≠0->(P=0\/1<=2*ord x P+ord x V)/\(R=0\/1<=2*ord x R+ord x V):=by
 dsimp only
 intro f
 have b:Ec s+ji (C (D.y i))≠0:=fun e=>f (by rw[e,map_zero])
 obtain⟨pa,ra⟩:=nUk s i a p q r p2 c d b
 rw[ix,aWQ jK _ _ b]
 constructor
 ·by_cases z:ji (p+q*C (D.y i))=0
  ·exact Or.inl (by rw[z,map_zero])
  exact Or.inr (by rw[aWQ jK _ _ z];exact pa.resolve_left z)
 ·by_cases z:ji (r+q*(C (D.y i))^2)=0
  ·exact Or.inl (by rw[z,map_zero])
  exact Or.inr (by rw[aWQ jK _ _ z];exact ra.resolve_left z)
