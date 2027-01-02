import ProximityPrize.SubmissionBinaryLower.PriceFacts50
set_option linter.all false
set_option Elab.async false
section UnitPDCGlobal47
namespace ProximityPrize.SubmissionBinaryLower.Gj.KO
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
section
def b6k (x0 x1 x2 x3 x4 x5 x6 x7 u:F):F:=
 let a:=x0+x1+x2+x3+x4+x5+x6+x7+u
 let b:=x1+x3+x5+x7+u
 let c:=x2+x3+x6+x7
 let d:=x3+x7
 let m:=c*(x0+x1+x2+x3)+d^2
 let k:=c*(x1+x3)+d*(x0+x1+x2+x3)
 let l:=d*(x1+x3)+(x0+x1+x2+x3)^2
 m*(a^2*(a+b+c+d)+(a+b)^3)+k*(a^2*(a+b+c)+a*(a+b)^2)+l*a^2*(a+b)
def bQH (s:agc F) (u:F):F:=
 b6k (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^4*s.e^8)
  (u^5*s.h^8) (u^6*s.i^8) (u^7*s.j^8) u
def eB5 (s:agc F) (u A:F):F:=A^15*bQH s u/(u^9*(g s u)^5)
end
section
private lemma uBj1 (a b c d e t:F)
  (G:(a*c+b^2)*e+(a*d+b*c)*d+(b*d+c^2)*c=0)
  (T:(a*c+b^2)*t+(a*d+b*c)*e+(b*d+c^2)*d=0):
  (a*c+b^2+(a*d+b*c)+(b*d+c^2))^3=(a*c+b^2)^2*((a+b+e+t)*(c+d+e+t)+(b+t)^2) ∧
  (a*d+b*c)^3=(a*c+b^2)^2*(a*t+b*e) ∧
  (b*d+c^2)^3=(a*c+b^2)^2*(d*t+e^2):=by
 refine⟨?_,?_,?_⟩
 ·linear_combination (a^2*c+a^2*d+a*b^2+a*b*d+a*c^2+a*c*e+b^3+b^2*d+b^2*e+b*c^2+b*c*d+c^3)*G+(a^2*c+a*b^2+a*b*c+a*c^2+a*c*d+b^3+b^2*c+b^2*d)*T+CharTwo.two_eq_zero (R:=F)*(a^3*c^2*d-a^3*c^2*e-a^3*c^2*t+a^3*c*d^2-a^3*c*d*e+2*a^2*b^2*c*d-2*a^2*b^2*c*e-2*a^2*b^2*c*t+a^2*b^2*d^2-a^2*b^2*d*e+a^2*b*c^3+3*a^2*b*c^2*d-a^2*b*c^2*e-2*a^2*b*c^2*t+3*a^2*b*c*d^2-a^2*b*c*d*e+a^2*b*d^3+a^2*c^4+2*a^2*c^3*d-a^2*c^3*e-a^2*c^3*t+a^2*c^2*d^2-a^2*c^2*d*e-a^2*c^2*d*t-a^2*c^2*e^2-a^2*c^2*e*t-a^2*c^2*t^2-a^2*c*d^2*e+a*b^4*d-a*b^4*e-a*b^4*t+2*a*b^3*c^2+4*a*b^3*c*d-2*a*b^3*c*e-4*a*b^3*c*t+2*a*b^3*d^2-a*b^3*d*e+4*a*b^2*c^3+7*a*b^2*c^2*d-2*a*b^2*c^2*e-2*a*b^2*c^2*t+3*a*b^2*c*d^2-2*a*b^2*c*d*e-2*a*b^2*c*d*t-2*a*b^2*c*e^2-2*a*b^2*c*e*t-2*a*b^2*c*t^2+a*b^2*d^3-a*b^2*d^2*e+3*a*b*c^4+4*a*b*c^3*d-a*b*c^3*e+2*a*b*c^2*d^2-2*a*b*c^2*d*e-a*b*c*d^3+a*c^5+a*c^4*d-a*c^4*e-a*c^3*d^2+b^5*c+b^5*d-b^5*e-2*b^5*t+3*b^4*c^2+2*b^4*c*d-b^4*c*e-b^4*c*t+b^4*d^2-b^4*d*e-b^4*d*t-b^4*e^2-b^4*e*t-b^4*t^2+3*b^3*c^3+4*b^3*c^2*d-b^3*c^2*e-2*b^3*c*d*e+3*b^2*c^4+b^2*c^3*d-b^2*c^3*e+b*c^5)
 ·linear_combination (a^2*d+b^3)*G+(a^2*c+a*b^2)*T+CharTwo.two_eq_zero (R:=F)*(-a^3*c^2*t-a^3*c*d*e-2*a^2*b^2*c*t-a^2*b^2*d*e-a^2*b*c^2*e-a^2*c^3*d-a*b^4*t-2*a*b^3*c*e-a*b^3*d^2+a*b^2*c^2*d-b^5*e-b^4*c*d)
 ·linear_combination (a*c*e+b^2*e+b*c*d+c^3)*G+(a*c*d+b^2*d)*T+CharTwo.two_eq_zero (R:=F)*(-a^2*c^2*d*t-a^2*c^2*e^2-a^2*c*d^2*e-2*a*b^2*c*d*t-2*a*b^2*c*e^2-a*b^2*d^2*e-2*a*b*c^2*d*e-a*b*c*d^3-a*c^4*e-a*c^3*d^2-b^4*d*t-b^4*e^2-2*b^3*c*d*e-b^2*c^3*e)
private lemma mG3 {u a b:F} (c: ∀ z:F,z^2≠u) (h:a^2+u*b^2=0):
  u*b^2=0:=by
 by_cases z:b=0
 ·rw[z,zero_pow (by decide:2≠0),mul_zero]
 exfalso
 apply c (a/b)
 rw[div_pow]
 apply(div_eq_iff (pow_ne_zero 2 z)).mpr
 linear_combination h-CharTwo.two_eq_zero (R:=F)*(u*b^2)
def cxG (x0 x1 x2 x3 x6 x7:F):F:=
 x0^2*x1+x0^2*x3+x0*x2*x7+x0*x3*x6+x1^3+x1^2*x7+x1*x2*x6+x1*x3*x7+x2^2*x7+x3*x7^2
lemma fwY (s:agc F) (u:F) (k:u≠0)
  (l: ∀ z:F,z^2≠u) (zero:aRC s u=0):
  biI (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8)=0 ∧
  cxG (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8)=0:=by
 have e:=fsi s u k
 rw[zero,mul_zero] at e
 refine⟨e.symm,?_⟩
 unfold biI at e
 generalize s.b+1=b at e ⊢
 let g:=(s.a)^4*(s.a)^4*(s.a)^4+u^1*(s.a)^4*(s.a)^4*(s.c)^4+u^1*(s.a)^4*(b)^4*(b)^4+u^4*(s.a)^4*(s.c)^4*(s.i)^4+u^5*(s.a)^4*(s.d)^4*(s.j)^4+u^4*(b)^4*(b)^4*(s.i)^4+u^5*(b)^4*(s.c)^4*(s.j)^4+u^5*(b)^4*(s.d)^4*(s.i)^4+u^5*(s.c)^4*(s.c)^4*(s.i)^4+u^8*(s.c)^4*(s.j)^4*(s.j)^4
 let f:=(s.a)^4*(s.a)^4*(b)^4+u^1*(s.a)^4*(s.a)^4*(s.d)^4+u^4*(s.a)^4*(s.c)^4*(s.j)^4+u^4*(s.a)^4*(s.d)^4*(s.i)^4+u^1*(b)^4*(b)^4*(b)^4+u^4*(b)^4*(b)^4*(s.j)^4+u^4*(b)^4*(s.c)^4*(s.i)^4+u^5*(b)^4*(s.d)^4*(s.j)^4+u^5*(s.c)^4*(s.c)^4*(s.j)^4+u^8*(s.d)^4*(s.j)^4*(s.j)^4
 have h:g^2+u*f^2=0:=by
  unfold g f
  simp only[add_pow_char _ _ 2,mul_pow]
  convert e.symm using 1
  ring
 have q:=mG3 l h
 unfold f at q
 simp only[add_pow_char _ _ 2,mul_pow] at q
 unfold cxG
 convert q using 1
 ring
lemma eeq (x0 x1 x2 x3 x6 x7:F) (f:biI x0 x1 x2 x3 x6 x7=0)
  (h:cxG x0 x1 x2 x3 x6 x7=0):
  let a:=x2+x3+x6+x7
  let b:=x3+x7
  let c:=x0+x1+x2+x3
  let d:=x1+x3
  let e:=x2+x3
  let m:=a*c+b^2
  let k:=a*d+b*c
  let l:=b*d+c^2
  m*e+k*d+l*c=0/\m*x3+k*e+l*d=0 ∧
  (m+k+l)^3=m^2*(x6*x0+x7^2)/\k^3=m^2*(a*x3+b*e)/\l^3=m^2*(d*x3+e^2):=by
 intro a b c d e m k l
 have g:m*e+k*d+l*c=0:=by
  unfold m k l a b c d e
  unfold biI at f
  linear_combination f+CharTwo.two_eq_zero (R:=F)*(x0^2*x1+x0^2*x2+x0^2*x3+x0*x1^2+3*x0*x1*x2+4*x0*x1*x3+x0*x1*x7+2*x0*x2^2+4*x0*x2*x3+3*x0*x3^2+x0*x3*x7+2*x1^2*x2+3*x1^2*x3+x1^2*x7+2*x1*x2^2+6*x1*x2*x3+x1*x2*x7+5*x1*x3^2+x1*x3*x6+3*x1*x3*x7+x2^3+3*x2^2*x3+5*x2*x3^2+x2*x3*x6+3*x2*x3*x7+3*x3^3+x3^2*x6+3*x3^2*x7)
 have z:m*x3+k*e+l*d=0:=by
  unfold m k l a b c d e
  unfold cxG at h
  linear_combination h+CharTwo.two_eq_zero (R:=F)*(x0*x1^2+x0*x1*x2+2*x0*x1*x3+2*x0*x2*x3+2*x0*x3^2+x0*x3*x7+x1^2*x2+2*x1^2*x3+x1*x2^2+4*x1*x2*x3+x1*x2*x7+4*x1*x3^2+x1*x3*x6+2*x1*x3*x7+2*x2^2*x3+4*x2*x3^2+x2*x3*x6+2*x2*x3*x7+3*x3^3+x3^2*x6+3*x3^2*x7)
 have n:a+b+e+x3=x6:=by
  unfold a b e
  linear_combination CharTwo.two_eq_zero (R:=F)*(x2+2*x3+x7)
 have j:c+d+e+x3=x0:=by
  unfold c d e
  linear_combination CharTwo.two_eq_zero (R:=F)*(x1+x2+2*x3)
 have o:b+x3=x7:=by
  unfold b
  linear_combination CharTwo.two_eq_zero (R:=F)*x3
 have q:=uBj1 a b c d e x3 g z
 rw[n,j,o] at q
 exact⟨g,z,q⟩
end
section
private lemma iBv (m k l e x3 d c:F) (G:m*e+k*d+l*c=0) (T:m*x3+k*e+l*d=0):
  m*(e+x3)+k*(d+e)+l*(c+d)=0:=by linear_combination G+T
private lemma iBu (a b c d e x3:F)
  (G:(a*c+b^2)*e+(a*d+b*c)*d+(b*d+c^2)*c=0) (T:(a*c+b^2)*x3+(a*d+b*c)*e+(b*d+c^2)*d=0):
  (a*c+b^2)*(e+x3+c+d)+(a*d+b*c)*(d+e+c+b)+(b*d+c^2)*(c+d+a+b)=0:=by
 linear_combination G+T+CharTwo.two_eq_zero (R:=F)*(a*c^2+a*c*d+a*b*d+b*c^2+b^2*c+b^2*d)
private lemma itz (m k l P R x0 x1 x2 x3 x4 x5 x6 x7 u:F)
  (a:m*x0+k*(x0+x7)+l*(x0+x6)=0) (b:m*x2+k*(x1+x2)+l*(x0+x2)=0):
  m*(P^2*(x0+x4)+R^2*(x2+x6))+k*(P^2*(x0+x4+x3+x7)+R^2*(x1+x2+x5+x6+u))+l*(P^2*(x0+x2+x4+x6)+R^2*(x0+x2+x4+x6)) =
   (m+k+l)*(P^2*x4+R^2*x6)+k*(P^2*x3+R^2*(x5+u))+l*(P^2*x2+R^2*x4):=by
 linear_combination P^2*a+R^2*b
lemma mmM (x0 x1 x2 x3 x4 x5 x6 x7 u:F) (z:biI x0 x1 x2 x3 x6 x7=0)
  (B:cxG x0 x1 x2 x3 x6 x7=0):
  let a:=x2+x3+x6+x7
  let b:=x3+x7
  let c:=x0+x1+x2+x3
  let d:=x1+x3
  let m:=a*c+b^2
  let k:=a*d+b*c
  let l:=b*d+c^2
  let P:=x1+x3+x5+x7+u
  let R:=x0+x2+x4+x6
  b6k x0 x1 x2 x3 x4 x5 x6 x7 u =
   (m+k+l)*(P^2*x4+R^2*x6)+k*(P^2*x3+R^2*(x5+u))+l*(P^2*x2+R^2*x4):=by
 intro a b c d m k l P R
 obtain⟨G,T,_⟩:=eeq x0 x1 x2 x3 x6 x7 z B
 let e:=x2+x3
 have o:x2=e+x3:=by unfold e;linear_combination -CharTwo.two_eq_zero (R:=F)*x3
 have p:x1+x2=d+e:=by unfold d e;linear_combination -CharTwo.two_eq_zero (R:=F)*x3
 have q:x0+x2=c+d:=by unfold c d;linear_combination -CharTwo.two_eq_zero (R:=F)*(x1+x3)
 have A:m*x2+k*(x1+x2)+l*(x0+x2)=0:=by
  rw[q,p,o];exact iBv m k l e x3 d c G T
 have g:x0=e+x3+c+d:=by unfold e c d;linear_combination -CharTwo.two_eq_zero (R:=F)*(x1+x2+2*x3)
 have j:x0+x7=d+e+c+b:=by unfold d e c b;linear_combination -CharTwo.two_eq_zero (R:=F)*(x1+x2+2*x3)
 have n:x0+x6=c+d+a+b:=by unfold c d a b;linear_combination -CharTwo.two_eq_zero (R:=F)*(x1+x2+2*x3+x7)
 have y:m*x0+k*(x0+x7)+l*(x0+x6)=0:=by
  rw[n,j,g];exact iBu a b c d e x3 G T
 let f:=x0+x1+x2+x3+x4+x5+x6+x7+u
 have r:f=P+R:=by unfold f P R;ring
 have t:f+P=R:=by rw[r,add_comm P R,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have s:f^2=P^2+R^2:=by rw[r,add_pow_char _ _ 2]
 have v:f^2*(R+a+b)+R^3=P^2*(x0+x4)+R^2*(x2+x6):=by
  have e:R+a+b=x0+x4:=by
   unfold R a b
   linear_combination CharTwo.two_eq_zero (R:=F)*(x2+x3+x6+x7)
  have h:x2+x6+R=x0+x4:=by
   unfold R
   linear_combination CharTwo.two_eq_zero (R:=F)*(x2+x6)
  rw[s,e,←h]
  linear_combination CharTwo.two_eq_zero (R:=F)*R^3
 have w:f^2*(R+a)+f*R^2=P^2*(x0+x4+x3+x7)+R^2*(x1+x2+x5+x6+u):=by
  have e:R+a=x0+x4+x3+x7:=by
   unfold R a
   linear_combination CharTwo.two_eq_zero (R:=F)*(x2+x6)
  have h:x1+x2+x5+x6+u= P+a:=by
   unfold P a
   linear_combination -CharTwo.two_eq_zero (R:=F)*(x3+x7)
  rw[s,h,←e,r]
  linear_combination CharTwo.two_eq_zero (R:=F)*R^3
 have x:f^2*R=P^2*(x0+x2+x4+x6)+R^2*(x0+x2+x4+x6):=by
  rw[s,mul_comm (P^2+R^2)]
  change R*(P^2+R^2)=P^2*R+R^2*R
  ring
 change m*(f^2*(f+P+a+b)+(f+P)^3)+k*(f^2*(f+P+a)+f*(f+P)^2)+l*f^2*(f+P)=_
 rw[t,v,w,mul_assoc l,x]
 exact itz m k l P R x0 x1 x2 x3 x4 x5 x6 x7 u y A
omit [CharP F 2] in
lemma hT3 (p:ael F) (L m a b c x y z u v w:F) (q:ℤ)
  (l:a^3=m^2*u) (n:b^3=m^2*v) (o:c^3=m^2*w)
  (x3:p.lb (L*(u*x^3)) q) (B:p.lb (L*(v*y^3)) q)
  (C:p.lb (L*(w*z^3)) q):p.lb (L*((a*x+b*y+c*z)^3/m^2)) q:=by
 by_cases f:m=0
 ·left;simp[f]
 by_cases j:L=0
 ·left;simp[j]
 have d (a x u:F) (h:a^3=m^2*u) (g:p.lb (L*(u*x^3)) q):
   p.lb (a*x) ((q+2*p.ord m-p.ord L+2)/3):=by
  by_cases zero:a*x=0
  ·exact Or.inl zero
  have k:(a*x)^3=m^2*(u*x^3):=by rw[mul_pow,h,mul_assoc]
  have e:u*x^3≠0:=by
   intro A
   rw[A,mul_zero] at k
   exact pow_ne_zero 3 zero k
  have t:=congrArg p.ord k
  rw[p.pow zero,p.mul (pow_ne_zero 2 f) e,p.pow f] at t
  have r:=g.resolve_left (mul_ne_zero j e)
  rw[p.mul j e] at r
  right;omega
 have s:=((d a x u l x3).add (d b y v n B)).add (d c z w o C)
 by_cases h:a*x+b*y+c*z=0
 ·left;simp[h]
 right
 rw[p.mul j (div_ne_zero (pow_ne_zero 3 h) (pow_ne_zero 2 f)),
  p.div (pow_ne_zero 3 h) (pow_ne_zero 2 f),p.pow h,p.pow f]
 have:=s.resolve_left h
 omega
def dHK (s:agc F) (u:F):F:=
  (u^2*s.c^8+u^3*s.d^8+u^6*s.i^8+u^7*s.j^8)*(s.a^8+u*(s.b+1)^8+u^2*s.c^8+u^3*s.d^8)
   +(u^3*s.d^8+u^7*s.j^8)^2
def u8j (s:agc F) (u A:F):F:=A^24/(u^15*g s u^11)
def bdV (s:agc F) (u A:F):F:=
  u8j s u A*((bQH s u)^3/(dHK s u)^2)
lemma lY2 (s:agc F) (u A:F) (d:u≠0) (h:g s u≠0) (f:A≠0)
  (m: ∀ z:F,z^2≠u) (zero:aRC s u=0) (e:bQH s u≠0):
  bdV s u A≠0:=by
 obtain⟨z,n⟩:=fwY s u d m zero
 have l:dHK s u≠0:=by
  intro a
  obtain⟨_,_,_,b,c⟩:=eeq _ _ _ _ _ _ z n
  unfold dHK at a
  rw[a,zero_pow (by decide:2≠0),zero_mul] at b c
  have j:=(pow_eq_zero_iff (by decide:3≠0)).mp b
  have k:=(pow_eq_zero_iff (by decide:3≠0)).mp c
  apply e
  dsimp only[bQH,b6k]
  rw[a,j,k]
  simp only[zero_mul,add_zero]
 exact mul_ne_zero (div_ne_zero (pow_ne_zero 24 f)
  (mul_ne_zero (pow_ne_zero 15 d) (pow_ne_zero 11 h)))
  (div_ne_zero (pow_ne_zero 3 e) (pow_ne_zero 2 l))
end
section
def y7 (s:agc F) (u:F):F:=g3 (uoV s) u/u^4
def cMA (u P Q R:F):=Q/u+R+P^2*(u⁻¹+P)
def cMB (u P Q:F):=P*(u⁻¹+P)+Q
def cMC (u P:F):=u⁻¹+P
def ulp (p:ael F) (A u P Q R S T U V:F) (n:ℤ):Prop:=
 p.lb (A^24*((Q*S+R^2)*(cMA u P Q R)^3)) n ∧
 p.lb (A^24*((Q*V+R*U)*(cMB u P Q)^3)) n ∧
 p.lb (A^24*((T*V+U^2)*(cMC u P)^3)) n
private lemma eKE (u g G H I:F) (b:u≠0) (a:g≠0):
  g^2*(g+u*G+u^2*H+u^3*I)+(g+u*G)^3 =
   u^3*g^3*cMA u (G/g) (H/g) (I/g) ∧
  g^2*(g+u*G+u^2*H)+g*(g+u*G)^2 =
   u^2*g^3*cMB u (G/g) (H/g) ∧
  g^2*(g+u*G)=u*g^3*cMC u (G/g):=by
 unfold cMA cMB cMC
 refine⟨?_,?_,?_⟩<;>field_simp
 ·linear_combination CharTwo.two_eq_zero (R:=F)*(g^3+2*g^2*u*G+g*u^2*G^2)
 ·linear_combination CharTwo.two_eq_zero (R:=F)*(g^2+g*u*G)
private lemma lRQ (p:ael F)
  (u g A a b c d e t G H I S T U V:F)
  (k:u≠0) (j:g≠0)
  (l:a=u^2*H) (m:b=u^3*I) (r:c=u^4*S)
  (s:d=u^5*T) (o:e=u^6*U) (q:t=u^7*V)
  (v:(a*d+b*c)^3=(a*c+b^2)^2*(a*t+b*e))
  (w:(b*d+c^2)^3=(a*c+b^2)^2*(d*t+e^2))
  {n:ℤ} (h:ulp p A u (G/g) (H/g) (I/g) (S/g) (T/g) (U/g) (V/g) n):
  p.lb (A^24/(u^15*g^11)*(((a*c+b^2)*(g^2*(g+u*G+a+b)+(g+u*G)^3)+
   (a*d+b*c)*(g^2*(g+u*G+a)+g*(g+u*G)^2)+(b*d+c^2)*g^2*(g+u*G))^3/(a*c+b^2)^2)) n:=by
 rw[mul_assoc (b*d+c^2)]
 have f:(a*c+b^2)^3=(a*c+b^2)^2*(a*c+b^2):=by ring
 refine hT3 p _ _ _ _ _ _ _ _ _ _ _ _ f v w ?_ ?_ ?_
 ·rw[l,m,r,(eKE u g G H I k j).1]
  convert h.1 using 1
  field_simp
 ·rw[l,m,o,q,(eKE u g G H I k j).2.1]
  convert h.2.1 using 1
  field_simp
 ·rw[s,o,q,(eKE u g G H I k j).2.2]
  convert h.2.2 using 1
  field_simp
lemma dhV (p:ael F) (s:agc F) (u A:F) (f:u≠0) (m:g s u≠0)
  (r: ∀ z:F,z^2≠u) (zero:aRC s u=0)
  {n:ℤ} (h:ulp p A u (g1 s u/g s u) (g2 s u/g s u) (g3 s u/g s u)
   (y4 s u/g s u) (y5 s u/g s u) (y6 s u/g s u) (y7 s u/g s u) n):
  p.lb (bdV s u A) n:=by
 obtain⟨z,t⟩:=fwY s u f r zero
 obtain⟨_,_,_,o,q⟩:=eeq _ _ _ _ _ _ z t
 have B:(s.b+1)^8=s.b^8+1:=by simpa using add_pow_char_pow s.b (1:F) 2 3
 have l:s.a^8+u*(s.b+1)^8+u^2*s.c^8+u^3*s.d^8+u^4*s.e^8+u^5*s.h^8+
   u^6*s.i^8+u^7*s.j^8+u=g s u:=by
  rw[B]
  unfold g c0 c1 c2 c3
  linear_combination CharTwo.two_eq_zero (R:=F)*u
 have k:u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u=u*g1 s u:=by
  rw[B]
  unfold g1 c1 c3
  linear_combination CharTwo.two_eq_zero (R:=F)*u
 dsimp only[bdV,u8j,bQH,dHK,b6k]
 rw[l,k]
 refine lRQ p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f m ?_ ?_ ?_ ?_ ?_ ?_ o q h
 ·unfold g2 c2 c3;ring
 ·unfold g3 c3;ring
 ·rw[y4,mul_div_cancel₀ _ (pow_ne_zero 4 f)]
  unfold g uoV c0 c1 c2 c3
  simp only[zero_pow (by decide:8≠0),mul_zero,add_zero]
 ·rw[show u^5=u*u^4 by ring,mul_assoc u (u^4),y5,mul_div_cancel₀ _ (pow_ne_zero 4 f)]
  unfold g1 uoV c1 c3
  simp only[zero_pow (by decide:8≠0),mul_zero,add_zero]
  ring
 ·rw[show u^6=u^2*u^4 by ring,mul_assoc (u^2) (u^4),y6,mul_div_cancel₀ _ (pow_ne_zero 4 f)]
  unfold g2 uoV c2 c3
  simp only[zero_pow (by decide:8≠0),mul_zero,add_zero]
  ring
 ·rw[show u^7=u^3*u^4 by ring,mul_assoc (u^3) (u^4),y7,mul_div_cancel₀ _ (pow_ne_zero 4 f)]
  unfold g3 uoV c3
  simp only[zero_pow (by decide:8≠0),mul_zero,add_zero]
end
section
variable (s:agc F) (u:F) (d:Om F)
def q7 (s:agc F) (u:F):F:=y7 (aop s) u
lemma hUA (f:u≠0):d.d1 (y5 s u)=0/\d.d1 (y6 s u)=d.d1 u*y7 s u:=by
 have a:=pow_ne_zero 4 f
 have b:y5 s u*u^4=g1 (uoV s) u:=div_mul_cancel₀ _ a
 have c:y6 s u*u^4=g2 (uoV s) u:=div_mul_cancel₀ _ a
 have e:y7 s u*u^4=g3 (uoV s) u:=div_mul_cancel₀ _ a
 have v:=congrArg d.d1 b
 have w:=congrArg d.d1 c
 rw[d.m1,(d.awO u).1,mul_zero,zero_add,(cLF (uoV s) u d).1] at v
 rw[d.m1,(d.awO u).1,mul_zero,zero_add,(cLF (uoV s) u d).2.2.1,←e,←mul_assoc] at w
 exact⟨(mul_eq_zero.mp v).resolve_right a,mul_right_cancel₀ a w⟩
lemma jaU (y:agc F) (du:d.d1 u≠0) (b:g s u*g y u=1) (a:u≠0):
  q7 s u*g y u+q6 s u*g1 y u+q5 s u*g2 y u+q4 s u*g3 y u+
   g3 s u*q4 y u+g2 s u*q5 y u+g1 s u*q6 y u+g s u*q7 y u=0:=by
 have w:=congrArg d.d1 (ftm s y u d du b a).2
 obtain⟨j,_,k,_,l,_⟩:=cLF s u d
 obtain⟨c,_,e,_,f,_⟩:=cLF y u d
 have h (z:agc F):d.d1 (q5 z u)=0/\d.d1 (q6 z u)=d.d1 u*q7 z u:=
  hUA (aop z) u d a
 simp only[map_zero,map_add,d.m1,j,k,l,c,e,f,(d.chain s u).1,(d.chain y u).1,
  (h s).1,(h s).2,(h y).1,(h y).2,(cLY s u d a).1,(cLY y u d a).1,
  zero_mul,mul_zero,add_zero,zero_add] at w
 apply mul_left_cancel₀ du
 linear_combination w
variable (J e:F) (p:ael F)
lemma f8U (f:u≠0) (c:e*u=J):
  let A:=e*d.d1 J+J*d.d1 e
  A^11*y7 s u=e^2*d.d1 (A^10*y6 s u):=by
 intro A
 have b:d.d1 (A^10)=0:=by rw[show A^10=(A^5)^2 by ring,d.sq1]
 rw[d.m1,b,zero_mul,add_zero,(hUA s u d f).2]
 have a:e^2*d.d1 u=A:=(uzI d J e u c).1
 linear_combination -A^10*(y7 s u)*a
lemma eDx {t:F} (j:aLn d t) (l:t≠0)
  (b:p.ord t=1\/p.ord t= -1) (m:e*u=J) (o:u≠0) (c:g s u≠0)
  {k r x:ℤ} (a:p.lb e k)
  (z:p.lb ((e*d.d1 J+J*d.d1 e)^10*y6 s u/g s u) r)
  (cap:x≤2*k+r-p.ord t):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (A^11*y7 s u/g s u) x:=by
 have h:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 have f:=z.mul h
 rw[div_mul_cancel₀ _ c] at f
 obtain⟨n,_,_,_⟩:=p.aES d j l b _ _ f
 dsimp only
 rw[f8U s u d J e o m]
 exact(((a.QB 2 (by decide)).mul n).div c).weaken (by omega)
lemma hUB {t:F} (c:aLn d t) (f:t≠0)
  (b:p.ord t=1) (g:e*u=J) (h:u≠0)
  (a:p.lb e 0)
  (z:p.lb ((e*d.d1 J+J*d.d1 e)^10*y6 s u) 0):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (A^11*y7 s u) 0:=by
 have j:=(p.umY d c f b _ z).1
 dsimp only
 rw[f8U s u d J e h g]
 exact((a.QB 2 (by decide)).mul j).weaken (by decide)
end
section
variable (p:ael F)
omit [CharP F 2]
lemma uoG {A x y:F} {m k:ℤ} {i:ℕ} (a:A≠0)
  (h:p.lb (A^i*x/y) m) (b:k≤ m-i*p.ord A):p.lb (x/y) k:=by
 have g:(A^i*x/y)/A^i=x/y:=by field_simp
 have r:=h.div (pow_ne_zero i a)
 rw[g,p.pow a] at r
 exact r.weaken b
lemma dqS {A x y:F} {m k:ℤ} (a:A≠0)
  (h:p.lb (A*x/y) m) (b:k≤ m-p.ord A):p.lb (x/y) k:=
 uoG p a (i:=1) (m:=m) (by rwa [pow_one]) (by omega)
lemma fp0 {A u P Q R S T U V:F} {x y z a b c e f g h w:ℤ}
  (C:u≠0) (p1:p.lb P x) (q:p.lb Q y) (r:p.lb R z)
  (s:p.lb S a) (t:p.lb T b) (l:p.lb U c) (n:p.lb V e)
  (k:p.lb (u⁻¹+P) f)
  (d:g≤ y-p.ord u/\g≤ z/\g≤2*x+f/\h≤ x+f/\h≤ y ∧
   w≤24*p.ord A+y+a+3*g/\w≤24*p.ord A+2*z+3*g ∧
   w≤24*p.ord A+y+e+3*h/\w≤24*p.ord A+z+c+3*h ∧
   w≤24*p.ord A+b+e+3*f/\w≤24*p.ord A+2*c+3*f):
  ulp p A u P Q R S T U V w:=by
 obtain⟨D,G,H,I,J,K,L,M,N,O,W⟩:=d
 have o:p.lb (cMA u P Q R) g:=
  (((q.div C).weaken D).add (r.weaken G)).add (((p1.QB 2 (by decide)).mul k).weaken H)
 have v:p.lb (cMB u P Q) h:=((p1.mul k).weaken I).add (q.weaken J)
 have B:p.lb (cMC u P) f:=k
 have j:p.lb (A^24) (24*p.ord A):=ael.lb.QB (p:=p) (x:=A) (m:=p.ord A) (Or.inr (le_refl _)) 24 (by decide)
 refine⟨?_,?_,?_⟩
 ·have m:=((q.mul s).weaken (m:=w-24*p.ord A-3*g) (by omega)).add ((r.QB 2 (by decide)).weaken (by omega))
  exact(j.mul (m.mul (o.QB 3 (by decide)))).weaken (by omega)
 ·have m:=((q.mul n).weaken (m:=w-24*p.ord A-3*h) (by omega)).add ((r.mul l).weaken (by omega))
  exact(j.mul (m.mul (v.QB 3 (by decide)))).weaken (by omega)
 ·have m:=((t.mul n).weaken (m:=w-24*p.ord A-3*f) (by omega)).add ((l.QB 2 (by decide)).weaken (by omega))
  exact(j.mul (m.mul (B.QB 3 (by decide)))).weaken (by omega)
lemma efP {u:F} (a:u≠0) {q:ℤ} (c:q≤ -p.ord u):p.lb u⁻¹ q:=by
 rw[←one_div]
 have h:p.lb (1:F) 0:=Or.inr (aO1 p).ge
 exact(h.div a).weaken (by omega)
variable (s:agc F) (u A:F)
lemma hNB (c:u≠0) (b:A≠0)
  {P d:ℤ} (a: -P≤ p.ord A) (j:p.ord u≤0) (e:d≤0)
  (h1:p.lb (t1 s u A) (-P)) (h2:p.lb (t2 s u A) (-3*P)) (h3:p.lb (t3 s u A) (-4*P))
  (h4:p.lb (A^7*y4 s u/g s u) (-7*P+d)) (h5:p.lb (A^8*y5 s u/g s u) (-8*P+d))
  (h6:p.lb (A^10*y6 s u/g s u) (-10*P+d)) (h7:p.lb (A^11*y7 s u/g s u) (-11*P+d)):
  ulp p A u (g1 s u/g s u) (g2 s u/g s u) (g3 s u/g s u)
   (y4 s u/g s u) (y5 s u/g s u) (y6 s u/g s u) (y7 s u/g s u) (-24*P+2*d):=by
 let k:=P+p.ord A
 have f:0≤ k:=by unfold k;omega
 unfold t1 at h1
 unfold t2 at h2
 unfold t3 at h3
 have x:=dqS p b h1 (k:= -k) (by unfold k;omega)
 apply fp0 p (g:= -4*k) (h:= -3*k) c x
  (uoG p b h2 (k:= -3*k) (by unfold k;omega))
  (uoG p b h3 (k:= -4*k) (by unfold k;omega))
  (uoG p b h4 (k:= -7*k+d) (by unfold k;omega))
  (uoG p b h5 (k:= -8*k+d) (by unfold k;omega))
  (uoG p b h6 (k:= -10*k+d) (by unfold k;omega))
  (uoG p b h7 (k:= -11*k+d) (by unfold k;omega))
  ((efP p c (q:= -k) (by omega)).add x)
 unfold k
 omega
lemma l3D (e:u≠0) (b:A≠0)
  {m d:ℤ} (a:m-1≤ p.ord A) (f:2≤ m) (j:p.ord u≤ m)
  (h1:p.lb (t1 s u A) (-1)) (h2:p.lb (t2 s u A) (d-1)) (h3:p.lb (t3 s u A) (d-2))
  (h4:p.lb (A^7*y4 s u/g s u) (d-1)) (h5:p.lb (A^8*y5 s u/g s u) (d-2))
  (h6:p.lb (A^10*y6 s u/g s u) (d-2)) (h7:p.lb (A^11*y7 s u/g s u) (d-3))
  (c:p.lb (u⁻¹+g1 s u/g s u) (d-p.ord A-1)):
  ulp p A u (g1 s u/g s u) (g2 s u/g s u) (g3 s u/g s u)
   (y4 s u/g s u) (y5 s u/g s u) (y6 s u/g s u) (y7 s u/g s u) (5*d-6):=by
 unfold t1 at h1
 unfold t2 at h2
 unfold t3 at h3
 apply fp0 p (g:=d-4*p.ord A-2) (h:=d-3*p.ord A-1) e
  (dqS p b h1 (k:= -p.ord A-1) (by omega))
  (uoG p b h2 (k:=d-3*p.ord A-1) (by omega))
  (uoG p b h3 (k:=d-4*p.ord A-2) (by omega))
  (uoG p b h4 (k:=d-7*p.ord A-1) (by omega))
  (uoG p b h5 (k:=d-8*p.ord A-2) (by omega))
  (uoG p b h6 (k:=d-10*p.ord A-2) (by omega))
  (uoG p b h7 (k:=d-11*p.ord A-3) (by omega)) c
 omega
end
section
def diM (P Q R S T U V x y:F):F:=P^2*S+P^2*x+Q^3+Q*S+Q*x+R^2
def diN (P Q R S T U V x y:F):F:=P^5*S+P^4*T+P^3*Q^3+P^3*U+P^2*Q^2*R+P^2*Q*T+P^2*R*S+P^2*V+P*Q*R^2+Q*V+R^3+R*U
def diO (P Q R S T U V x y:F):F:=P^7*y+P^5*V+P^4*R*y+P^4*S^2+P^3*Q^2*T+P^3*R^3+P^2*R*V+P^2*T^2+P^2*T*y+P*Q^4*R+P*Q^2*V+P*R^2*T+P*R^2*y+Q^6+Q^2*R*T+Q^2*R*y+R^4+T*V+U^2+V*y
lemma l2h (a b c d e f g P Q R S T U V x y:F)
  (o:a=P) (p:b=P^2+Q) (q:c=P^3+R)
  (r:d=P^4+P^2*Q+Q^2+S)
  (h:e+d*P+c*Q+b*R+a*S+T=0)
  (k:f+e*P+d*Q+c*R+b*S+a*T+U=0)
  (m:g+f*P+e*Q+d*R+c*S+b*T+a*U+V=0):
  b*(d+x)+c^2=diM P Q R S T U V x y ∧
  b*g+c*f=diN P Q R S T U V x y ∧
  (e+y)*g+f^2=diO P Q R S T U V x y:=by
 subst a b c d
 have j:e=P^5+P^2*R+P*Q^2+T:=by
  linear_combination h-CharTwo.two_eq_zero (R:=F)*(P^5+P^3*Q+P^2*R+P*Q^2+P*S+Q*R+T)
 subst e
 have l:f=P^6+P^4*Q+P^2*S+Q^3+R^2+U:=by
  linear_combination k-CharTwo.two_eq_zero (R:=F)*(P^6+P^4*Q+P^3*R+P^2*Q^2+P^2*S+P*T+Q^3+Q*S+R^2+U)
 subst f
 have n:g=P^7+P^4*R+P^2*T+P*R^2+Q^2*R+V:=by
  linear_combination m-CharTwo.two_eq_zero (R:=F)*(P^7+P^5*Q+P^4*R+P^3*S+P^2*Q*R+P^2*T+P*Q^3+P*R^2+P*U+Q^2*R+Q*T+R*S+V)
 subst g
 refine⟨?_,?_,?_⟩
 ·unfold diM
  linear_combination CharTwo.two_eq_zero (R:=F)*(P^6+P^4*Q+P^3*R+P^2*Q^2)
 ·unfold diN
  linear_combination CharTwo.two_eq_zero (R:=F)*(P^9+P^7*Q+P^6*R+P^4*Q*R+P^3*R^2+Q^3*R)
 ·unfold diO
  linear_combination CharTwo.two_eq_zero (R:=F)*(P^12+P^10*Q+P^9*R+P^8*Q^2+P^8*S+P^7*T+P^6*Q^3+P^6*Q*S+2*P^6*R^2+P^6*U+P^5*Q^2*R+P^4*Q^4+P^4*Q*R^2+P^4*Q*U+P^4*R*T+P^2*Q^3*S+P^2*Q^2*R^2+P^2*R^2*S+P^2*S*U+Q^3*R^2+Q^3*U+R^2*U)
lemma lYJ (u a b c P Q R:F) (g:u≠0)
  (d:a=P) (e:b=P^2+Q) (f:c=P^3+R):
  cMA u a b c=Q/u+R/\cMB u a b=P/u+Q/\cMC u a=u⁻¹+P:=by
 subst a b c
 unfold cMA cMB cMC
 refine⟨?_,?_,rfl⟩<;>field_simp
 ·linear_combination CharTwo.two_eq_zero (R:=F)*(P^2+u*P^3)
 ·linear_combination CharTwo.two_eq_zero (R:=F)*(u*P^2)
end
section
omit [CharP F 2] in
lemma lYH (p:ael F) (u P Q R S T U V x y A:F)
  {k:ℤ} (G:u≠0) (uo:p.ord u=0) (aa:0≤ p.ord A) (hk:0≤ k)
  (a:p.lb P (-k-p.ord A))
  (b:p.lb Q (-k-3*p.ord A))
  (c:p.lb R (-k-4*p.ord A))
  (o:p.lb S (-k-7*p.ord A))
  (d:p.lb T (-k-8*p.ord A))
  (D:p.lb U (-k-10*p.ord A))
  (e:p.lb V (-k-11*p.ord A))
  (hx:p.lb x k) (h:p.lb y k):
  p.lb (A^24*(diM P Q R S T U V x y*(Q/u+R)^3)) (-9*k) ∧
  p.lb (A^24*(diN P Q R S T U V x y*(P/u+Q)^3)) (-9*k) ∧
  p.lb (A^24*(diO P Q R S T U V x y*(u⁻¹+P)^3)) (-9*k):=by
 have j:=((b.div G).weaken (m:= -k-4*p.ord A) (by omega)).add c
 have l:=((a.div G).weaken (m:= -k-3*p.ord A) (by omega)).add b
 have n:=(efP p G (q:= -k-p.ord A) (by omega)).add a
 have B:p.lb A (p.ord A):=Or.inr (le_refl _)
 have C:=B.QB 24 (by decide)
 refine⟨?_,?_,?_⟩
 ·have m:p.lb (diM P Q R S T U V x y) (-6*k-10*p.ord A):=by
   unfold diM
   have r:=((a.QB 2 (by decide)).mul o).weaken (m:= -6*k-10*p.ord A) (by omega)
   have s:=((a.QB 2 (by decide)).mul hx).weaken (m:= -6*k-10*p.ord A) (by omega)
   have t:=(b.QB 3 (by decide)).weaken (m:= -6*k-10*p.ord A) (by omega)
   have v:=(b.mul o).weaken (m:= -6*k-10*p.ord A) (by omega)
   have w:=(b.mul hx).weaken (m:= -6*k-10*p.ord A) (by omega)
   have z:=(c.QB 2 (by decide)).weaken (m:= -6*k-10*p.ord A) (by omega)
   exact(((((r.add s).add t).add v).add w).add z)
  exact(C.mul (m.mul (j.QB 3 (by decide)))).weaken (by omega)
 ·have m:p.lb (diN P Q R S T U V x y) (-6*k-14*p.ord A):=by
   unfold diN
   have r:=((a.QB 5 (by decide)).mul o).weaken (m:= -6*k-14*p.ord A) (by omega)
   have s:=((a.QB 4 (by decide)).mul d).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t:=((a.QB 3 (by decide)).mul (b.QB 3 (by decide))).weaken (m:= -6*k-14*p.ord A) (by omega)
   have v:=((a.QB 3 (by decide)).mul D).weaken (m:= -6*k-14*p.ord A) (by omega)
   have w:=(((a.QB 2 (by decide)).mul (b.QB 2 (by decide))).mul c).weaken (m:= -6*k-14*p.ord A) (by omega)
   have z:=(((a.QB 2 (by decide)).mul b).mul d).weaken (m:= -6*k-14*p.ord A) (by omega)
   have W:=(((a.QB 2 (by decide)).mul c).mul o).weaken (m:= -6*k-14*p.ord A) (by omega)
   have i:=((a.QB 2 (by decide)).mul e).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t8:=((a.mul b).mul (c.QB 2 (by decide))).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t9:=(b.mul e).weaken (m:= -6*k-14*p.ord A) (by omega)
   have f:=(c.QB 3 (by decide)).weaken (m:= -6*k-14*p.ord A) (by omega)
   have g:=(c.mul D).weaken (m:= -6*k-14*p.ord A) (by omega)
   exact(((((((((((r.add s).add t).add v).add w).add z).add W).add i).add t8).add t9).add f).add g)
  exact(C.mul (m.mul (l.QB 3 (by decide)))).weaken (by omega)
 ·have m:p.lb (diO P Q R S T U V x y) (-6*k-20*p.ord A):=by
   unfold diO
   have r:=((a.QB 7 (by decide)).mul h).weaken (m:= -6*k-20*p.ord A) (by omega)
   have s:=((a.QB 5 (by decide)).mul e).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t:=(((a.QB 4 (by decide)).mul c).mul h).weaken (m:= -6*k-20*p.ord A) (by omega)
   have v:=((a.QB 4 (by decide)).mul (o.QB 2 (by decide))).weaken (m:= -6*k-20*p.ord A) (by omega)
   have w:=(((a.QB 3 (by decide)).mul (b.QB 2 (by decide))).mul d).weaken (m:= -6*k-20*p.ord A) (by omega)
   have z:=((a.QB 3 (by decide)).mul (c.QB 3 (by decide))).weaken (m:= -6*k-20*p.ord A) (by omega)
   have W:=(((a.QB 2 (by decide)).mul c).mul e).weaken (m:= -6*k-20*p.ord A) (by omega)
   have i:=((a.QB 2 (by decide)).mul (d.QB 2 (by decide))).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t8:=(((a.QB 2 (by decide)).mul d).mul h).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t9:=((a.mul (b.QB 4 (by decide))).mul c).weaken (m:= -6*k-20*p.ord A) (by omega)
   have f:=((a.mul (b.QB 2 (by decide))).mul e).weaken (m:= -6*k-20*p.ord A) (by omega)
   have g:=((a.mul (c.QB 2 (by decide))).mul d).weaken (m:= -6*k-20*p.ord A) (by omega)
   have H:=((a.mul (c.QB 2 (by decide))).mul h).weaken (m:= -6*k-20*p.ord A) (by omega)
   have I:=(b.QB 6 (by decide)).weaken (m:= -6*k-20*p.ord A) (by omega)
   have J:=(((b.QB 2 (by decide)).mul c).mul d).weaken (m:= -6*k-20*p.ord A) (by omega)
   have K:=(((b.QB 2 (by decide)).mul c).mul h).weaken (m:= -6*k-20*p.ord A) (by omega)
   have L:=(c.QB 4 (by decide)).weaken (m:= -6*k-20*p.ord A) (by omega)
   have M:=(d.mul e).weaken (m:= -6*k-20*p.ord A) (by omega)
   have N:=(D.QB 2 (by decide)).weaken (m:= -6*k-20*p.ord A) (by omega)
   have O:=(e.mul h).weaken (m:= -6*k-20*p.ord A) (by omega)
   exact(((((((((((((((((((r.add s).add t).add v).add w).add z).add W).add i).add t8).add t9).add f).add g).add H).add I).add J).add K).add L).add M).add N).add O)
  exact(C.mul (m.mul (n.QB 3 (by decide)))).weaken (by omega)
end
section
variable (s y:agc F) (u:F) (d:Om F)
private lemma gcm:
  y4 s u=q4 s u+u/u^4/\y5 s u=q5 s u+1/u^4:=by
 unfold q4 q5 y4 y5 uoV aop g g1 c0 c1 c2 c3
 simp only[add_assoc _ (1:F) 1,CharTwo.add_self_eq_zero,add_zero,
  show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3,
  zero_pow (by decide:8≠0),mul_zero,add_zero]
 constructor<;>ring
lemma lYI (du:d.d1 u≠0) (l:g s u*g y u=1)
  (f:u≠0) (n:g s u≠0) (t:g y u≠0)
  (p:ael F) (A:F) (j:A≠0)
  {k:ℤ} (q:p.ord u=0) (x:0≤ p.ord A) (D:0≤ k) (r:p.ord (g s u)= -k)
  (h1:p.lb (t1 y u A) (-k))
  (h2:p.lb (t2 y u A) (-k))
  (h3:p.lb (t3 y u A) (-k))
  (h4:p.lb (A^7*q4 y u/g y u) (-k))
  (h5:p.lb (A^8*q5 y u/g y u) (-k))
  (h6:p.lb (A^10*q6 y u/g y u) (-k))
  (h7:p.lb (A^11*q7 y u/g y u) (-k)):
  ulp p A u (g1 s u/g s u) (g2 s u/g s u) (g3 s u/g s u)
   (y4 s u/g s u) (y5 s u/g s u) (y6 s u/g s u) (y7 s u/g s u) (-9*k):=by
 obtain⟨a,b,c,e⟩:=epm s y u d du l n t
 obtain⟨v,w⟩:=ftm s y u d du l f
 have z:=jaU s u d y du l f
 have o:q4 s u/g s u=(g1 y u/g y u)^4+(g1 y u/g y u)^2*(g2 y u/g y u)+
   (g2 y u/g y u)^2+q4 y u/g y u:=by
  rw[b4U _ _ f,b4U _ _ f]
  rw[add_div,add_div,div_right_comm (g s u),div_right_comm (g y u),div_self n,div_self t]
  linear_combination e
 have m:=lYJ u _ _ _ _ _ _ f a b c
 have h:=l2h _ _ _ _ (q5 s u/g s u) (q6 s u/g s u) (q7 s u/g s u)
   _ _ _ _ (q5 y u/g y u) (q6 y u/g y u) (q7 y u/g y u)
   (u/u^4/g s u) (1/u^4/g s u) a b c o
   (by field_simp;linear_combination v)
   (by field_simp;linear_combination w)
   (by field_simp;linear_combination z)
 have B:y6 s u=q6 s u:=rfl
 have C:y7 s u=q7 s u:=rfl
 have G:p.lb (u/u^4/g s u) k:=by
  right
  rw[p.div (div_ne_zero f (pow_ne_zero 4 f)) n,p.div f (pow_ne_zero 4 f),p.pow f,q,r]
  omega
 have H:p.lb (1/u^4/g s u) k:=by
  right
  rw[p.div (div_ne_zero one_ne_zero (pow_ne_zero 4 f)) n,p.div one_ne_zero (pow_ne_zero 4 f),
   aO1,p.pow f,q,r]
  omega
 unfold ulp
 rw[m.1,m.2.1,m.2.2,(gcm s u).1,(gcm s u).2,add_div,add_div,B,C,h.1,h.2.1,h.2.2]
 unfold t1 at h1
 unfold t2 at h2
 unfold t3 at h3
 exact lYH p u _ _ _ _ _ _ _ _ _ A f q x D
  (dqS p j h1 (by omega)) (uoG p j h2 (by omega))
  (uoG p j h3 (by omega)) (uoG p j h4 (by omega))
  (uoG p j h5 (by omega)) (uoG p j h6 (by omega))
  (uoG p j h7 (by omega)) G H
end
section
variable (s:agc F) (u:F) (d:Om F) (J e:F) (p:ael F)
section
lemma l8k {t:F} (w:aLn d t) (C:t≠0) (n:p.ord t=1)
  (D:e*u=J) (j:u≠0) (du:d.d1 u≠0) (o:g s u≠0)
  (Q: ∀ z:F,z^2≠u) (us:p.ord u=0)
  (zero:aRC s u=0) (O:e*d.d1 J+J*d.d1 e≠0)
  (a:p.lb (e*d.d1 J+J*d.d1 e) 0) (b:p.lb (aIf d J e) 0)
  (c:p.lb (aUh d J e) 0) (r:p.lb (bbR d J e) 0) (l:p.lb e 0)
  {k:ℤ} (W:p.ord (g s u)= -k):
  p.lb (bdV s u (e*d.d1 J+J*d.d1 e)) (if k≤0 then 11*k else -9*k):=by
 let A:=e*d.d1 J+J*d.d1 e
 have aa:0≤ p.ord A:=a.resolve_left O
 have f:A≠0:=O
 have v4:=p.pow j 4
 have V:=(a.QB 7 (by decide)).weaken (m:=0) (by decide)
 by_cases h:k≤0
 ·rw[ite_eq_left h]
  have i:p.lb (g s u) 0:=Or.inr (by omega)
  have uv:p.lb u 0:=Or.inr us.ge
  obtain⟨R,S,T,U⟩:=p.umY d w C n _ i
  obtain⟨I,K,L,P⟩:=aIA s u d J e p D o a b c r l R S T U
   (j₁:=k) (j₂:=k) (j₃:=k) (j₄:=k) (by omega)
  have B:p.lb (A^7*g4 s u) 0:=
   dIc p o W (P.weaken (by omega))
  have Z:p.lb (A^7*y4 s u) 0:=by
   rw[dOb s u j,mul_add]
   exact B.add ((V.mul ((i.add uv).div (pow_ne_zero 4 j))).weaken (by omega))
  obtain⟨M,G⟩:=eih p s u d J e w C n D j a b l Z
  have N:=hUB s u d J e p w C n D j l G
  apply dhV p s u A j o Q zero
  unfold t1 at I
  unfold t2 at K
  unfold t3 at L
  have x:=dqS p f I (k:=k-p.ord A) (by omega)
  apply fp0 p (g:=3*k-4*p.ord A) (h:=2*k-3*p.ord A) j x
   (uoG p f K (k:=k-3*p.ord A) (by omega))
   (uoG p f L (k:=k-4*p.ord A) (by omega))
   (uoG p f (Z.div o) (k:=k-7*p.ord A) (by omega))
   (uoG p f (M.div o) (k:=k-8*p.ord A) (by omega))
   (uoG p f (G.div o) (k:=k-10*p.ord A) (by omega))
   (uoG p f (N.div o) (k:=k-11*p.ord A) (by omega))
   ((efP p j (q:=k-p.ord A) (by omega)).add x)
  omega
 rw[ite_eq_right h]
 obtain⟨y,iy⟩:=u1z (u4r w.split Q) (g s u)⁻¹
 have v:g y u≠0:=by rw[←iy];exact inv_ne_zero o
 have H:g s u*g y u=1:=by rw[←iy,mul_inv_cancel₀ o]
 have yo:p.ord (g y u)=k:=by
  have:=p.mul o v
  rw[H,aO1] at this
  omega
 have yh:p.lb (g y u) 0:=Or.inr (by omega)
 obtain⟨R,S,T,U⟩:=p.umY d w C n _ yh
 obtain⟨I,K,L,P⟩:=aIA y u d J e p D v a b c r l R S T U
  (j₁:= -k) (j₂:= -k) (j₃:= -k) (j₄:= -k) (by omega)
 have B:p.lb (A^7*g4 y u) 0:=dIc p v yo P
 have Z:p.lb (A^7*y4 (aop y) u) 0:=by
  change p.lb (A^7*q4 y u) 0
  rw[b4U y u j,mul_add]
  exact B.add ((V.mul (yh.div (pow_ne_zero 4 j))).weaken (by omega))
 obtain⟨M,G⟩:=eih p (aop y) u d J e w C n D j a b l Z
 have N:=hUB (aop y) u d J e p w C n D j l G
 apply dhV p s u A j o Q zero
 exact lYI s y u d du H j o v p A O us aa (by omega) W I K L
  ((Z.div v).weaken (by omega)) ((M.div v).weaken (by omega))
  ((G.div v).weaken (by omega)) ((N.div v).weaken (by omega))
end
section
lemma lKl {t:F} (m:aLn d t) (o:t≠0) (h:p.ord t=1)
  (q:e*u=J) (j:u≠0) (k:g s u≠0)
  (O: ∀ z:F,z^2≠u) (zero:aRC s u=0) (w:e*d.d1 J+J*d.d1 e≠0)
  {z:ℤ} (W:1≤ z) (L:p.ord e=z) (i:p.ord u= -z)
  (a:p.lb (e*d.d1 J+J*d.d1 e) 0)
  (b:p.lb (aIf d J e) 0) (c:p.lb (aUh d J e) 0) (r:p.lb (bbR d J e) 0):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (bdV s u A) (2*min 0 (p.ord (u/g s u))):=by
 let A:=e*d.d1 J+J*d.d1 e
 let l:=min 0 (p.ord (u/g s u))
 have n:l≤0:=min_le_left _ _
 have f:p.lb e z:=Or.inr L.ge
 have N:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain⟨D,G,H,I⟩:=p.aES d m o (Or.inl h) _ _ N
 obtain⟨Q,R,S,T⟩:=aIA s u d J e p q k a b c r f D G H I
  (j₁:=0) (j₂:=0) (j₃:=0) (j₄:=0) (by omega)
 have v:p.lb (1:F) l:=Or.inr (by rw[aO1];exact n)
 have M:p.lb (u/g s u) l:=Or.inr (min_le_right _ _)
 have C:p.lb (A^7*y4 s u/g s u) l:=by
  rw[cLr _ _ _ j k]
  exact(T.weaken n).add ((((a.QB 3 (by decide)).mul
   ((a.div j).QB 4 (by decide))).mul (v.add M)).weaken (by omega))
 obtain⟨U,B⟩:=b2F s u d J e p m o (Or.inl h) q j k a b f C
  (x:=l) (y:=l) (by omega)
 have V:=eDx s u d J e p m o (Or.inl h) q j k f B (x:=l) (by omega)
 apply dhV p s u A j k O zero
 have K:=hNB p s u A j w (P:=0) (d:=l) (by simpa using a.resolve_left w)
  (by omega) n Q R S (by simpa using C) (by simpa using U) (by simpa using B) (by simpa using V)
 simpa only[mul_zero,zero_add] using K
theorem lVU {t:F} (hc:aLn d t) (ht:t≠0) (htv:p.ord t= -1)
  (hu:e*u=J) (un:u≠0) (hg:g s u≠0)
  (ns: ∀ z:F,z^2≠u) (zero:aRC s u=0) (an:e*d.d1 J+J*d.d1 e≠0) (u0:p.ord u≤0) {P z:ℤ}
  (hz:2*z≤ P) (_z0:0≤ z) (den:p.lb e (-z))
  (a:p.lb (e*d.d1 J+J*d.d1 e) (-P)) (b:p.lb (e*d.d2 J+J*d.d2 e) (-P))
  (c:p.lb (e*d.d3 J+J*d.d3 e) (-P)) (r:p.lb (e*d.d4 J+J*d.d4 e) (-P)):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (bdV s u A) (-24*P):=by
 obtain ⟨e1,e2,e3,_⟩:=p.aES d hc ht (Or.inr htv) e (-z) den
 obtain ⟨B,C,D⟩:=p.bmz d den (e1.weaken (by omega)) (e2.weaken (by omega))
  (e3.weaken (by omega)) a b c r
 have g0:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain ⟨g1',g2',g3',g4'⟩:=p.aES d hc ht (Or.inr htv) _ _ g0
 obtain ⟨q1,q2,q3,q4⟩:=aIA s u d J e p hu hg a B C D den g1' g2' g3' g4'
  (j₁:= -P) (j₂:= -3*P) (j₃:= -4*P) (j₄:= -7*P) (by omega)
 let A:=e*d.d1 J+J*d.d1 e
 let l:ℤ:=0
 have hl:l≤0:=le_rfl
 have z4:p.lb (A^7*y4 s u/g s u) (-7*P+l):=by
  let w:=A^7*y4 s u/g s u
  by_cases hn:w=0
  ·exact Or.inl hn
  right
  change -7*P+0≤p.ord w
  by_contra! jR
  let m:=p.ord w
  have mw:p.lb w m:=Or.inr le_rfl
  obtain ⟨b5,b6⟩:=b2F s u d J e p hc ht (Or.inr htv) hu un hg a B den mw
   (x:=m-P) (y:=m-3*P) (by omega)
  have hh:=hQT s u A hg
  simp only [aIQ,zero,mul_zero,zero_div] at hh
  have hw:w^3=A*t2 s u A*w*(A^10*y6 s u/g s u)+
    A^2*t2 s u A*(A^8*y5 s u/g s u)^2+A^3*(t3 s u A)^2*(A^10*y6 s u/g s u):=by
   unfold w
   linear_combination hh+CharTwo.two_eq_zero (R:=F)*(A^7*y4 s u/g s u)^3
  have paid:p.lb (w^3) (2*m-7*P):=by
   rw[hw]
   refine ael.lb.add (ael.lb.add ?_ ?_) ?_
   ·exact (((a.mul q2).mul mw).mul b6).weaken (by omega)
   ·exact (((a.QB 2 (by decide)).mul q2).mul (b5.QB 2 (by decide))).weaken (by omega)
   ·exact (((a.QB 3 (by decide)).mul (q3.QB 2 (by decide))).mul b6).weaken (by omega)
  have hord:=paid.resolve_left (pow_ne_zero 3 hn)
  rw[p.pow hn] at hord
  omega
 obtain ⟨y5,y6⟩:=b2F s u d J e p hc ht (Or.inr htv) hu un hg a B den z4
  (x:= -8*P+l) (y:= -10*P+l) (by omega)
 have y7:=eDx s u d J e p hc ht (Or.inr htv) hu un hg den y6 (x:= -11*P+l) (by omega)
 apply dhV p s u A un hg ns zero
 simpa only [l,mul_zero,add_zero] using hNB p s u A un an (P:=P) (d:=l) (a.resolve_left an) u0 hl q1 q2 q3 z4 y5 y6 y7
lemma l3z {t:F} (G:aLn d t) (H:t≠0) (n:p.ord t=1)
  (I:e*u=J) (v:u≠0) (B:g s u≠0)
  (ns: ∀ z:F,z^2≠u) (zero:aRC s u=0) (P:e*d.d1 J+J*d.d1 e≠0)
  {f:F} (Q:u/g s u=f) (hp:f+1≠0)
  {m z:ℤ} (hm:2≤ m) (hz:0≤ z) (eo:p.ord e=z) (uo:p.ord u=m-z)
  (L:m-1≤ p.ord (e*d.d1 J+J*d.d1 e))
  (b:p.lb (aIf d J e) 0) (c:p.lb (aUh d J e) 0) (r:p.lb (bbR d J e) 0):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (bdV s u A) (5*p.ord (f+1)-6):=by
 let A:=e*d.d1 J+J*d.d1 e
 let w:=aop s
 have j:g w u/g s u=f+1:=by rw[a9d,add_div,div_self B,Q,add_comm]
 have K:g w u≠0:=by
  intro hn
  rw[hn,zero_div] at j
  exact hp j.symm
 have C:p.lb A (m-1):=Or.inr L
 have l:p.lb e z:=Or.inr eo.ge
 have gv:p.lb (g w u) (p.ord (g w u)):=Or.inr (le_refl _)
 obtain⟨V,W,i,a4⟩:=p.aES d G H (Or.inl n) _ _ gv
 obtain⟨S,q2,q3,q4⟩:=aIA w u d J e p I K C b c r l V W i a4
  (j₁:= -1) (j₂:= -1) (j₃:= -2) (j₄:= -1) (by omega)
 have a:p.lb (g w u/g s u) (p.ord (f+1)):=Or.inr (by rw[j])
 have N:p.lb (t2 s u A) (p.ord (f+1)-1):=by
  have D:t2 s u A=t2 w u A*(g w u/g s u):=by
   unfold t2
   rw[←mul_div_assoc,div_mul_cancel₀ _ K]
   rfl
  rw[D]
  exact(q2.mul a).weaken (by omega)
 have O:p.lb (t3 s u A) (p.ord (f+1)-2):=by
  have D:t3 s u A=t3 w u A*(g w u/g s u):=by
   unfold t3
   rw[←mul_div_assoc,div_mul_cancel₀ _ K]
   rfl
  rw[D]
  exact(q3.mul a).weaken (by omega)
 have U:p.lb (A^7*y4 s u/g s u) (p.ord (f+1)-1):=by
  rw[cLr _ _ _ v B,Q,add_comm (1:F)]
  have D:t4 s u A=t4 w u A*(g w u/g s u):=by
   unfold t4
   rw[←mul_div_assoc,div_mul_cancel₀ _ K]
   rfl
  have ro:=congrArg p.ord j
  rw[D,←j]
  exact((q4.mul a).weaken (by omega)).add
   ((((C.QB 3 (by decide)).mul ((C.div v).QB 4 (by decide))).mul a).weaken (by omega))
 obtain⟨y5,T⟩:=b2F s u d J e p G H (Or.inl n) I v B C b l U
  (x:=p.ord (f+1)-2) (y:=p.ord (f+1)-2) (by omega)
 have y7:=eDx s u d J e p G H (Or.inl n) I v B l T (x:=p.ord (f+1)-3) (by omega)
 have gs:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain⟨s1,s2,s3,s4⟩:=p.aES d G H (Or.inl n) _ _ gs
 have M:=(aIA s u d J e p I B C b c r l s1 s2 s3 s4
  (j₁:= -1) (j₂:= -1) (j₃:= -2) (j₄:= -1) (by omega)).1
 have o:u⁻¹+g1 s u/g s u=(u⁻¹+g1 w u/g w u)*(g w u/g s u):=by
  have gh:g1 w u=g1 s u+1:=by
   unfold w aop g1 c1 c3
   rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
   ring
  field_simp
  rw[gh,show g w u=g s u+u from a9d s u]
  linear_combination -CharTwo.two_eq_zero (R:=F)*u
 have cc:p.lb (u⁻¹+g1 s u/g s u) (p.ord (f+1)-p.ord A-1):=by
  rw[o]
  unfold t1 at S
  have ha:m-1≤ p.ord A:=L
  have h:=dqS p P S (k:= -p.ord A-1) (by unfold A;omega)
  exact(((efP p v (q:= -p.ord A-1) (by omega)).add h).mul a).weaken (by omega)
 apply dhV p s u A v B ns zero
 exact l3D p s u A v P L hm (by omega) M N O U y5 T y7 cc
end
end
end
end ProximityPrize.SubmissionBinaryLower.Gj.KO
end UnitPDCGlobal47

section UnitGroupOfJPNative45
section
namespace ProximityPrize.SubmissionBinaryLower.Gj.KO
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
section
def bM7 (x0 x1 x2 x3 x4 _x5 x6 x7:F):F:=
 x0*x0*x0+x0*x0*x4+x0*x1*x1+x0*x2*x4+x0*x2*x6+x0*x3*x3+x0*x4*x6+x1*x1*x2+x1*x1*x4+x1*x1*x6+x2*x2*x2+x2*x2*x6+x2*x4*x6+x2*x7*x7+x3*x3*x6+x4*x7*x7
def bWi (x0 x1 x2 x3 x4 x5 x6 x7:F):F:=
 x0*x0*x0+x0*x0*x2+x0*x0*x4+x0*x0*x6+x0*x1*x1+x0*x3*x5+x0*x3*x7+x0*x5*x7+x0*x6*x6+x1*x1*x4+x1*x2*x5+x1*x2*x7+x1*x3*x4+x1*x3*x6+x1*x4*x7+x1*x5*x6+x2*x2*x4+x2*x2*x6+x2*x5*x7+x2*x6*x6+x2*x7*x7+x3*x4*x7+x3*x5*x6+x6*x7*x7
def bxF (x0 x1 x2 x3 _x4 _x5 x6 x7:F):F:=
 x0*x3+x0*x7+x1*x2+x1*x6+x2*x7+x3*x6
private lemma i1o (p a I s b:F):
  ((p+a)*s+a^2)*I+((p+a)*b+a*s)*(I+a)+(a*b+s^2)*(I+p) =
   (I+p)*s^2+a^2*(I+s+b)+p*I*(s+b):=by
 linear_combination CharTwo.two_eq_zero (R:=F)*(a*I*s+p*a*b+a*I*b)
private lemma i1p (p a I s b x3:F):
  ((I+p)*s^2+a^2*(I+s+b)+p*I*(s+b))+((p+a)*s+a^2)*(I+p)+((p+a)*b+a*s)*(I+p+a+b+x3) =
   p^2*s+p^2*b+p*a^2+p*s^2+p*b^2+p*b*x3+a*I*b+a*s*b+a*s*x3+a*b^2+a*b*x3+I*s^2:=by
 linear_combination CharTwo.two_eq_zero (R:=F)*(p*a*s+p*a*b+p*I*s+p*I*b+a^2*I+a^2*s+a^2*b+a*I*s)
private lemma iP2 (I p a x0 x1 x2 x3:F):
  x0^3+x0^2*x2+x0^2*(I+x0)+x0^2*(p+x2)+x0*x1^2+x0*x3*(a+x3)+x0*(p+x2)^2+x1^2*(I+x0)+x1*x2*(a+x3)+x1*x3*(I+x0)+x1*x3*(p+x2)+x1*(I+x0)*(a+x3)+x2^2*(I+x0)+x2^2*(p+x2)+x2*(p+x2)^2+x2*(a+x3)^2+x3*(I+x0)*(a+x3)+(p+x2)*(a+x3)^2 =
   p^2*(x0+x2)+p*a^2+p*(x0^2+x2^2+x3^2+x1*x3)+a*I*(x1+x3)+a*x1*(x0+x2)+I*(x0^2+x1^2+x2^2+x3^2):=by
 linear_combination CharTwo.two_eq_zero (R:=F)*(p*a*x3+p*x0*x2+p*x2^2+a^2*x2+a*x0*x3+2*a*x2*x3+I*x1*x3+x0^3+x0^2*x2+x0*x1^2+x0*x1*x3+x0*x2^2+x0*x3^2+x1*x2*x3+x2^3+x2*x3^2)
private lemma iP1 (m k l R a b I c:F):
  m*((R^2+b^2)*I+R^3)+k*((R^2+b^2)*(I+c)+a*R^2)+l*(R^2+b^2)*R =
   b^2*(m*I+k*(I+c)+l*R)+R^2*(m*I+k*(I+c)+l*R+m*R+k*a):=by ring
private lemma iI5 (A K x5 u:F):A+K*(x5+u) = (A+x5*K)+u*K:= by ring
lemma hEt (x0 x1 x2 x3 x4 x5 x6 x7 u:F):
  b6k x0 x1 x2 x3 x4 x5 x6 x7 u =
   (x1+x3+x5+x7+u)^2*bM7 x0 x1 x2 x3 x4 x5 x6 x7 +
   (x0+x2+x4+x6)^2*(bWi x0 x1 x2 x3 x4 x5 x6 x7+u*bxF x0 x1 x2 x3 x4 x5 x6 x7):=by
 let a:=x0+x1+x2+x3+x4+x5+x6+x7+u
 let f:=x1+x3+x5+x7+u
 let j:=x2+x3+x6+x7
 let b:=x3+x7
 let m:=j*(x0+x1+x2+x3)+b^2
 let k:=j*(x1+x3)+b*(x0+x1+x2+x3)
 let l:=b*(x1+x3)+(x0+x1+x2+x3)^2
 let R:=x0+x2+x4+x6
 let I:=x0+x4
 let p:=x2+x6
 let s:=x0+x1+x2+x3
 let c:=x1+x3
 have n:j=p+b:=by unfold j p b;ring
 have C:R=I+p:=by unfold R I p;ring
 have d:s^2=x0^2+x1^2+x2^2+x3^2:=by unfold s;simp only[add_pow_char _ _ 2]
 have o:b^2=x3^2+x7^2:=by unfold b;simp only[add_pow_char _ _ 2]
 have g:s+c=x0+x2:=by unfold s c;linear_combination CharTwo.two_eq_zero (R:=F)*(x1+x3)
 have q:I+s+c=x2+x4:=by rw[add_assoc,g];unfold I;linear_combination CharTwo.two_eq_zero (R:=F)*x0
 have e:bM7 x0 x1 x2 x3 x4 x5 x6 x7=(I+p)*s^2+b^2*(I+s+c)+p*I*(s+c):=by
  rw[← C,d,o,g,q]
  unfold R p I bM7
  linear_combination -CharTwo.two_eq_zero (R:=F)*(x0^2*(x2+x6)+x2^2*(x0+x4)+x3^2*(x2+x4))
 have t:m*I+k*(I+b)+l*R=bM7 x0 x1 x2 x3 x4 x5 x6 x7:=by
  rw[e]
  have x:m=(p+b)*s+b^2:=by unfold m;rw[n]
  have v:k=(p+b)*c+b*s:=by unfold k;rw[n]
  have D:l=b*c+s^2:=by unfold l;rfl
  rw[x,v,D,C]
  exact i1o p b I s c
 have w:bM7 x0 x1 x2 x3 x4 x5 x6 x7+m*R+k*a=bWi x0 x1 x2 x3 x4 x5 x6 x7+u*bxF x0 x1 x2 x3 x4 x5 x6 x7:=by
  have P:k=bxF x0 x1 x2 x3 x4 x5 x6 x7:=by
   unfold k j b bxF
   linear_combination CharTwo.two_eq_zero (R:=F)*(x2*x3+(x1+x3)*(x3+x7))
  have r:a=(I+p+b+c+x3)+(x5+u):=by
   unfold a I p b c
   linear_combination -CharTwo.two_eq_zero (R:=F)*x3
  have x:m=(p+b)*s+b^2:=by unfold m;rw[n]
  have v:k=(p+b)*c+b*s:=by unfold k;rw[n]
  have G:((I+p)*s^2+b^2*(I+s+c)+p*I*(s+c))+m*R+k*(I+p+b+c+x3) =
    p^2*s+p^2*c+p*b^2+p*s^2+p*c^2+p*c*x3+b*I*c+b*s*c+b*s*x3+b*c^2+b*c*x3+I*s^2:=by
   rw[x,v,C];exact i1p p b I s c x3
  have B:x1=c+x3:=by unfold c;linear_combination -CharTwo.two_eq_zero (R:=F)*x3
  have A:x0^2+x2^2+x3^2+x1*x3=s^2+c^2+c*x3:=by
   rw[d,B];linear_combination -CharTwo.two_eq_zero (R:=F)*(c^2+c*x3)
  have z:p^2*(x0+x2)+p*b^2+p*(x0^2+x2^2+x3^2+x1*x3)+b*I*(x1+x3)+b*x1*(x0+x2)+I*(x0^2+x1^2+x2^2+x3^2) =
    p^2*s+p^2*c+p*b^2+p*s^2+p*c^2+p*c*x3+b*I*c+b*s*c+b*s*x3+b*c^2+b*c*x3+I*s^2:=by
   rw[← g,← d,A,show x1+x3=c from rfl,B];ring
  have h:bWi x0 x1 x2 x3 x4 x5 x6 x7 =
    (x0^3+x0^2*x2+x0^2*x4+x0^2*x6+x0*x1^2+x0*x3*x7+x0*x6^2+x1^2*x4+x1*x2*x7+x1*x3*x4+x1*x3*x6+x1*x4*x7+x2^2*x4+x2^2*x6+x2*x6^2+x2*x7^2+x3*x4*x7+x6*x7^2)+x5*bxF x0 x1 x2 x3 x4 x5 x6 x7:=by
   unfold bWi bxF;ring
  have H:x4=I+x0:=by unfold I;linear_combination -CharTwo.two_eq_zero (R:=F)*x0
  have J:x6=p+x2:=by unfold p;linear_combination -CharTwo.two_eq_zero (R:=F)*x2
  have K:x7=b+x3:=by unfold b;linear_combination -CharTwo.two_eq_zero (R:=F)*x3
  have y:x0^3+x0^2*x2+x0^2*x4+x0^2*x6+x0*x1^2+x0*x3*x7+x0*x6^2+x1^2*x4+x1*x2*x7+x1*x3*x4+x1*x3*x6+x1*x4*x7+x2^2*x4+x2^2*x6+x2*x6^2+x2*x7^2+x3*x4*x7+x6*x7^2 =
    p^2*(x0+x2)+p*b^2+p*(x0^2+x2^2+x3^2+x1*x3)+b*I*(x1+x3)+b*x1*(x0+x2)+I*(x0^2+x1^2+x2^2+x3^2):=by
   rw[H,J,K];exact iP2 I p b x0 x1 x2 x3
  rw[e,r,mul_add k,← add_assoc,G,← z,← y,h,P]
  exact iI5 _ _ x5 u
 have L:a=R+f:=by unfold a R f;ring
 have M:a+f=R:=by rw[L,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have N:R+j=I+b:=by
  unfold R j I b
  linear_combination CharTwo.two_eq_zero (R:=F)*(x2+x6)
 have O:I+b+b=I:=by rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have Q:a^2=R^2+f^2:=by rw[L,add_pow_char _ _ 2]
 change m*(a^2*(a+f+j+b)+(a+f)^3)+k*(a^2*(a+f+j)+a*(a+f)^2)+l*a^2*(a+f) =
  f^2*bM7 x0 x1 x2 x3 x4 x5 x6 x7+R^2*(bWi x0 x1 x2 x3 x4 x5 x6 x7+u*bxF x0 x1 x2 x3 x4 x5 x6 x7)
 rw[M,N,O,← w,← t,Q]
 exact iP1 m k l R a f I b
end
section
end
section
variable (p:ael F)
omit [CharP F 2] in
lemma l2g (s:agc F) (u:F) (m:u≠0) (l:p.ord u=1)
  {n:ℤ} (z:p.lb (g s u) n):
  p.lb (s.a^8) (n+(0-n)%8) ∧
  p.lb (u*s.b^8) (n+(1-n)%8) ∧
  p.lb (u^2*s.c^8) (n+(2-n)%8) ∧
  p.lb (u^3*s.d^8) (n+(3-n)%8) ∧
  p.lb (u^4*s.e^8) (n+(4-n)%8) ∧
  p.lb (u^5*s.h^8) (n+(5-n)%8) ∧
  p.lb (u^6*s.i^8) (n+(6-n)%8) ∧
  p.lb (u^7*s.j^8) (n+(7-n)%8):=by
 obtain⟨o,q,r,t,v,w,x,y⟩:=p.uqY s u m (Or.inl l) n z
 simp only[l,mul_one] at o q r t v w x y
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·apply aeh p o
  omega
 ·have k:=aeh p (b:=n-1+(1-n)%8) q (by omega)
  have f:=p.alg m 1
  rw[l,pow_one] at f
  exact(f.mul k).weaken (by omega)
 ·have k:=aeh p (b:=n-2+(2-n)%8) r (by omega)
  have f:=p.alg m 2
  rw[l] at f
  exact(f.mul k).weaken (by omega)
 ·have k:=aeh p (b:=n-3+(3-n)%8) t (by omega)
  have f:=p.alg m 3
  rw[l] at f
  exact(f.mul k).weaken (by omega)
 ·have k:=aeh p (b:=n-4+(4-n)%8) v (by omega)
  have f:=p.alg m 4
  rw[l] at f
  exact(f.mul k).weaken (by omega)
 ·have k:=aeh p (b:=n-5+(5-n)%8) w (by omega)
  have f:=p.alg m 5
  rw[l] at f
  exact(f.mul k).weaken (by omega)
 ·have k:=aeh p (b:=n-6+(6-n)%8) x (by omega)
  have f:=p.alg m 6
  rw[l] at f
  exact(f.mul k).weaken (by omega)
 ·have k:=aeh p (b:=n-7+(7-n)%8) y (by omega)
  have f:=p.alg m 7
  rw[l] at f
  exact(f.mul k).weaken (by omega)
end
end
end
section
set_option maxHeartbeats 1500000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
variable (p:ael F) (s:agc F) (u:F)
lemma lWM (n:u≠0) (I:p.ord u=1) (ν:ℤ)
  (h:p.lb (g s u+u) (1+ν)) (v:1≤ν):
  (2≤ν->p.lb (raw s u) 7)/\(3≤ν->p.lb (raw s u) 12/\p.lb (alt s u) 8):=by
 rw[← a9d] at h
 obtain⟨a,b,c,d,e,_,i,j⟩:=p.uqY (aop s) u n (Or.inl I) (1+ν) h
 simp only[aop] at a b c d e i j
 have x:p.lb u 1:=Or.inr I.ge
 have y:=p.alg n 2
 have H:=p.alg n 3
 have k:=p.alg n 4
 have z:=aeh p (b:=8) a (by omega)
 have N:=aeh p (b:=8) b (by omega)
 have r:=aeh p (b:=0) c (by omega)
 have A:=aeh p (b:=0) d (by omega)
 have t:=aeh p (b:=0) i (by omega)
 have w:=aeh p (b:=0) j (by omega)
 have C:p.lb (c2 s u) 0:=r.add ((k.mul t).weaken (by omega))
 have D:p.lb (c3 s u) 0:=A.add ((k.mul w).weaken (by omega))
 have G:awm s u+u=s.a^8+u*(s.b+1)^8 +u^2*s.c^8+u^3*s.d^8:=by
  unfold awm
  rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
  ring
 have f:p.lb (s.a^8+u*(s.b+1)^8) 8:=z.add ((x.mul N).weaken (by omega))
 constructor
 ·intro P
  have l:=aeh p (b:=8) c (by omega)
  have o:p.lb (c2 s u) 4:=(l.weaken (by omega)).add ((k.mul t).weaken (by omega))
  have L:=((f.weaken (m:=3) (by omega)).add ((y.mul l).weaken (by omega))).add
   ((H.mul A).weaken (by omega))
  have M:p.lb (s.a^8+u*s.b^8+u^2*s.c^8+u) 8:=by
   rw[add_right_comm _ (u^2*s.c^8) u,add_assoc _ (u*s.b^8) u,
    show u*s.b^8+u=u*(s.b+1)^8 by
     rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
     ring]
   exact f.add ((y.mul l).weaken (by omega))
  have K:p.lb (awm s u+u) 3:=by rw[G];exact L
  have Q:raw s u=c2 s u*(awm s u+u) +
    u*c3 s u*(s.a^8+u*s.b^8+u^2*s.c^8+u)+u^8*c3 s u*s.j^8:=by
   unfold raw g3 g2 awm c3
   linear_combination CharTwo.two_eq_zero (R:=F)*(u^4*s.d^8*(s.d^8+u^4*s.j^8))
  rw[Q]
  exact(((o.mul K).weaken (by omega)).add (((x.mul D).mul M).weaken (by omega))).add
   ((((p.alg n 8).mul D).mul w).weaken (by omega))
 ·intro P
  have l:=aeh p (b:=8) c (by omega)
  have B:=aeh p (b:=8) d (by omega)
  have O:=aeh p (b:=0) e (by omega)
  have o:p.lb (c2 s u) 4:=(l.weaken (by omega)).add ((k.mul t).weaken (by omega))
  have q:p.lb (c3 s u) 4:=(B.weaken (by omega)).add ((k.mul w).weaken (by omega))
  have L:=(f.add ((y.mul l).weaken (by omega))).add ((H.mul B).weaken (by omega))
  refine⟨?_,?_⟩
  ·unfold raw g2 g3
   rw[G]
   exact((k.mul (q.QB 2 (by decide))).weaken (by omega)).add
    (((o.add ((x.mul q).weaken (by omega))).mul L).weaken (by omega))
  have J:p.lb (c0 s u) 4:=(z.weaken (by omega)).add ((k.mul O).weaken (by omega))
  exact(J.mul o).add ((k.mul (q.QB 2 (by decide))).weaken (by omega))
lemma ftg {A f:F} (b:u≠0) (l:p.ord u=1) (e:g s u≠0)
  (w:A≠0) (m:p.ord A=0) (o:f≠0) (q:f+1≠0)
  (t:g s u=u/f) (c:p.ord f=0):
  (akQ s u A≠0 →
    (2≤ p.ord (f+1)->1≤ p.ord (akQ s u A))/\(3≤ p.ord (f+1)->6≤ p.ord (akQ s u A))) ∧
  (arl s u A≠0->3≤ p.ord (f+1)->4≤ p.ord (arl s u A)):=by
 have r:p.ord (g s u)=1:=by rw[t,p.div b o,l,c];omega
 have lb:p.lb (g s u+u) (1+p.ord (f+1)):=by
  right
  rw[show g s u +u=u*(f+1)/f by rw[t];field_simp;ring,
   p.div (mul_ne_zero b q) o,p.mul b q,l,c]
  omega
 have a:=lWM p s u b l (p.ord (f+1)) lb
 have k {n:ℤ} (h:p.lb (raw s u) n) (j:akQ s u A≠0):n-6≤ p.ord (akQ s u A):=by
  have d:=(((p.alg w 10).mul h).div (mul_ne_zero (pow_ne_zero 4 b) (pow_ne_zero 2 e))).resolve_left j
  rw[p.mul (pow_ne_zero 4 b) (pow_ne_zero 2 e),p.pow b,p.pow e,l,r,m] at d
  unfold akQ
  omega
 refine⟨fun j=> ⟨?_,?_⟩,?_⟩
 ·intro h
  exact k ((a (by omega)).1 h) j
 ·intro h
  exact k ((a (by omega)).2 h).1 j
 ·intro j h
  have v:=((a (by omega)).2 h).2
  have d:=(((p.alg w 6).mul v).div (mul_ne_zero (pow_ne_zero 2 b) (pow_ne_zero 2 e))).resolve_left j
  rw[p.mul (pow_ne_zero 2 b) (pow_ne_zero 2 e),p.pow b,p.pow e,l,r,m] at d
  unfold arl
  omega
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
variable (p:ael F)
private lemma djG {x y:F} {n:ℤ} (a:p.lb (x+y) n) (b:p.lb y n):p.lb x n:=by
 simpa only[add_assoc,CharTwo.add_self_eq_zero,add_zero] using a.add b
omit [CharP F 2] in
private lemma gaG {x y:F} {n:ℤ} (a:p.lb (x^2*y) n)
  (b: ¬ p.lb x (-4)):p.lb y (n+10):=by
 have c:x≠0:=fun h=> b (Or.inl h)
 have e:p.ord x < -4:=lt_of_not_ge (fun h=> b (Or.inr h))
 by_cases z:y=0
 ·exact Or.inl z
 have d:=a.resolve_left (mul_ne_zero (pow_ne_zero 2 c) z)
 rw[p.mul (pow_ne_zero 2 c) z,p.pow c] at d
 right
 omega
def cKJ (x0 x1 x2 x3 x6 x7:F):F:=
 x0*x0*x0+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+x0*x2*x6+x0*x2*x7+x0*x3*x6+x0*x3*x7+x1*x1*x1+x1*x1*x6+x1*x1*x7+x1*x2*x6+x1*x2*x7+x1*x3*x6+x1*x3*x7+x2*x2*x6+x2*x2*x7+x2*x7*x7+x3*x7*x7
def bM6 (x0 x1 x2 x3 x6 x7:F):F:=
 x0*x2+x0*x3+x0*x6+x0*x7+x1*x2+x1*x3+x1*x6+x1*x7+x2*x2+x2*x6+x2*x7+x3*x6+x3*x7+x7*x7
private lemma mii (x0 x1 x2 x3 x4 x5 x6 x7 u:F) (o:p.lb u 1)
  (h0:p.lb x0 0) (h1:p.lb x1 1) (h2:p.lb x2 2) (h3:p.lb x3 (-5))
  (h4:p.lb x4 (-4)) (h5:p.lb x5 (-3)) (h6:p.lb x6 (-2)) (h7:p.lb x7 (-1))
  (g:p.lb x6 0->p.lb x6 2) (f:p.lb x7 0->p.lb x7 1)
  (j: ¬ p.lb ((x1+x3+x5+x7+u)+(x0+x2+x4+x6)) (-4))
  (q:b6k x0 x1 x2 x3 x4 x5 x6 x7 u=0)
  (k:cKJ x0 x1 x2 x3 x6 x7=0):
  p.lb (bM6 x0 x1 x2 x3 x6 x7) (-4):=by
 have U:p.lb (x0+x2+x4+x6) (-4):=
  (((h0.add (h2.weaken (by decide))).weaken (by decide)).add h4).add (h6.weaken (by decide))
 have N: ¬ p.lb (x1+x3+x5+x7+u) (-4):=fun h=> j (h.add U)
 have a: ¬ p.lb x3 (-4):=fun h=> N (((((h1.weaken (by decide)).add h).add
  (h5.weaken (by decide))).add (h7.weaken (by decide))).add (o.weaken (by decide)))
 have w:p.lb (bWi x0 x1 x2 x3 x4 x5 x6 x7) (-10):=by
  exact((((((((((((((((((((((((((h0.mul h0).mul h0).weaken (m:=(-10)) (by decide)).add
   (((h0.mul h0).mul h2).weaken (m:=(-10)) (by decide))).add
   (((h0.mul h0).mul h4).weaken (m:=(-10)) (by decide))).add
   (((h0.mul h0).mul h6).weaken (m:=(-10)) (by decide))).add
   (((h0.mul h1).mul h1).weaken (m:=(-10)) (by decide))).add
   (((h0.mul h3).mul h5).weaken (m:=(-10)) (by decide))).add
   (((h0.mul h3).mul h7).weaken (m:=(-10)) (by decide))).add
   (((h0.mul h5).mul h7).weaken (m:=(-10)) (by decide))).add
   (((h0.mul h6).mul h6).weaken (m:=(-10)) (by decide))).add
   (((h1.mul h1).mul h4).weaken (m:=(-10)) (by decide))).add
   (((h1.mul h2).mul h5).weaken (m:=(-10)) (by decide))).add
   (((h1.mul h2).mul h7).weaken (m:=(-10)) (by decide))).add
   (((h1.mul h3).mul h4).weaken (m:=(-10)) (by decide))).add
   (((h1.mul h3).mul h6).weaken (m:=(-10)) (by decide))).add
   (((h1.mul h4).mul h7).weaken (m:=(-10)) (by decide))).add
   (((h1.mul h5).mul h6).weaken (m:=(-10)) (by decide))).add
   (((h2.mul h2).mul h4).weaken (m:=(-10)) (by decide))).add
   (((h2.mul h2).mul h6).weaken (m:=(-10)) (by decide))).add
   (((h2.mul h5).mul h7).weaken (m:=(-10)) (by decide))).add
   (((h2.mul h6).mul h6).weaken (m:=(-10)) (by decide))).add
   (((h2.mul h7).mul h7).weaken (m:=(-10)) (by decide))).add
   (((h3.mul h4).mul h7).weaken (m:=(-10)) (by decide))).add
   (((h3.mul h5).mul h6).weaken (m:=(-10)) (by decide))).add
   (((h6.mul h7).mul h7).weaken (m:=(-10)) (by decide)))
 have v:p.lb (bxF x0 x1 x2 x3 x4 x5 x6 x7) (-7):=by
  exact(((((((h0.mul h3).weaken (m:=(-7)) (by decide)).add
   ((h0.mul h7).weaken (m:=(-7)) (by decide))).add
   ((h1.mul h2).weaken (m:=(-7)) (by decide))).add
   ((h1.mul h6).weaken (m:=(-7)) (by decide))).add
   ((h2.mul h7).weaken (m:=(-7)) (by decide))).add
   ((h3.mul h6).weaken (m:=(-7)) (by decide)))
 rw[hEt] at q
 have l:p.lb (bM7 x0 x1 x2 x3 x4 x5 x6 x7) (-8):=by
  have d:=djG p (n:=-18) (Or.inl q)
   (((U.QB 2 (by decide)).mul (w.add ((o.mul v).weaken (by decide)))).weaken (by decide))
  exact(gaG p d N).weaken (by decide)
 have e:p.lb (x0+x6) 2:=by
  rw[show bM7 x0 x1 x2 x3 x4 x5 x6 x7=x3^2*(x0+x6)+(x0*x0*x0+x0*x0*x4+x0*x1*x1+x0*x2*x4+x0*x2*x6+x0*x4*x6+x1*x1*x2+x1*x1*x4+x1*x1*x6+x2*x2*x2+x2*x2*x6+x2*x4*x6+x2*x7*x7+x4*x7*x7) by unfold bM7;ring] at l
  have r:=djG p l ((((((((((((((((h0.mul h0).mul h0).weaken (m:=(-8)) (by decide)).add
   (((h0.mul h0).mul h4).weaken (m:=(-8)) (by decide))).add
   (((h0.mul h1).mul h1).weaken (m:=(-8)) (by decide))).add
   (((h0.mul h2).mul h4).weaken (m:=(-8)) (by decide))).add
   (((h0.mul h2).mul h6).weaken (m:=(-8)) (by decide))).add
   (((h0.mul h4).mul h6).weaken (m:=(-8)) (by decide))).add
   (((h1.mul h1).mul h2).weaken (m:=(-8)) (by decide))).add
   (((h1.mul h1).mul h4).weaken (m:=(-8)) (by decide))).add
   (((h1.mul h1).mul h6).weaken (m:=(-8)) (by decide))).add
   (((h2.mul h2).mul h2).weaken (m:=(-8)) (by decide))).add
   (((h2.mul h2).mul h6).weaken (m:=(-8)) (by decide))).add
   (((h2.mul h4).mul h6).weaken (m:=(-8)) (by decide))).add
   (((h2.mul h7).mul h7).weaken (m:=(-8)) (by decide))).add
   (((h4.mul h7).mul h7).weaken (m:=(-8)) (by decide)))
  exact(gaG p r a).weaken (by decide)
 have h6:p.lb x6 2:=by
  rw[add_comm] at e
  exact g (djG p (e.weaken (by decide)) h0)
 have h0:=djG p e h6
 have h7:p.lb x7 1:=by
  rw[show cKJ x0 x1 x2 x3 x6 x7=x3*x7^2+(x0*x0*x0+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+x0*x2*x6+x0*x2*x7+x0*x3*x6+x0*x3*x7+x1*x1*x1+x1*x1*x6+x1*x1*x7+x1*x2*x6+x1*x2*x7+x1*x3*x6+x1*x3*x7+x2*x2*x6+x2*x2*x7+x2*x7*x7) by unfold cKJ;ring] at k
  have d:=djG p (n:=-5) (Or.inl k) (((((((((((((((((((((h0.mul h0).mul h0).weaken (m:=(-5)) (by decide)).add
   (((h0.mul h0).mul h1).weaken (m:=(-5)) (by decide))).add
   (((h0.mul h0).mul h2).weaken (m:=(-5)) (by decide))).add
   (((h0.mul h0).mul h3).weaken (m:=(-5)) (by decide))).add
   (((h0.mul h1).mul h1).weaken (m:=(-5)) (by decide))).add
   (((h0.mul h2).mul h6).weaken (m:=(-5)) (by decide))).add
   (((h0.mul h2).mul h7).weaken (m:=(-5)) (by decide))).add
   (((h0.mul h3).mul h6).weaken (m:=(-5)) (by decide))).add
   (((h0.mul h3).mul h7).weaken (m:=(-5)) (by decide))).add
   (((h1.mul h1).mul h1).weaken (m:=(-5)) (by decide))).add
   (((h1.mul h1).mul h6).weaken (m:=(-5)) (by decide))).add
   (((h1.mul h1).mul h7).weaken (m:=(-5)) (by decide))).add
   (((h1.mul h2).mul h6).weaken (m:=(-5)) (by decide))).add
   (((h1.mul h2).mul h7).weaken (m:=(-5)) (by decide))).add
   (((h1.mul h3).mul h6).weaken (m:=(-5)) (by decide))).add
   (((h1.mul h3).mul h7).weaken (m:=(-5)) (by decide))).add
   (((h2.mul h2).mul h6).weaken (m:=(-5)) (by decide))).add
   (((h2.mul h2).mul h7).weaken (m:=(-5)) (by decide))).add
   (((h2.mul h7).mul h7).weaken (m:=(-5)) (by decide)))
  apply f
  by_cases c:x7=0
  ·exact Or.inl c
  have b:x3≠0:=fun h=> a (Or.inl h)
  have s:p.ord x3 < -4:=lt_of_not_ge (fun h=> a (Or.inr h))
  have t:=d.resolve_left (mul_ne_zero b (pow_ne_zero 2 c))
  rw[p.mul b (pow_ne_zero 2 c),p.pow c] at t
  right
  omega
 exact(((((((((((((((h0.mul h2).weaken (m:=(-4)) (by decide)).add
   ((h0.mul h3).weaken (m:=(-4)) (by decide))).add
   ((h0.mul h6).weaken (m:=(-4)) (by decide))).add
   ((h0.mul h7).weaken (m:=(-4)) (by decide))).add
   ((h1.mul h2).weaken (m:=(-4)) (by decide))).add
   ((h1.mul h3).weaken (m:=(-4)) (by decide))).add
   ((h1.mul h6).weaken (m:=(-4)) (by decide))).add
   ((h1.mul h7).weaken (m:=(-4)) (by decide))).add
   ((h2.mul h2).weaken (m:=(-4)) (by decide))).add
   ((h2.mul h6).weaken (m:=(-4)) (by decide))).add
   ((h2.mul h7).weaken (m:=(-4)) (by decide))).add
   ((h3.mul h6).weaken (m:=(-4)) (by decide))).add
   ((h3.mul h7).weaken (m:=(-4)) (by decide))).add
   ((h7.mul h7).weaken (m:=(-4)) (by decide)))
private lemma i1Z (x0 x1 x2 x3 x6 x7:F):
  (x2+x3+x6+x7)*(x0+x1+x2+x3)*(x2+x3)+(x2+x3+x6+x7)*(x1+x3)^2+
   (x3+x7)^2*(x2+x3)+(x0+x1+x2+x3)^3=cKJ x0 x1 x2 x3 x6 x7:=by
 unfold cKJ
 linear_combination CharTwo.two_eq_zero (R:=F)*(2*x1*x1*x2+2*x1*x1*x3+2*x1*x2*x2+5*x1*x2*x3+3*x1*x3*x3+x1*x3*x6+x1*x3*x7+x2*x2*x2+3*x2*x2*x3+4*x2*x3*x3+x2*x3*x6+2*x2*x3*x7+2*x3*x3*x3+x3*x3*x6+2*x3*x3*x7+2*x0*x2*x2+4*x0*x2*x3+2*x0*x3*x3+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+3*x0*x1*x2+3*x0*x1*x3)
private lemma i2Q (x0 x1 x2 x3 x6 x7:F):
  (x2+x3+x6+x7)*(x0+x1+x2+x3)+(x3+x7)^2=bM6 x0 x1 x2 x3 x6 x7:=by
 unfold bM6
 linear_combination CharTwo.two_eq_zero (R:=F)*(x2*x3+x3*x3+x3*x7)
variable (s:agc F) (u:F)
private lemma lrd (e:u≠0):
  cKJ (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8) =
   u^12*aRC s u ∧
  bM6 (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8) =
   u^2*raw s u:=by
 constructor
 ·rw[← i1Z]
  unfold aRC y4 y5 y6 uoV g g1 g2 g3 c0 c1 c2 c3
  simp only[zero_pow (by decide:8≠0),mul_zero,add_zero]
  field_simp
  ring
 ·rw[← i2Q]
  unfold raw g2 g3 c2 c3 awm
  rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
  ring
lemma jUt {A f:F} (k:u≠0) (o:p.ord u=1) (q:g s u≠0)
  (K:A≠0) (C:p.ord A=0) (G:f≠0)
  (J:g s u=u/f) (n:p.ord f=6)
  (N:aRC s u=0) (L:bQH s u=0)
  (P:akQ s u A≠0):0≤p.ord (akQ s u A):=by
 have y:p.ord (g s u)= -5:=by rw[J,p.div k G,o,n];omega
 have x:p.lb u 1:=Or.inr o.ge
 have Q:p.lb (g (aop s) u) (-5):=by
  rw[a9d]
  have I:p.lb (g s u) (-5):=Or.inr y.ge
  exact I.add (x.weaken (by decide))
 obtain⟨a,b,c,d,e,t,i,j⟩:=p.uqY (aop s) u k (Or.inl o) (-5) Q
 simp only[aop] at a b c d e t i j
 have v:p.lb (u^6*s.i^8) 0->p.lb (u^6*s.i^8) 2:=by
  intro l
  by_cases m:s.i=0
  ·left;simp[m]
  right
  have d:=l.resolve_left (mul_ne_zero (pow_ne_zero 6 k) (pow_ne_zero 8 m))
  rw[p.mul (pow_ne_zero 6 k) (pow_ne_zero 8 m),p.pow k,p.pow m] at d ⊢
  omega
 have r:p.lb (u^7*s.j^8) 0->p.lb (u^7*s.j^8) 1:=by
  intro l
  by_cases m:s.j=0
  ·left;simp[m]
  right
  have d:=l.resolve_left (mul_ne_zero (pow_ne_zero 7 k) (pow_ne_zero 8 m))
  rw[p.mul (pow_ne_zero 7 k) (pow_ne_zero 8 m),p.pow k,p.pow m] at d ⊢
  omega
 have w: ¬ p.lb ((u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
   (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)) (-4):=by
  have O:(u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
    (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)=g s u:=by
   unfold g c0 c1 c2 c3
   rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
   linear_combination u*CharTwo.two_eq_zero (R:=F)
  rw[O];intro h;have:=h.resolve_left q;omega
 obtain⟨H,M⟩:=lrd s u k
 rw[N,mul_zero] at H
 have B:=mii p _ _ _ _ _ _ _ _ u x (aeh p (b:=0) a (by omega))
  ((x.mul (aeh p (b:=0) b (by omega))).weaken (by decide))
  (((p.alg k 2).mul (aeh p (b:=0) c (by omega))).weaken (by omega))
  (((p.alg k 3).mul d).weaken (by omega))
  (((p.alg k 4).mul (aeh p (b:=-8) e (by omega))).weaken (by omega))
  (((p.alg k 5).mul (aeh p (b:=-8) t (by omega))).weaken (by omega))
  (((p.alg k 6).mul (aeh p (b:=-8) i (by omega))).weaken (by omega))
  (((p.alg k 7).mul (aeh p (b:=-8) j (by omega))).weaken (by omega))
  v r w L H
 rw[M] at B
 have z:=B.div (pow_ne_zero 2 k)
 rw[mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero 2 k),p.pow k,o] at z
 have D:=(((p.alg K 10).mul z).div (mul_ne_zero (pow_ne_zero 4 k) (pow_ne_zero 2 q))).resolve_left P
 rw[p.mul (pow_ne_zero 4 k) (pow_ne_zero 2 q),p.pow k,p.pow q,o,y,C] at D
 unfold akQ
 omega
end
end
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
variable (p:ael F)
private lemma fvo {x y:F} {n:ℤ} (a:p.lb (x+y) n) (b:p.lb y n):p.lb x n:=by
 simpa only[add_assoc,CharTwo.add_self_eq_zero,add_zero] using a.add b
omit [CharP F 2] in
private lemma eCr {x y:F} {n:ℤ} (a:p.lb (x*y) n)
  (b: ¬ p.lb x (-1)):p.lb y (n+2):=by
 have c:x≠0:=fun h=> b (Or.inl h)
 have e:p.ord x < -1:=lt_of_not_ge (fun h=> b (Or.inr h))
 by_cases z:y=0
 ·exact Or.inl z
 have d:=a.resolve_left (mul_ne_zero c z)
 rw[p.mul c z] at d
 right
 omega
private lemma mij (x0 x1 x2 x3 x4 x5 x6 x7 u:F) (j:p.lb u 1)
  (h0:p.lb x0 0) (h1:p.lb x1 1) (h2:p.lb x2 2) (h3:p.lb x3 3)
  (h4:p.lb x4 4) (h5:p.lb x5 5) (h6:p.lb x6 (-2)) (h7:p.lb x7 (-1))
  (g: ¬ p.lb ((x1+x3+x5+x7+u)+(x0+x2+x4+x6)) (-1))
  (l:b6k x0 x1 x2 x3 x4 x5 x6 x7 u=0):
  p.lb (bM6 x0 x1 x2 x3 x6 x7) (-1):=by
 have c:p.lb (x1+x3+x5+x7+u) (-1):=
  ((((h1.weaken (by decide)).add (h3.weaken (by decide))).add
   (h5.weaken (by decide))).add h7).add (j.weaken (by decide))
 have a: ¬ p.lb (x0+x2+x4+x6) (-1):=fun h=> g (c.add h)
 have e: ¬ p.lb x6 (-1):=fun h=> a ((((h0.weaken (by decide)).add
  (h2.weaken (by decide))).add (h4.weaken (by decide))).add h)
 have q:p.lb (bM7 x0 x1 x2 x3 x4 x5 x6 x7) 0:=
  ((((((((((((((((((h0.mul h0).mul h0).weaken (m:=(0)) (by decide)).add
   (((h0.mul h0).mul h4).weaken (m:=(0)) (by decide))).add
   (((h0.mul h1).mul h1).weaken (m:=(0)) (by decide))).add
   (((h0.mul h2).mul h4).weaken (m:=(0)) (by decide))).add
   (((h0.mul h2).mul h6).weaken (m:=(0)) (by decide))).add
   (((h0.mul h3).mul h3).weaken (m:=(0)) (by decide))).add
   (((h0.mul h4).mul h6).weaken (m:=(0)) (by decide))).add
   (((h1.mul h1).mul h2).weaken (m:=(0)) (by decide))).add
   (((h1.mul h1).mul h4).weaken (m:=(0)) (by decide))).add
   (((h1.mul h1).mul h6).weaken (m:=(0)) (by decide))).add
   (((h2.mul h2).mul h2).weaken (m:=(0)) (by decide))).add
   (((h2.mul h2).mul h6).weaken (m:=(0)) (by decide))).add
   (((h2.mul h4).mul h6).weaken (m:=(0)) (by decide))).add
   (((h2.mul h7).mul h7).weaken (m:=(0)) (by decide))).add
   (((h3.mul h3).mul h6).weaken (m:=(0)) (by decide))).add
   (((h4.mul h7).mul h7).weaken (m:=(0)) (by decide)))
 have o:p.lb (bxF x0 x1 x2 x3 x4 x5 x6 x7) (-1):=
  (((((((h0.mul h3).weaken (m:=(-1)) (by decide)).add
   ((h0.mul h7).weaken (m:=(-1)) (by decide))).add
   ((h1.mul h2).weaken (m:=(-1)) (by decide))).add
   ((h1.mul h6).weaken (m:=(-1)) (by decide))).add
   ((h2.mul h7).weaken (m:=(-1)) (by decide))).add
   ((h3.mul h6).weaken (m:=(-1)) (by decide)))
 rw[hEt,add_comm,pow_two (x0+x2+x4+x6),mul_assoc (x0+x2+x4+x6)] at l
 have d:=fvo p (n:=-2) (Or.inl l)
  (((c.QB 2 (by decide)).mul q).weaken (by decide))
 have r:=eCr p (eCr p d a) a
 have k:p.lb (bWi x0 x1 x2 x3 x4 x5 x6 x7) 0:=
  fvo p (r.weaken (by decide)) ((j.mul o).weaken (by decide))
 rw[show bWi x0 x1 x2 x3 x4 x5 x6 x7 =
   x6*(x0*x6+x7*x7)+(x0*x0*x0+x0*x0*x2+x0*x0*x4+x0*x0*x6+x0*x1*x1+x0*x3*x5+x0*x3*x7+x0*x5*x7+x1*x1*x4+x1*x2*x5+x1*x2*x7+x1*x3*x4+x1*x3*x6+x1*x4*x7+x1*x5*x6+x2*x2*x4+x2*x2*x6+x2*x5*x7+x2*x6*x6+x2*x7*x7+x3*x4*x7+x3*x5*x6) by unfold bWi;ring] at k
 have f:=fvo p (n:=-2) (k.weaken (by decide)) ((((((((((((((((((((((((h0.mul h0).mul h0).weaken (m:=(-2)) (by decide)).add
   (((h0.mul h0).mul h2).weaken (m:=(-2)) (by decide))).add
   (((h0.mul h0).mul h4).weaken (m:=(-2)) (by decide))).add
   (((h0.mul h0).mul h6).weaken (m:=(-2)) (by decide))).add
   (((h0.mul h1).mul h1).weaken (m:=(-2)) (by decide))).add
   (((h0.mul h3).mul h5).weaken (m:=(-2)) (by decide))).add
   (((h0.mul h3).mul h7).weaken (m:=(-2)) (by decide))).add
   (((h0.mul h5).mul h7).weaken (m:=(-2)) (by decide))).add
   (((h1.mul h1).mul h4).weaken (m:=(-2)) (by decide))).add
   (((h1.mul h2).mul h5).weaken (m:=(-2)) (by decide))).add
   (((h1.mul h2).mul h7).weaken (m:=(-2)) (by decide))).add
   (((h1.mul h3).mul h4).weaken (m:=(-2)) (by decide))).add
   (((h1.mul h3).mul h6).weaken (m:=(-2)) (by decide))).add
   (((h1.mul h4).mul h7).weaken (m:=(-2)) (by decide))).add
   (((h1.mul h5).mul h6).weaken (m:=(-2)) (by decide))).add
   (((h2.mul h2).mul h4).weaken (m:=(-2)) (by decide))).add
   (((h2.mul h2).mul h6).weaken (m:=(-2)) (by decide))).add
   (((h2.mul h5).mul h7).weaken (m:=(-2)) (by decide))).add
   (((h2.mul h6).mul h6).weaken (m:=(-2)) (by decide))).add
   (((h2.mul h7).mul h7).weaken (m:=(-2)) (by decide))).add
   (((h3.mul h4).mul h7).weaken (m:=(-2)) (by decide))).add
   (((h3.mul h5).mul h6).weaken (m:=(-2)) (by decide)))
 have b:p.lb (x0*x6+x7*x7) 0:=eCr p f e
 rw[show bM6 x0 x1 x2 x3 x6 x7 =
   (x0*x6+x7*x7)+(x0*x2+x0*x3+x0*x7+x1*x2+x1*x3+x1*x6+x1*x7+x2*x2+x2*x6+x2*x7+x3*x6+x3*x7) by unfold bM6;ring]
 exact(b.weaken (by decide)).add (((((((((((((h0.mul h2).weaken (m:=(-1)) (by decide)).add
   ((h0.mul h3).weaken (m:=(-1)) (by decide))).add
   ((h0.mul h7).weaken (m:=(-1)) (by decide))).add
   ((h1.mul h2).weaken (m:=(-1)) (by decide))).add
   ((h1.mul h3).weaken (m:=(-1)) (by decide))).add
   ((h1.mul h6).weaken (m:=(-1)) (by decide))).add
   ((h1.mul h7).weaken (m:=(-1)) (by decide))).add
   ((h2.mul h2).weaken (m:=(-1)) (by decide))).add
   ((h2.mul h6).weaken (m:=(-1)) (by decide))).add
   ((h2.mul h7).weaken (m:=(-1)) (by decide))).add
   ((h3.mul h6).weaken (m:=(-1)) (by decide))).add
   ((h3.mul h7).weaken (m:=(-1)) (by decide)))
private lemma i2R (x0 x1 x2 x3 x6 x7:F):
  (x2+x3+x6+x7)*(x0+x1+x2+x3)+(x3+x7)^2=bM6 x0 x1 x2 x3 x6 x7:=by
 unfold bM6
 linear_combination CharTwo.two_eq_zero (R:=F)*(x2*x3+x3*x3+x3*x7)
variable (s:agc F) (u:F)
private lemma lre:
  bM6 (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8) =
   u^2*raw s u:=by
 rw[← i2R]
 unfold raw g2 g3 c2 c3 awm
 rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
 ring
lemma mLP {A f:F} (k:u≠0) (m:p.ord u=1) (n:g s u≠0)
  (D:A≠0) (x:p.ord A=0) (z:f≠0)
  (C:g s u=u/f) (l:p.ord f=3)
  (G:bQH s u=0)
  (I:akQ s u A≠0): -3≤p.ord (akQ s u A):=by
 have r:p.ord (g s u)= -2:=by rw[C,p.div k z,m,l];omega
 have q:p.lb u 1:=Or.inr m.ge
 have J:p.lb (g (aop s) u) (-2):=by
  rw[a9d]
  have B:p.lb (g s u) (-2):=Or.inr r.ge
  exact B.add (q.weaken (by decide))
 obtain⟨a,b,c,d,e,t,i,j⟩:=p.uqY (aop s) u k (Or.inl m) (-2) J
 simp only[aop] at a b c d e t i j
 have o: ¬ p.lb ((u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
   (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)) (-1):=by
  have H:(u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
    (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)=g s u:=by
   unfold g c0 c1 c2 c3
   rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
   linear_combination u*CharTwo.two_eq_zero (R:=F)
  rw[H];intro h;have:=h.resolve_left n;omega
 have w:=mij p _ _ _ _ _ _ _ _ u q (aeh p (b:=0) a (by omega))
  ((q.mul (aeh p (b:=0) b (by omega))).weaken (by decide))
  (((p.alg k 2).mul (aeh p (b:=0) c (by omega))).weaken (by omega))
  (((p.alg k 3).mul (aeh p (b:=0) d (by omega))).weaken (by omega))
  (((p.alg k 4).mul (aeh p (b:=0) e (by omega))).weaken (by omega))
  (((p.alg k 5).mul (aeh p (b:=0) t (by omega))).weaken (by omega))
  (((p.alg k 6).mul (aeh p (b:=-8) i (by omega))).weaken (by omega))
  (((p.alg k 7).mul (aeh p (b:=-8) j (by omega))).weaken (by omega))
  o G
 rw[lre] at w
 have v:=w.div (pow_ne_zero 2 k)
 rw[mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero 2 k),p.pow k,m] at v
 have y:=(((p.alg D 10).mul v).div (mul_ne_zero (pow_ne_zero 4 k) (pow_ne_zero 2 n))).resolve_left I
 rw[p.mul (pow_ne_zero 4 k) (pow_ne_zero 2 n),p.pow k,p.pow n,m,r,x] at y
 unfold akQ
 omega
end
end
end ProximityPrize.SubmissionBinaryLower.Gj.KO
end
section
namespace ProximityPrize.SubmissionBinaryLower.Gj
open Polynomial ubQ KO
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
def KO.dhr (J e:F[X]) (f:E):Prop:=
 ∃ s:agc E,g s (φ J/φ e)=(φ J/φ e)/f ∧
  aIQ s (φ J/φ e) (φ ((J*e).derivative))=0 ∧
  eB5 s (φ J/φ e) (φ ((J*e).derivative))=0
def KO.uny (k:KO) (m b ν T:ℤ):Prop:=
 upE k m b ν T ∧
 (k=.psi->m=1->(b=6->0≤ T)/\(b=3 → -3≤ T)) ∧
 (k=.psi->m=1->b=0->(2≤ν->1≤ T)/\(3≤ν->6≤ T)) ∧
 (k=.aux->m=1->b=0->3≤ν->7≤ T)
lemma KO.uny.forget {k:KO} {m b ν T:ℤ}
  (h:uny k m b ν T):uny k m b 0 T:=
 ⟨upE.forget h.1,h.2.1,fun _ _ _=> by omega,fun _ _ _=> by omega⟩
end ProximityPrize.SubmissionBinaryLower.Gj
end
end UnitGroupOfJPNative45

section UnitPDCNative47
namespace ProximityPrize.SubmissionBinaryLower.Gj.KO
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
def aIK (n o r a b c q:ℤ):Prop:=
 let j:=n+(0-n)%8
 let k:=n+(1-n)%8
 let d:=n+(2-n)%8
 let e:=n+(3-n)%8
 let g:=n+(4-n)%8
 let l:=n+(5-n)%8
 let f:=n+(6-n)%8
 let h:=n+(7-n)%8
 o≤ k/\o≤ e/\o≤ l/\o≤ h/\o≤1 ∧
 r≤ j/\r≤ d/\r≤ g/\r≤ f ∧
 a≤2*o+g/\a≤2*r+f/\b≤2*o+e/\b≤2*r+l/\b≤2*r+1 ∧
 c≤2*o+d/\c≤2*r+g ∧
 q≤ f+j+3*a/\q≤2*h+3*a/\q≤ f+e+3*b/\q≤ h+d+3*b ∧
 q≤ k+e+3*c/\q≤2*d+3*c
lemma l2i (p:ael F) (L x0 x1 x2 x3 x4 x5 x6 x7 u:F) (z:biI x0 x1 x2 x3 x6 x7=0)
  (k:cxG x0 x1 x2 x3 x6 x7=0)
  {n o r a b c q h:ℤ} (pay:aIK n o r a b c q)
  (e:p.lb L h) (j:p.lb u 1)
  (h0:p.lb x0 (n+(0-n)%8))
  (h1:p.lb x1 (n+(1-n)%8))
  (h2:p.lb x2 (n+(2-n)%8))
  (h3:p.lb x3 (n+(3-n)%8))
  (h4:p.lb x4 (n+(4-n)%8))
  (h5:p.lb x5 (n+(5-n)%8))
  (h6:p.lb x6 (n+(6-n)%8))
  (h7:p.lb x7 (n+(7-n)%8)):
  p.lb (L*((b6k x0 x1 x2 x3 x4 x5 x6 x7 u)^3/((x2+x3+x6+x7)*(x0+x1+x2+x3)+(x3+x7)^2)^2)) (h+q):=by
 obtain⟨_,_,x,f,g⟩:=eeq x0 x1 x2 x3 x6 x7 z k
 have d:=mmM x0 x1 x2 x3 x4 x5 x6 x7 u z k
 dsimp only at d
 have X:(x2+x3+x6+x7)*x3+(x3+x7)*(x2+x3)=x6*x3+x7*x2:=by
  linear_combination CharTwo.two_eq_zero (R:=F)*(x2*x3+x3^2+x3*x7)
 have Y:(x1+x3)*x3+(x2+x3)^2=x1*x3+x2^2:=by
  linear_combination CharTwo.two_eq_zero (R:=F)*(x3^2+x2*x3)
 rw[X] at f
 rw[Y] at g
 obtain⟨y,D,G,H,I,J,K,M,N,l,s,t,O,Q,v,w,S,T,U,V,W,i⟩:=pay
 have P:=(((((h1.weaken y).add (h3.weaken D)).add (h5.weaken G)).add
  (h7.weaken H)).add (j.weaken I)).QB 2 (by decide)
 have R:=((((h0.weaken J).add (h2.weaken K)).add (h4.weaken M)).add
  (h6.weaken N)).QB 2 (by decide)
 have A:=((P.mul h4).weaken l).add ((R.mul h6).weaken s)
 have B:=((P.mul h3).weaken t).add ((R.mul ((h5.weaken
   (m:=b-2*r) (by omega)).add (j.weaken (by omega)))).weaken (by omega:b≤_))
 have C:=((P.mul h2).weaken v).add ((R.mul h4).weaken w)
 rw[d]
 refine hT3 p _ _ _ _ _ _ _ _ _ _ _ _ x f g ?_ ?_ ?_
 ·have m:=((h6.mul h0).weaken (m:=q-3*a) (by omega)).add
   ((h7.QB 2 (by decide)).weaken (by omega))
  exact e.mul ((m.mul (A.QB 3 (by decide))).weaken (by omega))
 ·have m:=((h6.mul h3).weaken (m:=q-3*b) (by omega)).add
   ((h7.mul h2).weaken (by omega))
  exact e.mul ((m.mul (B.QB 3 (by decide))).weaken (by omega))
 ·have m:=((h1.mul h3).weaken (m:=q-3*c) (by omega)).add
   ((h2.QB 2 (by decide)).weaken (by omega))
  exact e.mul ((m.mul (C.QB 3 (by decide))).weaken (by omega))
def hEp (b ν T:ℤ):Prop:=
 (-15+11*min 0 b≤T)/\(b=0 → -10≤ T)/\(b=1 → -3≤ T)/\(b=2->0≤ T) ∧
 (b=3 → -13≤ T)/\(b=4 → -2≤ T)/\(b=5 → -3≤ T)/\(b=6 → -12≤ T)/\(b=7 → -9≤ T) ∧
 (b=0->(1≤ν → -10≤T)/\(2≤ν → -2≤T)/\(3≤ν->6≤T)/\(4≤ν->30≤T))
lemma mny (s:agc F) (u A:F) (p:ael F) (m:u≠0) (t:p.ord u=1) (w:g s u≠0)
  (x:A≠0) (N:p.ord A=0) (P:bdV s u A≠0)
  (Q: ∀ z:F,z^2≠u) (zero:aRC s u=0) {f:F}
  (y:f≠0) (B:f+1≠0) (M:g s u=u/f):
  hEp (p.ord f) (p.ord (f+1)) (p.ord (bdV s u A)):=by
 have U:p.ord (g s u)=1-p.ord f:=by rw[M,p.div m y,t]
 obtain⟨z,T⟩:=fwY s u m Q zero
 have e {n o r a b c q:ℤ} (lb:p.lb (g s u+u) n) (MS:aIK n o r a b c q):
   -15-11*p.ord (g s u)+q≤p.ord (bdV s u A):=by
  rw[← a9d] at lb
  obtain⟨C,D,G,H,I,J,K,L⟩:=l2g p (aop s) u m t lb
  simp only[aop] at C D G H I J K L
  have S:p.lb (u8j s u A) (-15-11*p.ord (g s u)):=by
   right
   unfold u8j
   rw[p.div (pow_ne_zero 24 x) (mul_ne_zero (pow_ne_zero 15 m) (pow_ne_zero 11 w)),
    p.mul (pow_ne_zero 15 m) (pow_ne_zero 11 w),p.pow x,p.pow m,p.pow w,t,N]
   omega
  exact(l2i p (u8j s u A) _ _ _ _ _ _ _ _ _ z T MS S
   (Or.inr t.ge) C D G H I J K L).resolve_left P
 have k {n:ℤ} (b:p.ord f=0) (v:n≤1+p.ord (f+1)):p.lb (g s u+u) n:=by
  right
  rw[show g s u +u=u*(f+1)/f by rw[M];field_simp;ring,
   p.div (mul_ne_zero m B) y,p.mul m B,t,b]
  omega
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,fun b=> ⟨?_,?_,?_,?_⟩⟩
 ·let d:=min (p.ord (g s u)) 1
  have O:d≤ p.ord (g s u):=min_le_left _ _
  have R:d≤1:=min_le_right _ _
  have j:aIK d d d (3*d) (3*d) (3*d) (11*d):=by
   unfold aIK
   exact⟨by omega,by omega,by omega,by omega,R,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,by omega⟩
  have h:=e (ael.lb.add (Or.inr O) (Or.inr (by omega))) j
  unfold d at h
  omega
 ·intro l
  have j:aIK (1) (1) (2) (6) (5) (4) (16):=by unfold aIK;decide
  have h:=e (ael.lb.add (Or.inr (by omega)) (Or.inr (by omega))) j
  omega
 ·intro l
  have j:aIK (0) (1) (0) (6) (1) (4) (12):=by unfold aIK;decide
  have h:=e (ael.lb.add (Or.inr (by omega)) (Or.inr (by omega))) j
  omega
 ·intro l
  have j:aIK (-1) (-1) (0) (2) (1) (0) (4):=by unfold aIK;decide
  have h:=e (ael.lb.add (Or.inr (by omega)) (Or.inr (by omega))) j
  omega
 ·intro l
  have j:aIK (-2) (-1) (-2) (-6) (-3) (0) (-20):=by unfold aIK;decide
  have h:=e (ael.lb.add (Or.inr (by omega)) (Or.inr (by omega))) j
  omega
 ·intro l
  have j:aIK (-3) (-3) (-2) (-6) (-7) (-4) (-20):=by unfold aIK;decide
  have h:=e (ael.lb.add (Or.inr (by omega)) (Or.inr (by omega))) j
  omega
 ·intro l
  have j:aIK (-4) (-3) (-4) (-10) (-11) (-12) (-32):=by unfold aIK;decide
  have h:=e (ael.lb.add (Or.inr (by omega)) (Or.inr (by omega))) j
  omega
 ·intro l
  have j:aIK (-5) (-5) (-4) (-14) (-15) (-12) (-52):=by unfold aIK;decide
  have h:=e (ael.lb.add (Or.inr (by omega)) (Or.inr (by omega))) j
  omega
 ·intro l
  have j:aIK (-6) (-5) (-6) (-14) (-15) (-16) (-60):=by unfold aIK;decide
  have h:=e (ael.lb.add (Or.inr (by omega)) (Or.inr (by omega))) j
  omega
 ·intro l
  have j:aIK (2) (1) (2) (6) (5) (4) (16):=by unfold aIK;decide
  have h:=e (k b (by omega)) j
  omega
 ·intro l
  have j:aIK (3) (1) (4) (6) (5) (12) (24):=by unfold aIK;decide
  have h:=e (k b (by omega)) j
  omega
 ·intro l
  have j:aIK (4) (1) (4) (6) (9) (12) (32):=by unfold aIK;decide
  have h:=e (k b (by omega)) j
  omega
 ·intro l
  have j:aIK (5) (1) (6) (14) (13) (12) (56):=by unfold aIK;decide
  have h:=e (k b (by omega)) j
  omega
end
end ProximityPrize.SubmissionBinaryLower.Gj.KO
namespace ProximityPrize.SubmissionBinaryLower.Gj
section
set_option maxHeartbeats 1500000
open Polynomial ubQ
noncomputable section
def KO.utW (m z b ν T:ℤ):Prop:=
 (m=0->z=0->(if b≤0 then 11*b else -9*b)≤T) ∧
 (m=0->0< z->2*min 0 b≤T) ∧
 (m=1->KO.hEp b ν T) ∧
 (2≤ m->5*ν-6≤T)
namespace Ra
open KO
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable {d:Om (FractionRing F[X])}
variable (N:Ra (F:=F) d)
include N
lemma lVZ (p:ael E)
  (h: ∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (c: ∀ a:F[X],p.ord (φ a) = -(a.natDegree:ℤ))
  (s:agc E) (J e:F[X]) (j:φ J≠0) (f:φ e≠0)
  (l:g s (φ J/φ e)≠0)
  (n: ∀ z:E,z^2≠φ J/φ e) (zero:aRC s (φ J/φ e)=0)
  (k:φ ((J*e).derivative)≠0) (P:ℤ)
  (m:2*(e.natDegree:ℤ)≤P) (deg:e.natDegree≤J.natDegree)
  (cap: ∀ i:ℕ,((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  p.lb (bdV s u A) (-24*P):=by
 have r:φ (X:F[X])≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr X_ne_zero
 have t:p.ord (φ X) = -1:=by rw[c,natDegree_X];norm_num
 have q (i:ℕ):p.lb (φ e*φ (hasseDeriv i J)+φ J*φ (hasseDeriv i e)) (-P):=by
  right
  rw[← map_mul,← map_mul,← map_add,c]
  exact neg_le_neg (cap i)
 dsimp only
 rw[← N.aCG J e] at k ⊢
 have o:p.ord (φ J/φ e) ≤0:=by rw[p.div j f,c,c];omega
 apply lVU s (φ J/φ e) d (φ J) (φ e) p (N.u9J h) r t
  (mul_div_cancel₀ _ f) (div_ne_zero j f) l n zero k o m (by omega)
 ·exact Or.inr (c e).ge
 ·rw[N.map1,N.map1]
  exact q 1
 ·rw[N.map2,N.map2]
  exact q 2
 ·rw[N.map3,N.map3]
  exact q 3
 ·rw[N.map4,N.map4]
  exact q 4
lemma lO5 (p:ael E)
  (l: ∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (x:F) (k: ∀ a:F[X],p.ord (φ a)=(a.rootMultiplicity x:ℤ))
  (s:agc E) (J e:F[X]) (H:φ J≠0) (w:φ e≠0)
  (t:φ ((J*e).derivative)≠0)
  (du:d.d1 (φ J/φ e)≠0) (Q: ∀ z:E,z^2≠φ J/φ e)
  (I:g s (φ J/φ e)≠0) (T:p.ord (φ J)=1->p.ord (φ e)=0)
  (f:E) (fn:f≠0) (fp:f+1≠0) (hf:g s (φ J/φ e)=φ J/φ e/f)
  (zero:aRC s (φ J/φ e)=0):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  let m:=p.ord (φ J)
  bdV s u A≠0->utW m (p.ord (φ e)) (p.ord f) (p.ord (f+1)) (p.ord (bdV s u A)):=by
 dsimp only
 intro O
 by_cases W:p.ord (φ J)=1
 ·obtain⟨av,us,_⟩:=(N.uye p l x k s J e H w t I).2.2.2.2.2.2 W (T W)
  exact⟨fun h=> by omega,fun h=> by omega,fun _=>
   mny s (φ J/φ e) _ p (div_ne_zero H w) us I t av O Q zero fn fp hf,fun h=> by omega⟩
 classical
 have K:φ (X-C x)≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
 have L:p.ord (φ (X-C x))=1:=by
  rw[k,rootMultiplicity_X_sub_C];simp
 have j (a:F[X]):0≤p.ord (φ a):=by rw[k];exact Int.natCast_nonneg _
 have n:p.lb (φ e) 0:=Or.inr (j _)
 have P:=p.umY d (N.ulb l x) K L (φ J) (Or.inr (j _))
 have o:=p.umY d (N.ulb l x) K L (φ e) n
 have M:p.lb (φ J) 0:=Or.inr (j _)
 have q {x y:E} (hx:p.lb x 0) (hy:p.lb y 0):
   p.lb (φ e*x+φ J*y) 0:=((n.mul hx).weaken (by decide)).add ((M.mul hy).weaken (by decide))
 obtain⟨b,c,r⟩:=p.bmz d n o.1 o.2.1 o.2.2.1 (q P.1 o.1)
  (q P.2.1 o.2.1) (q P.2.2.1 o.2.2.1) (q P.2.2.2 o.2.2.2)
 have az:p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))):=by
  rw[N.aCG]
  exact Or.inr (le_refl _)
 have mt:=p.mul H w
 rw[← map_mul] at mt
 have hd:=(p.aES d (N.ulb l x) K (Or.inl L)
   (φ (J*e)) (p.ord (φ (J*e))) (Or.inr (le_refl _))).1
 rw[N.map1,hasseDeriv_one] at hd
 have wa:=hd.resolve_left t
 have z0:=j e
 have am:p.ord (φ J)-1≤p.ord (φ ((J*e).derivative)):=by omega
 have U:φ J/φ e/g s (φ J/φ e)=f:=by
  rw[hf]
  exact div_div_cancel₀ (div_ne_zero H w)
 rw[←N.aCG] at t am
 have a0:=j ((J*e).derivative)
 rw[←N.aCG] at a0
 rw[←N.aCG] at O ⊢
 let u:=φ J/φ e
 let A:=φ e*d.d1 (φ J)+φ J*d.d1 (φ e)
 have V:=N.ulb l x
 have G:φ e*u=φ J:=mul_div_cancel₀ _ w
 have R:=div_ne_zero H w
 have av:p.lb A 0:=Or.inr a0
 have B:=b.weaken (m:=0) (by decide)
 have S:=c.weaken (m:=0) (by decide)
 have D:=r.weaken (m:=0) (by decide)
 have uo:=p.div H w
 have go:=p.div R I
 rw[U] at go
 refine⟨?_,?_,fun h=> False.elim (W h),?_⟩
 ·intro j0 e0
  have us:p.ord u=0:=by unfold u;omega
  have os:p.ord (g s u)= -p.ord f:=by unfold u;omega
  exact(l8k s u d (φ J) (φ e) p V K L G R du I Q us zero t av B S D n os).resolve_left O
 ·intro j0 ep
  have q:=(lKl s u d (φ J) (φ e) p V K L G R I Q zero t ep rfl
   (by unfold u;omega) av B S D).resolve_left O
  rw[U] at q
  exact q
 ·intro i
  exact(l3z s u d (φ J) (φ e) p V K L G R I Q zero t U fp i z0 rfl uo am B S D).resolve_left O
end Ra
end
end
section
open Polynomial ubQ KO
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
def KO.lfQ (J e:F[X]) (f:E) (H Z Y δ:ℤ):Prop:=
 ∃ v:E,v≠0/\4*H*jO v≤24*(8*Z+Y) ∧
  ∀ x:F,utW (J.rootMultiplicity x:ℤ) (e.rootMultiplicity x:ℤ)
   (ord x f) (ord x (f+1)) (ord x v)
lemma KO.l5p (J e:F[X]) (w:J≠0) (o:e≠0)
  (K:(J*e).derivative≠0)
  (v: ∀ x:F,(J.rootMultiplicity x:ℤ)=1->(e.rootMultiplicity x:ℤ)=0)
  (f:E) (I:f≠0) (O:f+1≠0)
  (H Z Y:ℤ) (Q:0<H) (R:Z=H*(e.natDegree:ℤ)) (U:0≤Y)
  (cap: ∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Z+Y)
  (deg:e.natDegree≤J.natDegree) (m:aS9 J e f) (G: ¬dhr J e f):
  lfQ J e f H Z Y (H*(jO f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))):=by
 obtain⟨d,N⟩:=us7 F
 have h: ∀ P:F[X],P≠0→φ P≠0:=fun P hp=>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have S (a:F[X]):(infinity F).ord (φ a) = -(a.natDegree:ℤ):=
  congrArg Neg.neg (spatialDegree_algebraMap a)
 have l (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ):=
  ord_algebraMap x a
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have q:A≠0:=h _ K
 have L:u≠0:=div_ne_zero (h J w) (h e o)
 obtain⟨M,C⟩:=N.u8P J e (h e o) K
 obtain⟨s,B,b⟩:=m
 have y:u/f=g s u:=B.symm
 have p:g s u≠0:=by rw[← y];exact div_ne_zero L I
 let P:=(8*Z+Y)/(4*H)
 have hp:2*(e.natDegree:ℤ)≤P:=by
  apply(Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[R]
  linarith
 have j (i:ℕ):((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P:=by
  apply(Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[mul_comm]
  exact cap i
 have k:P*(4*H)≤8*Z+Y:=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 by_cases z:eB5 s u A=0
 ·exact False.elim (G ⟨s,y.symm,b,z⟩)
 have c:aRC s u=0:=by
  change aIQ s u A=0 at b
  unfold aIQ at b
  exact(mul_eq_zero.mp ((div_eq_zero_iff.mp b).resolve_right (pow_ne_zero 3 p))).resolve_left (pow_ne_zero 21 q)
 have D:bQH s u≠0:=by
  intro x
  apply z
  unfold eB5
  rw[x,mul_zero,zero_div]
 have r:=lY2 s u A L p q C c D
 refine⟨bdV s u A,r,?_,?_⟩
 ·have T:=N.lVZ (infinity F) ukv S s J e
   (h J w) (h e o) p C c q P hp deg j
  have n: -24*P ≤ -jO (bdV s u A):=T.resolve_left r
  linarith only[mul_le_mul_of_nonneg_left n Q.le,k]
 ·intro x
  rw[←l x J,←l x e]
  exact N.lO5 (finite x) ukv x (l x)
   s J e (h J w) (h e o) q M C p (fun t=> by rw[l];rw[l] at t;exact v x t)
   f I O y.symm c r
end
end ProximityPrize.SubmissionBinaryLower.Gj
end UnitPDCNative47
