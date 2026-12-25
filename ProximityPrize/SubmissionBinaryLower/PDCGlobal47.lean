import ProximityPrize.SubmissionBinaryLower.GroupOfJINative45
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
section
def VP45 (x0 x1 x2 x3 x4 x5 x6 x7 u:F):F:=
 let a:=x0+x1+x2+x3+x4+x5+x6+x7+u
 let a1:=x1+x3+x5+x7+u
 let a2:=x2+x3+x6+x7
 let a3:=x3+x7
 let m:=a2*(x0+x1+x2+x3)+a3^2
 let k:=a2*(x1+x3)+a3*(x0+x1+x2+x3)
 let l:=a3*(x1+x3)+(x0+x1+x2+x3)^2
 m*(a^2*(a+a1+a2+a3)+(a+a1)^3)+k*(a^2*(a+a1+a2)+a*(a+a1)^2)+l*a^2*(a+a1)
def rawP45 (s:Coeff F) (u:F):F:=
 VP45 (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^4*s.e^8)
  (u^5*s.h^8) (u^6*s.i^8) (u^7*s.j^8) u
def jetP45 (s:Coeff F) (u A:F):F:=A^15*rawP45 s u/(u^9*(g s u)^5)
end
section
private theorem cubic_id47 (a b c d e t:F)
  (G:(a*c+b^2)*e+(a*d+b*c)*d+(b*d+c^2)*c=0)
  (T:(a*c+b^2)*t+(a*d+b*c)*e+(b*d+c^2)*d=0):
  (a*c+b^2+(a*d+b*c)+(b*d+c^2))^3=(a*c+b^2)^2*((a+b+e+t)*(c+d+e+t)+(b+t)^2) ∧
  (a*d+b*c)^3=(a*c+b^2)^2*(a*t+b*e) ∧
  (b*d+c^2)^3=(a*c+b^2)^2*(d*t+e^2):=by
 refine ⟨?_,?_,?_⟩
 ·linear_combination (a^2*c+a^2*d+a*b^2+a*b*d+a*c^2+a*c*e+b^3+b^2*d+b^2*e+b*c^2+b*c*d+c^3)*G+(a^2*c+a*b^2+a*b*c+a*c^2+a*c*d+b^3+b^2*c+b^2*d)*T+CharTwo.two_eq_zero (R:=F)*(a^3*c^2*d-a^3*c^2*e-a^3*c^2*t+a^3*c*d^2-a^3*c*d*e+2*a^2*b^2*c*d-2*a^2*b^2*c*e-2*a^2*b^2*c*t+a^2*b^2*d^2-a^2*b^2*d*e+a^2*b*c^3+3*a^2*b*c^2*d-a^2*b*c^2*e-2*a^2*b*c^2*t+3*a^2*b*c*d^2-a^2*b*c*d*e+a^2*b*d^3+a^2*c^4+2*a^2*c^3*d-a^2*c^3*e-a^2*c^3*t+a^2*c^2*d^2-a^2*c^2*d*e-a^2*c^2*d*t-a^2*c^2*e^2-a^2*c^2*e*t-a^2*c^2*t^2-a^2*c*d^2*e+a*b^4*d-a*b^4*e-a*b^4*t+2*a*b^3*c^2+4*a*b^3*c*d-2*a*b^3*c*e-4*a*b^3*c*t+2*a*b^3*d^2-a*b^3*d*e+4*a*b^2*c^3+7*a*b^2*c^2*d-2*a*b^2*c^2*e-2*a*b^2*c^2*t+3*a*b^2*c*d^2-2*a*b^2*c*d*e-2*a*b^2*c*d*t-2*a*b^2*c*e^2-2*a*b^2*c*e*t-2*a*b^2*c*t^2+a*b^2*d^3-a*b^2*d^2*e+3*a*b*c^4+4*a*b*c^3*d-a*b*c^3*e+2*a*b*c^2*d^2-2*a*b*c^2*d*e-a*b*c*d^3+a*c^5+a*c^4*d-a*c^4*e-a*c^3*d^2+b^5*c+b^5*d-b^5*e-2*b^5*t+3*b^4*c^2+2*b^4*c*d-b^4*c*e-b^4*c*t+b^4*d^2-b^4*d*e-b^4*d*t-b^4*e^2-b^4*e*t-b^4*t^2+3*b^3*c^3+4*b^3*c^2*d-b^3*c^2*e-2*b^3*c*d*e+3*b^2*c^4+b^2*c^3*d-b^2*c^3*e+b*c^5)
 ·linear_combination (a^2*d+b^3)*G+(a^2*c+a*b^2)*T+CharTwo.two_eq_zero (R:=F)*(-a^3*c^2*t-a^3*c*d*e-2*a^2*b^2*c*t-a^2*b^2*d*e-a^2*b*c^2*e-a^2*c^3*d-a*b^4*t-2*a*b^3*c*e-a*b^3*d^2+a*b^2*c^2*d-b^5*e-b^4*c*d)
 ·linear_combination (a*c*e+b^2*e+b*c*d+c^3)*G+(a*c*d+b^2*d)*T+CharTwo.two_eq_zero (R:=F)*(-a^2*c^2*d*t-a^2*c^2*e^2-a^2*c*d^2*e-2*a*b^2*c*d*t-2*a*b^2*c*e^2-a*b^2*d^2*e-2*a*b*c^2*d*e-a*b*c*d^3-a*c^4*e-a*c^3*d^2-b^4*d*t-b^4*e^2-2*b^3*c*d*e-b^2*c^3*e)
private theorem split47 {u a b:F} (ns: ∀ z:F,z^2≠u) (h:a^2+u*b^2=0):
  u*b^2=0:=by
 by_cases z:b=0
 ·rw[z,zero_pow (by decide:2≠0),mul_zero]
 exfalso
 apply ns (a/b)
 rw[div_pow]
 apply (div_eq_iff (pow_ne_zero 2 z)).mpr
 linear_combination h-CharTwo.two_eq_zero (R:=F)*(u*b^2)
def oddG47 (x0 x1 x2 x3 x6 x7:F):F:=
 x0^2*x1+x0^2*x3+x0*x2*x7+x0*x3*x6+x1^3+x1^2*x7+x1*x2*x6+x1*x3*x7+x2^2*x7+x3*x7^2
theorem zeroG47 (s:Coeff F) (u:F) (hu:u≠0)
  (ns: ∀ z:F,z^2≠u) (zero:tri45 s u=0):
  Gpoly (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8)=0 ∧
  oddG47 (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8)=0:=by
 have zh:=gpoly_expansion s u hu
 rw[zero,mul_zero] at zh
 refine ⟨zh.symm,?_⟩
 unfold Gpoly at zh
 generalize s.b+1=b at zh ⊢
 let p0:=(s.a)^4*(s.a)^4*(s.a)^4+u^1*(s.a)^4*(s.a)^4*(s.c)^4+u^1*(s.a)^4*(b)^4*(b)^4+u^4*(s.a)^4*(s.c)^4*(s.i)^4+u^5*(s.a)^4*(s.d)^4*(s.j)^4+u^4*(b)^4*(b)^4*(s.i)^4+u^5*(b)^4*(s.c)^4*(s.j)^4+u^5*(b)^4*(s.d)^4*(s.i)^4+u^5*(s.c)^4*(s.c)^4*(s.i)^4+u^8*(s.c)^4*(s.j)^4*(s.j)^4
 let p1:=(s.a)^4*(s.a)^4*(b)^4+u^1*(s.a)^4*(s.a)^4*(s.d)^4+u^4*(s.a)^4*(s.c)^4*(s.j)^4+u^4*(s.a)^4*(s.d)^4*(s.i)^4+u^1*(b)^4*(b)^4*(b)^4+u^4*(b)^4*(b)^4*(s.j)^4+u^4*(b)^4*(s.c)^4*(s.i)^4+u^5*(b)^4*(s.d)^4*(s.j)^4+u^5*(s.c)^4*(s.c)^4*(s.j)^4+u^8*(s.d)^4*(s.j)^4*(s.j)^4
 have h:p0^2+u*p1^2=0:=by
  unfold p0 p1
  simp only[add_pow_char _ _ 2,mul_pow]
  convert zh.symm using 1
  ring
 have q:=split47 ns h
 unfold p1 at q
 simp only[add_pow_char _ _ 2,mul_pow] at q
 unfold oddG47
 convert q using 1
 ring
theorem components47 (x0 x1 x2 x3 x6 x7:F) (g0:Gpoly x0 x1 x2 x3 x6 x7=0)
  (t0:oddG47 x0 x1 x2 x3 x6 x7=0):
  let a:=x2+x3+x6+x7
  let b:=x3+x7
  let c:=x0+x1+x2+x3
  let d:=x1+x3
  let e:=x2+x3
  let m:=a*c+b^2
  let k:=a*d+b*c
  let l:=b*d+c^2
  m*e+k*d+l*c=0∧m*x3+k*e+l*d=0 ∧
  (m+k+l)^3=m^2*(x6*x0+x7^2)∧k^3=m^2*(a*x3+b*e)∧l^3=m^2*(d*x3+e^2):=by
 intro a b c d e m k l
 have g:m*e+k*d+l*c=0:=by
  unfold m k l a b c d e
  unfold Gpoly at g0
  linear_combination g0+CharTwo.two_eq_zero (R:=F)*(x0^2*x1+x0^2*x2+x0^2*x3+x0*x1^2+3*x0*x1*x2+4*x0*x1*x3+x0*x1*x7+2*x0*x2^2+4*x0*x2*x3+3*x0*x3^2+x0*x3*x7+2*x1^2*x2+3*x1^2*x3+x1^2*x7+2*x1*x2^2+6*x1*x2*x3+x1*x2*x7+5*x1*x3^2+x1*x3*x6+3*x1*x3*x7+x2^3+3*x2^2*x3+5*x2*x3^2+x2*x3*x6+3*x2*x3*x7+3*x3^3+x3^2*x6+3*x3^2*x7)
 have z:m*x3+k*e+l*d=0:=by
  unfold m k l a b c d e
  unfold oddG47 at t0
  linear_combination t0+CharTwo.two_eq_zero (R:=F)*(x0*x1^2+x0*x1*x2+2*x0*x1*x3+2*x0*x2*x3+2*x0*x3^2+x0*x3*x7+x1^2*x2+2*x1^2*x3+x1*x2^2+4*x1*x2*x3+x1*x2*x7+4*x1*x3^2+x1*x3*x6+2*x1*x3*x7+2*x2^2*x3+4*x2*x3^2+x2*x3*x6+2*x2*x3*x7+3*x3^3+x3^2*x6+3*x3^2*x7)
 have h6:a+b+e+x3=x6:=by
  unfold a b e
  linear_combination CharTwo.two_eq_zero (R:=F)*(x2+2*x3+x7)
 have h0:c+d+e+x3=x0:=by
  unfold c d e
  linear_combination CharTwo.two_eq_zero (R:=F)*(x1+x2+2*x3)
 have h7:b+x3=x7:=by
  unfold b
  linear_combination CharTwo.two_eq_zero (R:=F)*x3
 have q:=cubic_id47 a b c d e x3 g z
 rw[h6,h0,h7] at q
 exact ⟨g,z,q⟩
end
section
theorem shiftVP47 (x0 x1 x2 x3 x4 x5 x6 x7 u:F) (z:Gpoly x0 x1 x2 x3 x6 x7=0)
  (zt:oddG47 x0 x1 x2 x3 x6 x7=0):
  let a:=x2+x3+x6+x7
  let b:=x3+x7
  let c:=x0+x1+x2+x3
  let d:=x1+x3
  let m:=a*c+b^2
  let k:=a*d+b*c
  let l:=b*d+c^2
  let P:=x1+x3+x5+x7+u
  let R:=x0+x2+x4+x6
  VP45 x0 x1 x2 x3 x4 x5 x6 x7 u =
   (m+k+l)*(P^2*x4+R^2*x6)+k*(P^2*x3+R^2*(x5+u))+l*(P^2*x2+R^2*x4):=by
 intro a b c d m k l P R
 obtain ⟨G,T,_⟩:=components47 x0 x1 x2 x3 x6 x7 z zt
 have gp:m*x0+k*(x0+x7)+l*(x0+x6)=0:=by
  unfold m k l a b c d
  linear_combination G+T+CharTwo.two_eq_zero (R:=F)*(-x0^2*x1+x0^2*x6+x0^2*x7-2*x0*x1^2-2*x0*x1*x2-3*x0*x1*x3+2*x0*x1*x6+x0*x1*x7-x0*x2^2-3*x0*x2*x3+x0*x2*x6-2*x0*x3^2+x0*x3*x6+x0*x3*x7+x0*x7^2-x1^3-3*x1^2*x2-5*x1^2*x3-2*x1^2*x7-3*x1*x2^2-10*x1*x2*x3-2*x1*x2*x7-9*x1*x3^2-x1*x3*x6-5*x1*x3*x7+x1*x6*x7+x1*x7^2-x2^3-5*x2^2*x3-x2^2*x7-9*x2*x3^2-x2*x3*x6-4*x2*x3*x7-6*x3^3-x3^2*x6-5*x3^2*x7+x3*x6*x7)
 have gr:m*x2+k*(x1+x2)+l*(x0+x2)=0:=by
  unfold m k l a b c d
  linear_combination G+T+CharTwo.two_eq_zero (R:=F)*(-x0^2*x1-x0^2*x3-2*x0*x1^2-2*x0*x1*x2-4*x0*x1*x3-3*x0*x2*x3-4*x0*x3^2-x0*x3*x6-2*x0*x3*x7-x1^3-2*x1^2*x2-4*x1^2*x3-x1^2*x7-x1*x2^2-6*x1*x2*x3-8*x1*x3^2-2*x1*x3*x6-5*x1*x3*x7-2*x2^2*x3-6*x2*x3^2-x2*x3*x6-2*x2*x3*x7-6*x3^3-2*x3^2*x6-6*x3^2*x7-x3*x7^2)
 let f:=x0+x1+x2+x3+x4+x5+x6+x7+u
 have fp:f=P+R:=by unfold f P R;ring
 have sum:f+P=R:=by rw[fp,add_comm P R,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have sq:f^2=P^2+R^2:=by rw[fp,add_pow_char _ _ 2]
 have a0:f^2*(R+a+b)+R^3=P^2*(x0+x4)+R^2*(x2+x6):=by
  have e:R+a+b=x0+x4:=by
   unfold R a b
   linear_combination CharTwo.two_eq_zero (R:=F)*(x2+x3+x6+x7)
  have h:x2+x6+R=x0+x4:=by
   unfold R
   linear_combination CharTwo.two_eq_zero (R:=F)*(x2+x6)
  rw[sq,e,←h]
  linear_combination CharTwo.two_eq_zero (R:=F)*R^3
 have a1:f^2*(R+a)+f*R^2=P^2*(x0+x4+x3+x7)+R^2*(x1+x2+x5+x6+u):=by
  have e:R+a=x0+x4+x3+x7:=by
   unfold R a
   linear_combination CharTwo.two_eq_zero (R:=F)*(x2+x6)
  have h:x1+x2+x5+x6+u= P+a:=by
   unfold P a
   linear_combination -CharTwo.two_eq_zero (R:=F)*(x3+x7)
  rw[sq,h,←e,fp]
  linear_combination CharTwo.two_eq_zero (R:=F)*R^3
 have a2:f^2*R=P^2*(x0+x2+x4+x6)+R^2*(x0+x2+x4+x6):=by
  rw[sq,mul_comm (P^2+R^2)]
  change R*(P^2+R^2)=P^2*R+R^2*R
  ring
 change m*(f^2*(f+P+a+b)+(f+P)^3)+k*(f^2*(f+P+a)+f*(f+P)^2)+l*f^2*(f+P)=_
 rw[sum,a0,a1,mul_assoc l,a2]
 linear_combination P^2*gp+R^2*gr
omit [CharP F 2] in
theorem triple47 (p:Place F) (L m a b c x y z u v w:F) (q:ℤ)
  (a3:a^3=m^2*u) (b3:b^3=m^2*v) (c3:c^3=m^2*w)
  (x3:p.lb (L*(u*x^3)) q) (y3:p.lb (L*(v*y^3)) q)
  (z3:p.lb (L*(w*z^3)) q):p.lb (L*((a*x+b*y+c*z)^3/m^2)) q:=by
 by_cases hn:m=0
 ·left;simp[hn]
 by_cases ln:L=0
 ·left;simp[ln]
 have lower (a x u:F) (h:a^3=m^2*u) (g:p.lb (L*(u*x^3)) q):
   p.lb (a*x) ((q+2*p.ord m-p.ord L+2)/3):=by
  by_cases zero:a*x=0
  ·exact Or.inl zero
  have h1:(a*x)^3=m^2*(u*x^3):=by rw[mul_pow,h,mul_assoc]
  have hn':u*x^3≠0:=by
   intro hx
   rw[hx,mul_zero] at h1
   exact pow_ne_zero 3 zero h1
  have ho:=congrArg p.ord h1
  rw[p.pow zero,p.mul (pow_ne_zero 2 hn) hn',p.pow hn] at ho
  have g1:=g.resolve_left (mul_ne_zero ln hn')
  rw[p.mul ln hn'] at g1
  right;omega
 have s:=((lower a x u a3 x3).add (lower b y v b3 y3)).add (lower c z w c3 z3)
 by_cases h:a*x+b*y+c*z=0
 ·left;simp[h]
 right
 rw[p.mul ln (div_ne_zero (pow_ne_zero 3 h) (pow_ne_zero 2 hn)),
  p.div (pow_ne_zero 3 h) (pow_ne_zero 2 hn),p.pow h,p.pow hn]
 have:=s.resolve_left h
 omega
def rawM47 (s:Coeff F) (u:F):F:=
  (u^2*s.c^8+u^3*s.d^8+u^6*s.i^8+u^7*s.j^8)*(s.a^8+u*(s.b+1)^8+u^2*s.c^8+u^3*s.d^8)
   +(u^3*s.d^8+u^7*s.j^8)^2
def scale47 (s:Coeff F) (u A:F):F:=A^24/(u^15*g s u^11)
def jetC47 (s:Coeff F) (u A:F):F:=
  scale47 s u A*((rawP45 s u)^3/(rawM47 s u)^2)
theorem jetC47_nonzero (s:Coeff F) (u A:F) (hu:u≠0) (hg:g s u≠0) (an:A≠0)
  (ns: ∀ z:F,z^2≠u) (zero:tri45 s u=0) (nz:rawP45 s u≠0):
  jetC47 s u A≠0:=by
 obtain ⟨z,zt⟩:=zeroG47 s u hu ns zero
 have mn:rawM47 s u≠0:=by
  intro hz
  obtain ⟨_,_,_,hk,hl⟩:=components47 _ _ _ _ _ _ z zt
  unfold rawM47 at hz
  rw[hz,zero_pow (by decide:2≠0),zero_mul] at hk hl
  have kz:=(pow_eq_zero_iff (by decide:3≠0)).mp hk
  have lz:=(pow_eq_zero_iff (by decide:3≠0)).mp hl
  apply nz
  dsimp only[rawP45,VP45]
  rw[hz,kz,lz]
  ring
 exact mul_ne_zero (div_ne_zero (pow_ne_zero 24 an)
  (mul_ne_zero (pow_ne_zero 15 hu) (pow_ne_zero 11 hg)))
  (div_ne_zero (pow_ne_zero 3 nz) (pow_ne_zero 2 mn))
end
section
def y7 (s:Coeff F) (u:F):F:=g3 (lower45 s) u/u^4
def weightA47 (u P Q R:F):=Q/u+R+P^2*(u⁻¹+P)
def weightB47 (u P Q:F):=P*(u⁻¹+P)+Q
def weightC47 (u P:F):=u⁻¹+P
def Bound47 (p:Place F) (A u P Q R S T U V:F) (n:ℤ):Prop:=
 p.lb (A^24*((Q*S+R^2)*(weightA47 u P Q R)^3)) n ∧
 p.lb (A^24*((Q*V+R*U)*(weightB47 u P Q)^3)) n ∧
 p.lb (A^24*((T*V+U^2)*(weightC47 u P)^3)) n
private theorem eqs47 (u g G H I:F) (hu:u≠0) (hg:g≠0):
  g^2*(g+u*G+u^2*H+u^3*I)+(g+u*G)^3 =
   u^3*g^3*weightA47 u (G/g) (H/g) (I/g) ∧
  g^2*(g+u*G+u^2*H)+g*(g+u*G)^2 =
   u^2*g^3*weightB47 u (G/g) (H/g) ∧
  g^2*(g+u*G)=u*g^3*weightC47 u (G/g):=by
 unfold weightA47 weightB47 weightC47
 refine ⟨?_,?_,?_⟩<;>field_simp
 ·linear_combination CharTwo.two_eq_zero (R:=F)*(g^3+2*g^2*u*G+g*u^2*G^2)
 ·linear_combination CharTwo.two_eq_zero (R:=F)*(g^2+g*u*G)
private theorem from_bound47 (p:Place F)
  (u g A a b c d e t G H I S T U V:F)
  (hu:u≠0) (hg:g≠0)
  (ha:a=u^2*H) (hb:b=u^3*I) (hc:c=u^4*S)
  (hd:d=u^5*T) (he:e=u^6*U) (ht:t=u^7*V)
  (hk:(a*d+b*c)^3=(a*c+b^2)^2*(a*t+b*e))
  (hl:(b*d+c^2)^3=(a*c+b^2)^2*(d*t+e^2))
  {n:ℤ} (h:Bound47 p A u (G/g) (H/g) (I/g) (S/g) (T/g) (U/g) (V/g) n):
  p.lb (A^24/(u^15*g^11)*(((a*c+b^2)*(g^2*(g+u*G+a+b)+(g+u*G)^3)+
   (a*d+b*c)*(g^2*(g+u*G+a)+g*(g+u*G)^2)+(b*d+c^2)*g^2*(g+u*G))^3/(a*c+b^2)^2)) n:=by
 rw[mul_assoc (b*d+c^2)]
 have heq:(a*c+b^2)^3=(a*c+b^2)^2*(a*c+b^2):=by ring
 refine triple47 p _ _ _ _ _ _ _ _ _ _ _ _ heq hk hl ?_ ?_ ?_
 ·rw[ha,hb,hc,(eqs47 u g G H I hu hg).1]
  convert h.1 using 1
  field_simp
 ·rw[ha,hb,he,ht,(eqs47 u g G H I hu hg).2.1]
  convert h.2.1 using 1
  field_simp
 ·rw[hd,he,ht,(eqs47 u g G H I hu hg).2.2]
  convert h.2.2 using 1
  field_simp
theorem directC47 (p:Place F) (s:Coeff F) (u A:F) (hu:u≠0) (hg:g s u≠0)
  (ns: ∀ z:F,z^2≠u) (zero:tri45 s u=0)
  {n:ℤ} (h:Bound47 p A u (g1 s u/g s u) (g2 s u/g s u) (g3 s u/g s u)
   (y4 s u/g s u) (y5 s u/g s u) (y6 s u/g s u) (y7 s u/g s u) n):
  p.lb (jetC47 s u A) n:=by
 obtain ⟨z,zt⟩:=zeroG47 s u hu ns zero
 obtain ⟨_,_,_,hk,hl⟩:=components47 _ _ _ _ _ _ z zt
 have B:(s.b+1)^8=s.b^8+1:=by simpa using add_pow_char_pow s.b (1:F) 2 3
 have ga:s.a^8+u*(s.b+1)^8+u^2*s.c^8+u^3*s.d^8+u^4*s.e^8+u^5*s.h^8+
   u^6*s.i^8+u^7*s.j^8+u=g s u:=by
  rw[B]
  unfold g c0 c1 c2 c3
  linear_combination CharTwo.two_eq_zero (R:=F)*u
 have g1a:u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u=u*g1 s u:=by
  rw[B]
  unfold g1 c1 c3
  linear_combination CharTwo.two_eq_zero (R:=F)*u
 dsimp only[jetC47,scale47,rawP45,rawM47,VP45]
 rw[ga,g1a]
 refine from_bound47 p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu hg ?_ ?_ ?_ ?_ ?_ ?_ hk hl h
 ·unfold g2 c2 c3;ring
 ·unfold g3 c3;ring
 ·rw[y4,mul_div_cancel₀ _ (pow_ne_zero 4 hu)]
  unfold g lower45 c0 c1 c2 c3
  simp only[zero_pow (by decide:8≠0),mul_zero,add_zero]
 ·rw[show u^5=u*u^4 by ring,mul_assoc u (u^4),y5,mul_div_cancel₀ _ (pow_ne_zero 4 hu)]
  unfold g1 lower45 c1 c3
  simp only[zero_pow (by decide:8≠0),mul_zero,add_zero]
  ring
 ·rw[show u^6=u^2*u^4 by ring,mul_assoc (u^2) (u^4),y6,mul_div_cancel₀ _ (pow_ne_zero 4 hu)]
  unfold g2 lower45 c2 c3
  simp only[zero_pow (by decide:8≠0),mul_zero,add_zero]
  ring
 ·rw[show u^7=u^3*u^4 by ring,mul_assoc (u^3) (u^4),y7,mul_div_cancel₀ _ (pow_ne_zero 4 hu)]
  unfold g3 lower45 c3
  simp only[zero_pow (by decide:8≠0),mul_zero,add_zero]
end
section
variable (s:Coeff F) (u:F) (d:Hasse F)
def q7 (s:Coeff F) (u:F):F:=y7 (plusOne s) u
theorem y67chain (hu:u≠0):d.d1 (y5 s u)=0∧d.d1 (y6 s u)=d.d1 u*y7 s u:=by
 have ht:=pow_ne_zero 4 hu
 have e5:y5 s u*u^4=g1 (lower45 s) u:=div_mul_cancel₀ _ ht
 have e6:y6 s u*u^4=g2 (lower45 s) u:=div_mul_cancel₀ _ ht
 have e7:y7 s u*u^4=g3 (lower45 s) u:=div_mul_cancel₀ _ ht
 have v:=congrArg d.d1 e5
 have w:=congrArg d.d1 e6
 rw[d.m1,(d.pow4 u).1,mul_zero,zero_add,(lower45chain (lower45 s) u d).1] at v
 rw[d.m1,(d.pow4 u).1,mul_zero,zero_add,(lower45chain (lower45 s) u d).2.2.1,←e7,←mul_assoc] at w
 exact ⟨(mul_eq_zero.mp v).resolve_right ht,mul_right_cancel₀ ht w⟩
theorem q7_inv (y:Coeff F) (du:d.d1 u≠0) (inv:g s u*g y u=1) (hu:u≠0):
  q7 s u*g y u+q6 s u*g1 y u+q5 s u*g2 y u+q4 s u*g3 y u+
   g3 s u*q4 y u+g2 s u*q5 y u+g1 s u*q6 y u+g s u*q7 y u=0:=by
 have w:=congrArg d.d1 (inverse_high45 s y u d du inv hu).2
 obtain ⟨s1,_,s3,_,s5,_⟩:=lower45chain s u d
 obtain ⟨r1,_,r3,_,r5,_⟩:=lower45chain y u d
 have h (z:Coeff F):d.d1 (q5 z u)=0∧d.d1 (q6 z u)=d.d1 u*q7 z u:=
  y67chain (plusOne z) u d hu
 simp only[map_zero,map_add,d.m1,s1,s3,s5,r1,r3,r5,(d.chain s u).1,(d.chain y u).1,
  (h s).1,(h s).2,(h y).1,(h y).2,(q45chain s u d hu).1,(q45chain y u d hu).1,
  zero_mul,mul_zero,add_zero,zero_add] at w
 apply mul_left_cancel₀ du
 linear_combination w
variable (J e:F) (p:Place F)
theorem clear7 (hu:u≠0) (he:e*u=J):
  let A:=e*d.d1 J+J*d.d1 e
  A^11*y7 s u=e^2*d.d1 (A^10*y6 s u):=by
 intro A
 have da:d.d1 (A^10)=0:=by rw[show A^10=(A^5)^2 by ring,d.sq1]
 rw[d.m1,da,zero_mul,add_zero,(y67chain s u d hu).2]
 have aa:e^2*d.d1 u=A:=(ratio_chain d J e u he).1
 linear_combination -A^10*(y7 s u)*aa
theorem y7tail {t:F} (hc:Coordinate d t) (ht:t≠0)
  (htv:p.ord t=1∨p.ord t= -1) (hu:e*u=J) (un:u≠0) (hg:g s u≠0)
  {k r x:ℤ} (den:p.lb e k)
  (z:p.lb ((e*d.d1 J+J*d.d1 e)^10*y6 s u/g s u) r)
  (cap:x≤2*k+r-p.ord t):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (A^11*y7 s u/g s u) x:=by
 have gv:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 have zg:=z.mul gv
 rw[div_mul_cancel₀ _ hg] at zg
 obtain ⟨r1,_,_,_⟩:=p.jet_bounds d hc ht htv _ _ zg
 dsimp only
 rw[clear7 s u d J e un hu]
 exact (((den.power 2 (by decide)).mul r1).div hg).weaken (by omega)
theorem y7regular {t:F} (hc:Coordinate d t) (ht:t≠0)
  (htv:p.ord t=1) (hu:e*u=J) (un:u≠0)
  (den:p.lb e 0)
  (z:p.lb ((e*d.d1 J+J*d.d1 e)^10*y6 s u) 0):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (A^11*y7 s u) 0:=by
 have z1:=(p.regular_jets d hc ht htv _ z).1
 dsimp only
 rw[clear7 s u d J e un hu]
 exact ((den.power 2 (by decide)).mul z1).weaken (by decide)
end
section
variable (p:Place F)
omit [CharP F 2]
theorem unscale47 {A x y:F} {m k:ℤ} {i:ℕ} (a:A≠0)
  (h:p.lb (A^i*x/y) m) (cost:k≤ m-i*p.ord A):p.lb (x/y) k:=by
 have g:(A^i*x/y)/A^i=x/y:=by field_simp
 have r:=h.div (pow_ne_zero i a)
 rw[g,p.pow a] at r
 exact r.weaken cost
theorem unscaleOne47 {A x y:F} {m k:ℤ} (a:A≠0)
  (h:p.lb (A*x/y) m) (cost:k≤ m-p.ord A):p.lb (x/y) k:=
 unscale47 p a (i:=1) (m:=m) (by rwa [pow_one]) (by omega)
theorem directOrd47 {A u P Q R S T U V:F} {x y z a b c e f g h w:ℤ}
  (hu:u≠0) (p1:p.lb P x) (q:p.lb Q y) (r:p.lb R z)
  (s:p.lb S a) (t:p.lb T b) (u6:p.lb U c) (u7:p.lb V e)
  (cc:p.lb (u⁻¹+P) f)
  (cost:g≤ y-p.ord u∧g≤ z∧g≤2*x+f∧h≤ x+f∧h≤ y ∧
   w≤24*p.ord A+y+a+3*g∧w≤24*p.ord A+2*z+3*g ∧
   w≤24*p.ord A+y+e+3*h∧w≤24*p.ord A+z+c+3*h ∧
   w≤24*p.ord A+b+e+3*f∧w≤24*p.ord A+2*c+3*f):
  Bound47 p A u P Q R S T U V w:=by
 obtain ⟨l1,l2,l3,l4,l5,h1,h2,h3,h4,h5,h6⟩:=cost
 have fa:p.lb (weightA47 u P Q R) g:=
  (((q.div hu).weaken l1).add (r.weaken l2)).add (((p1.power 2 (by decide)).mul cc).weaken l3)
 have fb:p.lb (weightB47 u P Q) h:=((p1.mul cc).weaken l4).add (q.weaken l5)
 have fc:p.lb (weightC47 u P) f:=cc
 have al:p.lb (A^24) (24*p.ord A):=Place.lb.power (p:=p) (x:=A) (m:=p.ord A) (Or.inr (le_refl _)) 24 (by decide)
 refine ⟨?_,?_,?_⟩
 ·have m:=((q.mul s).weaken (m:=w-24*p.ord A-3*g) (by omega)).add ((r.power 2 (by decide)).weaken (by omega))
  exact (al.mul (m.mul (fa.power 3 (by decide)))).weaken (by omega)
 ·have m:=((q.mul u7).weaken (m:=w-24*p.ord A-3*h) (by omega)).add ((r.mul u6).weaken (by omega))
  exact (al.mul (m.mul (fb.power 3 (by decide)))).weaken (by omega)
 ·have m:=((t.mul u7).weaken (m:=w-24*p.ord A-3*f) (by omega)).add ((u6.power 2 (by decide)).weaken (by omega))
  exact (al.mul (m.mul (fc.power 3 (by decide)))).weaken (by omega)
theorem invLower47 {u:F} (un:u≠0) {q:ℤ} (c:q≤ -p.ord u):p.lb u⁻¹ q:=by
 rw[←one_div]
 have h:p.lb (1:F) 0:=Or.inr (one_zero p).ge
 exact (h.div un).weaken (by omega)
variable (s:Coeff F) (u A:F)
theorem globalOrd47 (hu:u≠0) (an:A≠0)
  {P d:ℤ} (a: -P≤ p.ord A) (uo:p.ord u≤0) (de:d≤0)
  (h1:p.lb (t1 s u A) (-P)) (h2:p.lb (t2 s u A) (-3*P)) (h3:p.lb (t3 s u A) (-4*P))
  (h4:p.lb (A^7*y4 s u/g s u) (-7*P+d)) (h5:p.lb (A^8*y5 s u/g s u) (-8*P+d))
  (h6:p.lb (A^10*y6 s u/g s u) (-10*P+d)) (h7:p.lb (A^11*y7 s u/g s u) (-11*P+d)):
  Bound47 p A u (g1 s u/g s u) (g2 s u/g s u) (g3 s u/g s u)
   (y4 s u/g s u) (y5 s u/g s u) (y6 s u/g s u) (y7 s u/g s u) (-24*P+2*d):=by
 let k:=P+p.ord A
 have hk:0≤ k:=by unfold k;omega
 unfold t1 at h1
 unfold t2 at h2
 unfold t3 at h3
 have x:=unscaleOne47 p an h1 (k:= -k) (by unfold k;omega)
 apply directOrd47 p (g:= -4*k) (h:= -3*k) hu x
  (unscale47 p an h2 (k:= -3*k) (by unfold k;omega))
  (unscale47 p an h3 (k:= -4*k) (by unfold k;omega))
  (unscale47 p an h4 (k:= -7*k+d) (by unfold k;omega))
  (unscale47 p an h5 (k:= -8*k+d) (by unfold k;omega))
  (unscale47 p an h6 (k:= -10*k+d) (by unfold k;omega))
  (unscale47 p an h7 (k:= -11*k+d) (by unfold k;omega))
  ((invLower47 p hu (q:= -k) (by omega)).add x)
 unfold k
 omega
theorem multipleOrd47 (hu:u≠0) (an:A≠0)
  {m d:ℤ} (a:m-1≤ p.ord A) (hm:2≤ m) (uo:p.ord u≤ m)
  (h1:p.lb (t1 s u A) (-1)) (h2:p.lb (t2 s u A) (d-1)) (h3:p.lb (t3 s u A) (d-2))
  (h4:p.lb (A^7*y4 s u/g s u) (d-1)) (h5:p.lb (A^8*y5 s u/g s u) (d-2))
  (h6:p.lb (A^10*y6 s u/g s u) (d-2)) (h7:p.lb (A^11*y7 s u/g s u) (d-3))
  (cc:p.lb (u⁻¹+g1 s u/g s u) (d-p.ord A-1)):
  Bound47 p A u (g1 s u/g s u) (g2 s u/g s u) (g3 s u/g s u)
   (y4 s u/g s u) (y5 s u/g s u) (y6 s u/g s u) (y7 s u/g s u) (5*d-6):=by
 unfold t1 at h1
 unfold t2 at h2
 unfold t3 at h3
 apply directOrd47 p (g:=d-4*p.ord A-2) (h:=d-3*p.ord A-1) hu
  (unscaleOne47 p an h1 (k:= -p.ord A-1) (by omega))
  (unscale47 p an h2 (k:=d-3*p.ord A-1) (by omega))
  (unscale47 p an h3 (k:=d-4*p.ord A-2) (by omega))
  (unscale47 p an h4 (k:=d-7*p.ord A-1) (by omega))
  (unscale47 p an h5 (k:=d-8*p.ord A-2) (by omega))
  (unscale47 p an h6 (k:=d-10*p.ord A-2) (by omega))
  (unscale47 p an h7 (k:=d-11*p.ord A-3) (by omega)) cc
 omega
end
section
def invM047 (P Q R S T U V x y:F):F:=P^2*S+P^2*x+Q^3+Q*S+Q*x+R^2
def invM147 (P Q R S T U V x y:F):F:=P^5*S+P^4*T+P^3*Q^3+P^3*U+P^2*Q^2*R+P^2*Q*T+P^2*R*S+P^2*V+P*Q*R^2+Q*V+R^3+R*U
def invM247 (P Q R S T U V x y:F):F:=P^7*y+P^5*V+P^4*R*y+P^4*S^2+P^3*Q^2*T+P^3*R^3+P^2*R*V+P^2*T^2+P^2*T*y+P*Q^4*R+P*Q^2*V+P*R^2*T+P*R^2*y+Q^6+Q^2*R*T+Q^2*R*y+R^4+T*V+U^2+V*y
theorem lowerInv47 (a b c d e f g P Q R S T U V x y:F)
  (a1:a=P) (a2:b=P^2+Q) (a3:c=P^3+R)
  (a4:d=P^4+P^2*Q+Q^2+S)
  (a5:e+d*P+c*Q+b*R+a*S+T=0)
  (a6:f+e*P+d*Q+c*R+b*S+a*T+U=0)
  (a7:g+f*P+e*Q+d*R+c*S+b*T+a*U+V=0):
  b*(d+x)+c^2=invM047 P Q R S T U V x y ∧
  b*g+c*f=invM147 P Q R S T U V x y ∧
  (e+y)*g+f^2=invM247 P Q R S T U V x y:=by
 subst a b c d
 have a5':e=P^5+P^2*R+P*Q^2+T:=by
  linear_combination a5-CharTwo.two_eq_zero (R:=F)*(P^5+P^3*Q+P^2*R+P*Q^2+P*S+Q*R+T)
 subst e
 have a6':f=P^6+P^4*Q+P^2*S+Q^3+R^2+U:=by
  linear_combination a6-CharTwo.two_eq_zero (R:=F)*(P^6+P^4*Q+P^3*R+P^2*Q^2+P^2*S+P*T+Q^3+Q*S+R^2+U)
 subst f
 have a7':g=P^7+P^4*R+P^2*T+P*R^2+Q^2*R+V:=by
  linear_combination a7-CharTwo.two_eq_zero (R:=F)*(P^7+P^5*Q+P^4*R+P^3*S+P^2*Q*R+P^2*T+P*Q^3+P*R^2+P*U+Q^2*R+Q*T+R*S+V)
 subst g
 refine ⟨?_,?_,?_⟩
 ·unfold invM047
  linear_combination CharTwo.two_eq_zero (R:=F)*(P^6+P^4*Q+P^3*R+P^2*Q^2)
 ·unfold invM147
  linear_combination CharTwo.two_eq_zero (R:=F)*(P^9+P^7*Q+P^6*R+P^4*Q*R+P^3*R^2+Q^3*R)
 ·unfold invM247
  linear_combination CharTwo.two_eq_zero (R:=F)*(P^12+P^10*Q+P^9*R+P^8*Q^2+P^8*S+P^7*T+P^6*Q^3+P^6*Q*S+2*P^6*R^2+P^6*U+P^5*Q^2*R+P^4*Q^4+P^4*Q*R^2+P^4*Q*U+P^4*R*T+P^2*Q^3*S+P^2*Q^2*R^2+P^2*R^2*S+P^2*S*U+Q^3*R^2+Q^3*U+R^2*U)
theorem inverseMid47 (u a b c P Q R:F) (hu:u≠0)
  (a1:a=P) (a2:b=P^2+Q) (a3:c=P^3+R):
  weightA47 u a b c=Q/u+R∧weightB47 u a b=P/u+Q∧weightC47 u a=u⁻¹+P:=by
 subst a b c
 unfold weightA47 weightB47 weightC47
 refine ⟨?_,?_,rfl⟩<;>field_simp
 ·linear_combination CharTwo.two_eq_zero (R:=F)*(P^2+u*P^3)
 ·linear_combination CharTwo.two_eq_zero (R:=F)*(u*P^2)
end
section
omit [CharP F 2] in
theorem inverseBounds47 (p:Place F) (u P Q R S T U V x y A:F)
  {k:ℤ} (hu:u≠0) (uo:p.ord u=0) (aa:0≤ p.ord A) (hk:0≤ k)
  (hP:p.lb P (-k-p.ord A))
  (hQ:p.lb Q (-k-3*p.ord A))
  (hR:p.lb R (-k-4*p.ord A))
  (hS:p.lb S (-k-7*p.ord A))
  (hT:p.lb T (-k-8*p.ord A))
  (hU:p.lb U (-k-10*p.ord A))
  (hV:p.lb V (-k-11*p.ord A))
  (hx:p.lb x k) (hy:p.lb y k):
  p.lb (A^24*(invM047 P Q R S T U V x y*(Q/u+R)^3)) (-9*k) ∧
  p.lb (A^24*(invM147 P Q R S T U V x y*(P/u+Q)^3)) (-9*k) ∧
  p.lb (A^24*(invM247 P Q R S T U V x y*(u⁻¹+P)^3)) (-9*k):=by
 have P₁:=((hQ.div hu).weaken (m:= -k-4*p.ord A) (by omega)).add hR
 have P₂:=((hP.div hu).weaken (m:= -k-3*p.ord A) (by omega)).add hQ
 have P₃:=(invLower47 p hu (q:= -k-p.ord A) (by omega)).add hP
 have aa0:p.lb A (p.ord A):=Or.inr (le_refl _)
 have ah:=aa0.power 24 (by decide)
 refine ⟨?_,?_,?_⟩
 ·have m:p.lb (invM047 P Q R S T U V x y) (-6*k-10*p.ord A):=by
   unfold invM047
   have t0:=((hP.power 2 (by decide)).mul hS).weaken (m:= -6*k-10*p.ord A) (by omega)
   have t1:=((hP.power 2 (by decide)).mul hx).weaken (m:= -6*k-10*p.ord A) (by omega)
   have t2:=(hQ.power 3 (by decide)).weaken (m:= -6*k-10*p.ord A) (by omega)
   have t3:=(hQ.mul hS).weaken (m:= -6*k-10*p.ord A) (by omega)
   have t4:=(hQ.mul hx).weaken (m:= -6*k-10*p.ord A) (by omega)
   have t5:=(hR.power 2 (by decide)).weaken (m:= -6*k-10*p.ord A) (by omega)
   exact (((((t0.add t1).add t2).add t3).add t4).add t5)
  exact (ah.mul (m.mul (P₁.power 3 (by decide)))).weaken (by omega)
 ·have m:p.lb (invM147 P Q R S T U V x y) (-6*k-14*p.ord A):=by
   unfold invM147
   have t0:=((hP.power 5 (by decide)).mul hS).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t1:=((hP.power 4 (by decide)).mul hT).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t2:=((hP.power 3 (by decide)).mul (hQ.power 3 (by decide))).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t3:=((hP.power 3 (by decide)).mul hU).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t4:=(((hP.power 2 (by decide)).mul (hQ.power 2 (by decide))).mul hR).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t5:=(((hP.power 2 (by decide)).mul hQ).mul hT).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t6:=(((hP.power 2 (by decide)).mul hR).mul hS).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t7:=((hP.power 2 (by decide)).mul hV).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t8:=((hP.mul hQ).mul (hR.power 2 (by decide))).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t9:=(hQ.mul hV).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t10:=(hR.power 3 (by decide)).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t11:=(hR.mul hU).weaken (m:= -6*k-14*p.ord A) (by omega)
   exact (((((((((((t0.add t1).add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9).add t10).add t11)
  exact (ah.mul (m.mul (P₂.power 3 (by decide)))).weaken (by omega)
 ·have m:p.lb (invM247 P Q R S T U V x y) (-6*k-20*p.ord A):=by
   unfold invM247
   have t0:=((hP.power 7 (by decide)).mul hy).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t1:=((hP.power 5 (by decide)).mul hV).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t2:=(((hP.power 4 (by decide)).mul hR).mul hy).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t3:=((hP.power 4 (by decide)).mul (hS.power 2 (by decide))).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t4:=(((hP.power 3 (by decide)).mul (hQ.power 2 (by decide))).mul hT).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t5:=((hP.power 3 (by decide)).mul (hR.power 3 (by decide))).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t6:=(((hP.power 2 (by decide)).mul hR).mul hV).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t7:=((hP.power 2 (by decide)).mul (hT.power 2 (by decide))).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t8:=(((hP.power 2 (by decide)).mul hT).mul hy).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t9:=((hP.mul (hQ.power 4 (by decide))).mul hR).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t10:=((hP.mul (hQ.power 2 (by decide))).mul hV).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t11:=((hP.mul (hR.power 2 (by decide))).mul hT).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t12:=((hP.mul (hR.power 2 (by decide))).mul hy).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t13:=(hQ.power 6 (by decide)).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t14:=(((hQ.power 2 (by decide)).mul hR).mul hT).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t15:=(((hQ.power 2 (by decide)).mul hR).mul hy).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t16:=(hR.power 4 (by decide)).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t17:=(hT.mul hV).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t18:=(hU.power 2 (by decide)).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t19:=(hV.mul hy).weaken (m:= -6*k-20*p.ord A) (by omega)
   exact (((((((((((((((((((t0.add t1).add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9).add t10).add t11).add t12).add t13).add t14).add t15).add t16).add t17).add t18).add t19)
  exact (ah.mul (m.mul (P₃.power 3 (by decide)))).weaken (by omega)
end
section
variable (s y:Coeff F) (u:F) (d:Hasse F)
private theorem y45q47:
  y4 s u=q4 s u+u/u^4∧y5 s u=q5 s u+1/u^4:=by
 unfold q4 q5 y4 y5 lower45 plusOne g g1 c0 c1 c2 c3
 simp only[add_assoc _ (1:F) 1,CharTwo.add_self_eq_zero,add_zero,
  show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3,
  zero_pow (by decide:8≠0),mul_zero,add_zero]
 constructor<;>ring
theorem inverseC47 (du:d.d1 u≠0) (inv:g s u*g y u=1)
  (hu:u≠0) (hs:g s u≠0) (hy:g y u≠0)
  (p:Place F) (A:F) (an:A≠0)
  {k:ℤ} (uo:p.ord u=0) (aa:0≤ p.ord A) (hk:0≤ k) (go:p.ord (g s u)= -k)
  (h1:p.lb (t1 y u A) (-k))
  (h2:p.lb (t2 y u A) (-k))
  (h3:p.lb (t3 y u A) (-k))
  (h4:p.lb (A^7*q4 y u/g y u) (-k))
  (h5:p.lb (A^8*q5 y u/g y u) (-k))
  (h6:p.lb (A^10*q6 y u/g y u) (-k))
  (h7:p.lb (A^11*q7 y u/g y u) (-k)):
  Bound47 p A u (g1 s u/g s u) (g2 s u/g s u) (g3 s u/g s u)
   (y4 s u/g s u) (y5 s u/g s u) (y6 s u/g s u) (y7 s u/g s u) (-9*k):=by
 obtain ⟨a,b,c,e⟩:=inv_normal s y u d du inv hs hy
 obtain ⟨v,w⟩:=inverse_high45 s y u d du inv hu
 have z:=q7_inv s u d y du inv hu
 have h4':q4 s u/g s u=(g1 y u/g y u)^4+(g1 y u/g y u)^2*(g2 y u/g y u)+
   (g2 y u/g y u)^2+q4 y u/g y u:=by
  rw[q4_eq _ _ hu,q4_eq _ _ hu]
  rw[add_div,add_div,div_right_comm (g s u),div_right_comm (g y u),div_self hs,div_self hy]
  linear_combination e
 have mid:=inverseMid47 u _ _ _ _ _ _ hu a b c
 have high:=lowerInv47 _ _ _ _ (q5 s u/g s u) (q6 s u/g s u) (q7 s u/g s u)
   _ _ _ _ (q5 y u/g y u) (q6 y u/g y u) (q7 y u/g y u)
   (u/u^4/g s u) (1/u^4/g s u) a b c h4'
   (by field_simp;linear_combination v)
   (by field_simp;linear_combination w)
   (by field_simp;linear_combination z)
 have f6:y6 s u=q6 s u:=rfl
 have f7:y7 s u=q7 s u:=rfl
 have xy:p.lb (u/u^4/g s u) k:=by
  right
  rw[p.div (div_ne_zero hu (pow_ne_zero 4 hu)) hs,p.div hu (pow_ne_zero 4 hu),p.pow hu,uo,go]
  omega
 have yy:p.lb (1/u^4/g s u) k:=by
  right
  rw[p.div (div_ne_zero one_ne_zero (pow_ne_zero 4 hu)) hs,p.div one_ne_zero (pow_ne_zero 4 hu),
   one_zero,p.pow hu,uo,go]
  omega
 unfold Bound47
 rw[mid.1,mid.2.1,mid.2.2,(y45q47 s u).1,(y45q47 s u).2,add_div,add_div,f6,f7,high.1,high.2.1,high.2.2]
 unfold t1 at h1
 unfold t2 at h2
 unfold t3 at h3
 exact inverseBounds47 p u _ _ _ _ _ _ _ _ _ A hu uo aa hk
  (unscaleOne47 p an h1 (by omega)) (unscale47 p an h2 (by omega))
  (unscale47 p an h3 (by omega)) (unscale47 p an h4 (by omega))
  (unscale47 p an h5 (by omega)) (unscale47 p an h6 (by omega))
  (unscale47 p an h7 (by omega)) xy yy
end
section
variable (s:Coeff F) (u:F) (d:Hasse F) (J e:F) (p:Place F)
section
theorem ordinaryC47 {t:F} (hc:Coordinate d t) (ht:t≠0) (htv:p.ord t=1)
  (hu:e*u=J) (un:u≠0) (du:d.d1 u≠0) (hg:g s u≠0)
  (ns: ∀ z:F,z^2≠u) (us:p.ord u=0)
  (zero:tri45 s u=0) (an:e*d.d1 J+J*d.d1 e≠0)
  (a:p.lb (e*d.d1 J+J*d.d1 e) 0) (b:p.lb (num2 d J e) 0)
  (c:p.lb (num3 d J e) 0) (r:p.lb (num4 d J e) 0) (den:p.lb e 0)
  {k:ℤ} (go:p.ord (g s u)= -k):
  p.lb (jetC47 s u (e*d.d1 J+J*d.d1 e)) (if k≤0 then 11*k else -9*k):=by
 let A:=e*d.d1 J+J*d.d1 e
 have aa:0≤ p.ord A:=a.resolve_left an
 have an0:A≠0:=an
 have v4:=p.pow un 4
 have a7:=(a.power 7 (by decide)).weaken (m:=0) (by decide)
 by_cases h:k≤0
 ·rw[ite_eq_left h]
  have gv:p.lb (g s u) 0:=Or.inr (by omega)
  have uv:p.lb u 0:=Or.inr us.ge
  obtain ⟨r1,r2,r3,r4⟩:=p.regular_jets d hc ht htv _ gv
  obtain ⟨l1,l2,l3,l4⟩:=jet_lowers s u d J e p hu hg a b c r den r1 r2 r3 r4
   (j₁:=k) (j₂:=k) (j₃:=k) (j₄:=k) (by omega)
  have t4v:p.lb (A^7*g4 s u) 0:=
   undo45 p hg go (l4.weaken (by omega))
  have Z:p.lb (A^7*y4 s u) 0:=by
   rw[y4_eq s u un,mul_add]
   exact t4v.add ((a7.mul ((gv.add uv).div (pow_ne_zero 4 un))).weaken (by omega))
  obtain ⟨Y5,Y6⟩:=tail45_regular p s u d J e hc ht htv hu un a b den Z
  have Y7:=y7regular s u d J e p hc ht htv hu un den Y6
  apply directC47 p s u A un hg ns zero
  unfold t1 at l1
  unfold t2 at l2
  unfold t3 at l3
  have x:=unscaleOne47 p an0 l1 (k:=k-p.ord A) (by omega)
  apply directOrd47 p (g:=3*k-4*p.ord A) (h:=2*k-3*p.ord A) un x
   (unscale47 p an0 l2 (k:=k-3*p.ord A) (by omega))
   (unscale47 p an0 l3 (k:=k-4*p.ord A) (by omega))
   (unscale47 p an0 (Z.div hg) (k:=k-7*p.ord A) (by omega))
   (unscale47 p an0 (Y5.div hg) (k:=k-8*p.ord A) (by omega))
   (unscale47 p an0 (Y6.div hg) (k:=k-10*p.ord A) (by omega))
   (unscale47 p an0 (Y7.div hg) (k:=k-11*p.ord A) (by omega))
   ((invLower47 p un (q:=k-p.ord A) (by omega)).add x)
  omega
 rw[ite_eq_right h]
 obtain ⟨y,iy⟩:=eighth_coordinates (move_coordinate hc.split ns) (g s u)⁻¹
 have yn:g y u≠0:=by rw[←iy];exact inv_ne_zero hg
 have inv:g s u*g y u=1:=by rw[←iy,mul_inv_cancel₀ hg]
 have yo:p.ord (g y u)=k:=by
  have:=p.mul hg yn
  rw[inv,one_zero] at this
  omega
 have yh:p.lb (g y u) 0:=Or.inr (by omega)
 obtain ⟨r1,r2,r3,r4⟩:=p.regular_jets d hc ht htv _ yh
 obtain ⟨l1,l2,l3,l4⟩:=jet_lowers y u d J e p hu yn a b c r den r1 r2 r3 r4
  (j₁:= -k) (j₂:= -k) (j₃:= -k) (j₄:= -k) (by omega)
 have t4v:p.lb (A^7*g4 y u) 0:=undo45 p yn yo l4
 have Z:p.lb (A^7*y4 (plusOne y) u) 0:=by
  change p.lb (A^7*q4 y u) 0
  rw[q4_eq y u un,mul_add]
  exact t4v.add ((a7.mul (yh.div (pow_ne_zero 4 un))).weaken (by omega))
 obtain ⟨Y5,Y6⟩:=tail45_regular p (plusOne y) u d J e hc ht htv hu un a b den Z
 have Y7:=y7regular (plusOne y) u d J e p hc ht htv hu un den Y6
 apply directC47 p s u A un hg ns zero
 exact inverseC47 s y u d du inv un hg yn p A an us aa (by omega) go l1 l2 l3
  ((Z.div yn).weaken (by omega)) ((Y5.div yn).weaken (by omega))
  ((Y6.div yn).weaken (by omega)) ((Y7.div yn).weaken (by omega))
end
section
theorem poleC47 {t:F} (hc:Coordinate d t) (ht:t≠0) (htv:p.ord t=1)
  (hu:e*u=J) (un:u≠0) (hg:g s u≠0)
  (ns: ∀ z:F,z^2≠u) (zero:tri45 s u=0) (an:e*d.d1 J+J*d.d1 e≠0)
  {z:ℤ} (hz:1≤ z) (eo:p.ord e=z) (uo:p.ord u= -z)
  (a:p.lb (e*d.d1 J+J*d.d1 e) 0)
  (b:p.lb (num2 d J e) 0) (c:p.lb (num3 d J e) 0) (r:p.lb (num4 d J e) 0):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (jetC47 s u A) (2*min 0 (p.ord (u/g s u))):=by
 let A:=e*d.d1 J+J*d.d1 e
 let l:=min 0 (p.ord (u/g s u))
 have hl:l≤0:=min_le_left _ _
 have den:p.lb e z:=Or.inr eo.ge
 have gv:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain ⟨a1,a2,a3,a4⟩:=p.jet_bounds d hc ht (Or.inl htv) _ _ gv
 obtain ⟨q1,q2,q3,q4⟩:=jet_lowers s u d J e p hu hg a b c r den a1 a2 a3 a4
  (j₁:=0) (j₂:=0) (j₃:=0) (j₄:=0) (by omega)
 have one:p.lb (1:F) l:=Or.inr (by rw[one_zero];exact hl)
 have fv:p.lb (u/g s u) l:=Or.inr (min_le_right _ _)
 have z4:p.lb (A^7*y4 s u/g s u) l:=by
  rw[fourth45 _ _ _ un hg]
  exact (q4.weaken hl).add ((((a.power 3 (by decide)).mul
   ((a.div un).power 4 (by decide))).mul (one.add fv)).weaken (by omega))
 obtain ⟨y5,y6⟩:=tail45 s u d J e p hc ht (Or.inl htv) hu un hg a b den z4
  (x:=l) (y:=l) (by omega)
 have y7:=y7tail s u d J e p hc ht (Or.inl htv) hu un hg den y6 (x:=l) (by omega)
 apply directC47 p s u A un hg ns zero
 have b0:=globalOrd47 p s u A un an (P:=0) (d:=l) (by simpa using a.resolve_left an)
  (by omega) hl q1 q2 q3 (by simpa using z4) (by simpa using y5) (by simpa using y6) (by simpa using y7)
 simpa only [mul_zero,zero_add] using b0
theorem globalC47 {t:F} (hc:Coordinate d t) (ht:t≠0) (htv:p.ord t= -1)
  (hu:e*u=J) (un:u≠0) (hg:g s u≠0)
  (ns: ∀ z:F,z^2≠u) (zero:tri45 s u=0) (an:e*d.d1 J+J*d.d1 e≠0) (u0:p.ord u≤0) {P z:ℤ}
  (hz:2*z≤ P) (_z0:0≤ z) (den:p.lb e (-z))
  (a:p.lb (e*d.d1 J+J*d.d1 e) (-P)) (b:p.lb (e*d.d2 J+J*d.d2 e) (-P))
  (c:p.lb (e*d.d3 J+J*d.d3 e) (-P)) (r:p.lb (e*d.d4 J+J*d.d4 e) (-P)):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (jetC47 s u A) (-24*P+2*min 0 (p.ord (u/g s u)-4*p.ord u)):=by
 obtain ⟨e1,e2,e3,_⟩:=p.jet_bounds d hc ht (Or.inr htv) e (-z) den
 obtain ⟨B,C,D⟩:=p.coeff_lb d den (e1.weaken (by omega)) (e2.weaken (by omega))
  (e3.weaken (by omega)) a b c r
 have g0:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain ⟨g1',g2',g3',g4'⟩:=p.jet_bounds d hc ht (Or.inr htv) _ _ g0
 obtain ⟨q1,q2,q3,q4⟩:=jet_lowers s u d J e p hu hg a B C D den g1' g2' g3' g4'
  (j₁:= -P) (j₂:= -3*P) (j₃:= -4*P) (j₄:= -7*P) (by omega)
 let A:=e*d.d1 J+J*d.d1 e
 let l:=min 0 (p.ord (u/g s u)-4*p.ord u)
 have hl:l≤0:=min_le_left _ _
 have one:p.lb (1:F) 0:=Or.inr (one_zero p).ge
 have fv:p.lb (u/g s u) (p.ord (u/g s u)):=Or.inr (le_refl _)
 have z4:p.lb (A^7*y4 s u/g s u) (-7*P+l):=by
  rw[fourth45 _ _ _ un hg]
  have v:=(one.weaken (m:=min 0 (p.ord (u/g s u))) (by omega)).add (fv.weaken (by omega))
  exact (q4.weaken (by omega)).add ((((a.power 3 (by decide)).mul
   ((a.div un).power 4 (by decide))).mul v).weaken (by omega))
 obtain ⟨y5,y6⟩:=tail45 s u d J e p hc ht (Or.inr htv) hu un hg a B den z4
  (x:= -8*P+l) (y:= -10*P+l) (by omega)
 have y7:=y7tail s u d J e p hc ht (Or.inr htv) hu un hg den y6 (x:= -11*P+l) (by omega)
 apply directC47 p s u A un hg ns zero
 exact globalOrd47 p s u A un an (P:=P) (d:=l) (a.resolve_left an) u0 hl q1 q2 q3 z4 y5 y6 y7
theorem multipleC47 {t:F} (hc:Coordinate d t) (ht:t≠0) (htv:p.ord t=1)
  (hu:e*u=J) (un:u≠0) (hg:g s u≠0)
  (ns: ∀ z:F,z^2≠u) (zero:tri45 s u=0) (an:e*d.d1 J+J*d.d1 e≠0)
  {f:F} (hf:u/g s u=f) (hp:f+1≠0)
  {m z:ℤ} (hm:2≤ m) (hz:0≤ z) (eo:p.ord e=z) (uo:p.ord u=m-z)
  (am:m-1≤ p.ord (e*d.d1 J+J*d.d1 e))
  (b:p.lb (num2 d J e) 0) (c:p.lb (num3 d J e) 0) (r:p.lb (num4 d J e) 0):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (jetC47 s u A) (5*p.ord (f+1)-6):=by
 let A:=e*d.d1 J+J*d.d1 e
 let w:=plusOne s
 have ratio:g w u/g s u=f+1:=by rw[shift_g,add_div,div_self hg,hf,add_comm]
 have hw:g w u≠0:=by
  intro hn
  rw[hn,zero_div] at ratio
  exact hp ratio.symm
 have ac:p.lb A (m-1):=Or.inr am
 have den:p.lb e z:=Or.inr eo.ge
 have gv:p.lb (g w u) (p.ord (g w u)):=Or.inr (le_refl _)
 obtain ⟨a1,a2,a3,a4⟩:=p.jet_bounds d hc ht (Or.inl htv) _ _ gv
 obtain ⟨q1,q2,q3,q4⟩:=jet_lowers w u d J e p hu hw ac b c r den a1 a2 a3 a4
  (j₁:= -1) (j₂:= -1) (j₃:= -2) (j₄:= -1) (by omega)
 have hratio:p.lb (g w u/g s u) (p.ord (f+1)):=Or.inr (by rw[ratio])
 have t2s:p.lb (t2 s u A) (p.ord (f+1)-1):=by
  have eq:t2 s u A=t2 w u A*(g w u/g s u):=by
   unfold t2
   rw[←mul_div_assoc,div_mul_cancel₀ _ hw]
   rfl
  rw[eq]
  exact (q2.mul hratio).weaken (by omega)
 have t3s:p.lb (t3 s u A) (p.ord (f+1)-2):=by
  have eq:t3 s u A=t3 w u A*(g w u/g s u):=by
   unfold t3
   rw[←mul_div_assoc,div_mul_cancel₀ _ hw]
   rfl
  rw[eq]
  exact (q3.mul hratio).weaken (by omega)
 have z4:p.lb (A^7*y4 s u/g s u) (p.ord (f+1)-1):=by
  rw[fourth45 _ _ _ un hg,hf,add_comm (1:F)]
  have eq:t4 s u A=t4 w u A*(g w u/g s u):=by
   unfold t4
   rw[←mul_div_assoc,div_mul_cancel₀ _ hw]
   rfl
  have ro:=congrArg p.ord ratio
  rw[eq,←ratio]
  exact ((q4.mul hratio).weaken (by omega)).add
   ((((ac.power 3 (by decide)).mul ((ac.div un).power 4 (by decide))).mul hratio).weaken (by omega))
 obtain ⟨y5,y6⟩:=tail45 s u d J e p hc ht (Or.inl htv) hu un hg ac b den z4
  (x:=p.ord (f+1)-2) (y:=p.ord (f+1)-2) (by omega)
 have y7:=y7tail s u d J e p hc ht (Or.inl htv) hu un hg den y6 (x:=p.ord (f+1)-3) (by omega)
 have gs:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain ⟨s1,s2,s3,s4⟩:=p.jet_bounds d hc ht (Or.inl htv) _ _ gs
 have t1s:=(jet_lowers s u d J e p hu hg ac b c r den s1 s2 s3 s4
  (j₁:= -1) (j₂:= -1) (j₃:= -2) (j₄:= -1) (by omega)).1
 have shift:u⁻¹+g1 s u/g s u=(u⁻¹+g1 w u/g w u)*(g w u/g s u):=by
  have gh:g1 w u=g1 s u+1:=by
   unfold w plusOne g1 c1 c3
   rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
   ring
  field_simp
  rw[gh,show g w u=g s u+u from shift_g s u]
  linear_combination -CharTwo.two_eq_zero (R:=F)*u
 have cc:p.lb (u⁻¹+g1 s u/g s u) (p.ord (f+1)-p.ord A-1):=by
  rw[shift]
  unfold t1 at q1
  have ha:m-1≤ p.ord A:=am
  have h:=unscaleOne47 p an q1 (k:= -p.ord A-1) (by unfold A;omega)
  exact (((invLower47 p un (q:= -p.ord A-1) (by omega)).add h).mul hratio).weaken (by omega)
 apply directC47 p s u A un hg ns zero
 exact multipleOrd47 p s u A un an am hm (by omega) t1s t2s t3s z4 y5 y6 y7 cc
