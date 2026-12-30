import ProximityPrize.SubmissionBinaryLower.PriceFacts50
set_option linter.all false
set_option Elab.async false
section UnitPDCGlobal47
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.ABt
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
section
def EwA (x0 x1 x2 x3 x4 x5 x6 x7 u:F):F:=
 let a:=x0+x1+x2+x3+x4+x5+x6+x7+u
 let a1:=x1+x3+x5+x7+u
 let a2:=x2+x3+x6+x7
 let a3:=x3+x7
 let m:=a2*(x0+x1+x2+x3)+a3^2
 let k:=a2*(x1+x3)+a3*(x0+x1+x2+x3)
 let l:=a3*(x1+x3)+(x0+x1+x2+x3)^2
 m*(a^2*(a+a1+a2+a3)+(a+a1)^3)+k*(a^2*(a+a1+a2)+a*(a+a1)^2)+l*a^2*(a+a1)
def EYg (s:Coeff F) (u:F):F:=
 EwA (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^4*s.e^8)
  (u^5*s.h^8) (u^6*s.i^8) (u^7*s.j^8) u
def Il6 (s:Coeff F) (u A:F):F:=A^15*EYg s u/(u^9*(g s u)^5)
end
section
private theorem Mo (a b c d e t:F)
  (G:(a*c+b^2)*e+(a*d+b*c)*d+(b*d+c^2)*c=0)
  (T:(a*c+b^2)*t+(a*d+b*c)*e+(b*d+c^2)*d=0):
  (a*c+b^2+(a*d+b*c)+(b*d+c^2))^3=(a*c+b^2)^2*((a+b+e+t)*(c+d+e+t)+(b+t)^2)∧
  (a*d+b*c)^3=(a*c+b^2)^2*(a*t+b*e)∧
  (b*d+c^2)^3=(a*c+b^2)^2*(d*t+e^2):=by
 refine ⟨?_,?_,?_⟩
 ·linear_combination (a^2*c+a^2*d+a*b^2+a*b*d+a*c^2+a*c*e+b^3+b^2*d+b^2*e+b*c^2+b*c*d+c^3)*G+(a^2*c+a*b^2+a*b*c+a*c^2+a*c*d+b^3+b^2*c+b^2*d)*T+CharTwo.two_eq_zero (R:=F)*(a^3*c^2*d-a^3*c^2*e-a^3*c^2*t+a^3*c*d^2-a^3*c*d*e+2*a^2*b^2*c*d-2*a^2*b^2*c*e-2*a^2*b^2*c*t+a^2*b^2*d^2-a^2*b^2*d*e+a^2*b*c^3+3*a^2*b*c^2*d-a^2*b*c^2*e-2*a^2*b*c^2*t+3*a^2*b*c*d^2-a^2*b*c*d*e+a^2*b*d^3+a^2*c^4+2*a^2*c^3*d-a^2*c^3*e-a^2*c^3*t+a^2*c^2*d^2-a^2*c^2*d*e-a^2*c^2*d*t-a^2*c^2*e^2-a^2*c^2*e*t-a^2*c^2*t^2-a^2*c*d^2*e+a*b^4*d-a*b^4*e-a*b^4*t+2*a*b^3*c^2+4*a*b^3*c*d-2*a*b^3*c*e-4*a*b^3*c*t+2*a*b^3*d^2-a*b^3*d*e+4*a*b^2*c^3+7*a*b^2*c^2*d-2*a*b^2*c^2*e-2*a*b^2*c^2*t+3*a*b^2*c*d^2-2*a*b^2*c*d*e-2*a*b^2*c*d*t-2*a*b^2*c*e^2-2*a*b^2*c*e*t-2*a*b^2*c*t^2+a*b^2*d^3-a*b^2*d^2*e+3*a*b*c^4+4*a*b*c^3*d-a*b*c^3*e+2*a*b*c^2*d^2-2*a*b*c^2*d*e-a*b*c*d^3+a*c^5+a*c^4*d-a*c^4*e-a*c^3*d^2+b^5*c+b^5*d-b^5*e-2*b^5*t+3*b^4*c^2+2*b^4*c*d-b^4*c*e-b^4*c*t+b^4*d^2-b^4*d*e-b^4*d*t-b^4*e^2-b^4*e*t-b^4*t^2+3*b^3*c^3+4*b^3*c^2*d-b^3*c^2*e-2*b^3*c*d*e+3*b^2*c^4+b^2*c^3*d-b^2*c^3*e+b*c^5)
 ·linear_combination (a^2*d+b^3)*G+(a^2*c+a*b^2)*T+CharTwo.two_eq_zero (R:=F)*(-a^3*c^2*t-a^3*c*d*e-2*a^2*b^2*c*t-a^2*b^2*d*e-a^2*b*c^2*e-a^2*c^3*d-a*b^4*t-2*a*b^3*c*e-a*b^3*d^2+a*b^2*c^2*d-b^5*e-b^4*c*d)
 ·linear_combination (a*c*e+b^2*e+b*c*d+c^3)*G+(a*c*d+b^2*d)*T+CharTwo.two_eq_zero (R:=F)*(-a^2*c^2*d*t-a^2*c^2*e^2-a^2*c*d^2*e-2*a*b^2*c*d*t-2*a*b^2*c*e^2-a*b^2*d^2*e-2*a*b*c^2*d*e-a*b*c*d^3-a*c^4*e-a*c^3*d^2-b^4*d*t-b^4*e^2-2*b^3*c*d*e-b^2*c^3*e)
private theorem N0 {u a b:F} (ns:∀ z:F,z^2≠u) (h:a^2+u*b^2=0):
  u*b^2=0:=by
 by_cases z:b=0
 ·rw[z,zero_pow (by decide:2≠0),mul_zero]
 exfalso
 apply ns (a/b)
 rw[div_pow]
 apply (div_eq_iff (pow_ne_zero 2 z)).mpr
 linear_combination h-CharTwo.two_eq_zero (R:=F)*(u*b^2)
def FpE (x0 x1 x2 x3 x6 x7:F):F:=
 x0^2*x1+x0^2*x3+x0*x2*x7+x0*x3*x6+x1^3+x1^2*x7+x1*x2*x6+x1*x3*x7+x2^2*x7+x3*x7^2
theorem Jsp (s:Coeff F) (u:F) (hu:u≠0)
  (ns:∀ z:F,z^2≠u) (zero:CMr s u=0):
  AlR (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8)=0∧
  FpE (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8)=0:=by
 have zh:=Jnx s u hu
 rw[zero,mul_zero] at zh
 refine ⟨zh.symm,?_⟩
 unfold AlR at zh
 generalize s.b+1=b at zh ⊢
 let p0:=(s.a)^4*(s.a)^4*(s.a)^4+u^1*(s.a)^4*(s.a)^4*(s.c)^4+u^1*(s.a)^4*(b)^4*(b)^4+u^4*(s.a)^4*(s.c)^4*(s.i)^4+u^5*(s.a)^4*(s.d)^4*(s.j)^4+u^4*(b)^4*(b)^4*(s.i)^4+u^5*(b)^4*(s.c)^4*(s.j)^4+u^5*(b)^4*(s.d)^4*(s.i)^4+u^5*(s.c)^4*(s.c)^4*(s.i)^4+u^8*(s.c)^4*(s.j)^4*(s.j)^4
 let p1:=(s.a)^4*(s.a)^4*(b)^4+u^1*(s.a)^4*(s.a)^4*(s.d)^4+u^4*(s.a)^4*(s.c)^4*(s.j)^4+u^4*(s.a)^4*(s.d)^4*(s.i)^4+u^1*(b)^4*(b)^4*(b)^4+u^4*(b)^4*(b)^4*(s.j)^4+u^4*(b)^4*(s.c)^4*(s.i)^4+u^5*(b)^4*(s.d)^4*(s.j)^4+u^5*(s.c)^4*(s.c)^4*(s.j)^4+u^8*(s.d)^4*(s.j)^4*(s.j)^4
 have h:p0^2+u*p1^2=0:=by
  unfold p0 p1
  simp only[add_pow_char _ _ 2,mul_pow]
  convert zh.symm using 1
  ring
 have q:=N0 ns h
 unfold p1 at q
 simp only[add_pow_char _ _ 2,mul_pow] at q
 unfold FpE
 convert q using 1
 ring
theorem IA8 (x0 x1 x2 x3 x6 x7:F) (g0:AlR x0 x1 x2 x3 x6 x7=0)
  (t0:FpE x0 x1 x2 x3 x6 x7=0):
  let a:=x2+x3+x6+x7
  let b:=x3+x7
  let c:=x0+x1+x2+x3
  let d:=x1+x3
  let e:=x2+x3
  let m:=a*c+b^2
  let k:=a*d+b*c
  let l:=b*d+c^2
  m*e+k*d+l*c=0∧m*x3+k*e+l*d=0∧
  (m+k+l)^3=m^2*(x6*x0+x7^2)∧k^3=m^2*(a*x3+b*e)∧l^3=m^2*(d*x3+e^2):=by
 intro a b c d e m k l
 have g:m*e+k*d+l*c=0:=by
  unfold m k l a b c d e
  unfold AlR at g0
  linear_combination g0+CharTwo.two_eq_zero (R:=F)*(x0^2*x1+x0^2*x2+x0^2*x3+x0*x1^2+3*x0*x1*x2+4*x0*x1*x3+x0*x1*x7+2*x0*x2^2+4*x0*x2*x3+3*x0*x3^2+x0*x3*x7+2*x1^2*x2+3*x1^2*x3+x1^2*x7+2*x1*x2^2+6*x1*x2*x3+x1*x2*x7+5*x1*x3^2+x1*x3*x6+3*x1*x3*x7+x2^3+3*x2^2*x3+5*x2*x3^2+x2*x3*x6+3*x2*x3*x7+3*x3^3+x3^2*x6+3*x3^2*x7)
 have z:m*x3+k*e+l*d=0:=by
  unfold m k l a b c d e
  unfold FpE at t0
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
 have q:=Mo a b c d e x3 g z
 rw[h6,h0,h7] at q
 exact ⟨g,z,q⟩
end
section
private lemma L9 (m k l e x3 d c:F) (G:m*e+k*d+l*c=0) (T:m*x3+k*e+l*d=0):
  m*(e+x3)+k*(d+e)+l*(c+d)=0:=by linear_combination G+T
private lemma L8 (a b c d e x3:F)
  (G:(a*c+b^2)*e+(a*d+b*c)*d+(b*d+c^2)*c=0) (T:(a*c+b^2)*x3+(a*d+b*c)*e+(b*d+c^2)*d=0):
  (a*c+b^2)*(e+x3+c+d)+(a*d+b*c)*(d+e+c+b)+(b*d+c^2)*(c+d+a+b)=0:=by
 linear_combination G+T+CharTwo.two_eq_zero (R:=F)*(a*c^2+a*c*d+a*b*d+b*c^2+b^2*c+b^2*d)
private lemma L7 (m k l P R x0 x1 x2 x3 x4 x5 x6 x7 u:F)
  (gp:m*x0+k*(x0+x7)+l*(x0+x6)=0) (gr:m*x2+k*(x1+x2)+l*(x0+x2)=0):
  m*(P^2*(x0+x4)+R^2*(x2+x6))+k*(P^2*(x0+x4+x3+x7)+R^2*(x1+x2+x5+x6+u))+l*(P^2*(x0+x2+x4+x6)+R^2*(x0+x2+x4+x6))=
   (m+k+l)*(P^2*x4+R^2*x6)+k*(P^2*x3+R^2*(x5+u))+l*(P^2*x2+R^2*x4):=by
 linear_combination P^2*gp+R^2*gr
theorem SlB (x0 x1 x2 x3 x4 x5 x6 x7 u:F) (z:AlR x0 x1 x2 x3 x6 x7=0)
  (zt:FpE x0 x1 x2 x3 x6 x7=0):
  let a:=x2+x3+x6+x7
  let b:=x3+x7
  let c:=x0+x1+x2+x3
  let d:=x1+x3
  let m:=a*c+b^2
  let k:=a*d+b*c
  let l:=b*d+c^2
  let P:=x1+x3+x5+x7+u
  let R:=x0+x2+x4+x6
  EwA x0 x1 x2 x3 x4 x5 x6 x7 u=
   (m+k+l)*(P^2*x4+R^2*x6)+k*(P^2*x3+R^2*(x5+u))+l*(P^2*x2+R^2*x4):=by
 intro a b c d m k l P R
 obtain ⟨G,T,_⟩:=IA8 x0 x1 x2 x3 x6 x7 z zt
 let e:=x2+x3
 have MP:x2=e+x3:=by unfold e;linear_combination -CharTwo.two_eq_zero (R:=F)*x3
 have MT:x1+x2=d+e:=by unfold d e;linear_combination -CharTwo.two_eq_zero (R:=F)*x3
 have MZ:x0+x2=c+d:=by unfold c d;linear_combination -CharTwo.two_eq_zero (R:=F)*(x1+x3)
 have gr:m*x2+k*(x1+x2)+l*(x0+x2)=0:=by
  rw[MZ,MT,MP];exact L9 m k l e x3 d c G T
 have M9:x0=e+x3+c+d:=by unfold e c d;linear_combination -CharTwo.two_eq_zero (R:=F)*(x1+x2+2*x3)
 have MM:x0+x7=d+e+c+b:=by unfold d e c b;linear_combination -CharTwo.two_eq_zero (R:=F)*(x1+x2+2*x3)
 have MN:x0+x6=c+d+a+b:=by unfold c d a b;linear_combination -CharTwo.two_eq_zero (R:=F)*(x1+x2+2*x3+x7)
 have gp:m*x0+k*(x0+x7)+l*(x0+x6)=0:=by
  rw[MN,MM,M9];exact L8 a b c d e x3 G T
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
  have h:x1+x2+x5+x6+u=P+a:=by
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
 exact L7 m k l P R x0 x1 x2 x3 x4 x5 x6 x7 u gp gr
omit [CharP F 2] in
theorem M6g (p:AZk F) (L m a b c x y z u v w:F) (q:ℤ)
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
def Har (s:Coeff F) (u:F):F:=
  (u^2*s.c^8+u^3*s.d^8+u^6*s.i^8+u^7*s.j^8)*(s.a^8+u*(s.b+1)^8+u^2*s.c^8+u^3*s.d^8)
   +(u^3*s.d^8+u^7*s.j^8)^2
def u8j (s:Coeff F) (u A:F):F:=A^24/(u^15*g s u^11)
def DE5 (s:Coeff F) (u A:F):F:=
  u8j s u A*((EYg s u)^3/(Har s u)^2)
theorem SM9 (s:Coeff F) (u A:F) (hu:u≠0) (hg:g s u≠0) (an:A≠0)
  (ns:∀ z:F,z^2≠u) (zero:CMr s u=0) (nz:EYg s u≠0):
  DE5 s u A≠0:=by
 obtain ⟨z,zt⟩:=Jsp s u hu ns zero
 have mn:Har s u≠0:=by
  intro hz
  obtain ⟨_,_,_,hk,hl⟩:=IA8 _ _ _ _ _ _ z zt
  unfold Har at hz
  rw[hz,zero_pow (by decide:2≠0),zero_mul] at hk hl
  have kz:=(pow_eq_zero_iff (by decide:3≠0)).mp hk
  have lz:=(pow_eq_zero_iff (by decide:3≠0)).mp hl
  apply nz
  dsimp only[EYg,EwA]
  rw[hz,kz,lz]
  simp only[zero_mul,add_zero]
 exact mul_ne_zero (div_ne_zero (pow_ne_zero 24 an)
  (mul_ne_zero (pow_ne_zero 15 hu) (pow_ne_zero 11 hg)))
  (div_ne_zero (pow_ne_zero 3 nz) (pow_ne_zero 2 mn))
end
section
def y7 (s:Coeff F) (u:F):F:=g3 (uoV s) u/u^4
def GA5 (u P Q R:F):=Q/u+R+P^2*(u⁻¹+P)
def GA6 (u P Q:F):=P*(u⁻¹+P)+Q
def GA7 (u P:F):=u⁻¹+P
def ulp (p:AZk F) (A u P Q R S T U V:F) (n:ℤ):Prop:=
 p.lb (A^24*((Q*S+R^2)*(GA5 u P Q R)^3)) n∧
 p.lb (A^24*((Q*V+R*U)*(GA6 u P Q)^3)) n∧
 p.lb (A^24*((T*V+U^2)*(GA7 u P)^3)) n
private theorem K4 (u g G H I:F) (hu:u≠0) (hg:g≠0):
  g^2*(g+u*G+u^2*H+u^3*I)+(g+u*G)^3=
   u^3*g^3*GA5 u (G/g) (H/g) (I/g)∧
  g^2*(g+u*G+u^2*H)+g*(g+u*G)^2=
   u^2*g^3*GA6 u (G/g) (H/g)∧
  g^2*(g+u*G)=u*g^3*GA7 u (G/g):=by
 unfold GA5 GA6 GA7
 refine ⟨?_,?_,?_⟩<;>field_simp
 ·linear_combination CharTwo.two_eq_zero (R:=F)*(g^3+2*g^2*u*G+g*u^2*G^2)
 ·linear_combination CharTwo.two_eq_zero (R:=F)*(g^2+g*u*G)
private theorem Mp (p:AZk F)
  (u g A a b c d e t G H I S T U V:F)
  (hu:u≠0) (hg:g≠0)
  (ha:a=u^2*H) (hb:b=u^3*I) (hc:c=u^4*S)
  (hd:d=u^5*T) (he:e=u^6*U) (ht:t=u^7*V)
  (hk:(a*d+b*c)^3=(a*c+b^2)^2*(a*t+b*e))
  (hl:(b*d+c^2)^3=(a*c+b^2)^2*(d*t+e^2))
  {n:ℤ} (h:ulp p A u (G/g) (H/g) (I/g) (S/g) (T/g) (U/g) (V/g) n):
  p.lb (A^24/(u^15*g^11)*(((a*c+b^2)*(g^2*(g+u*G+a+b)+(g+u*G)^3)+
   (a*d+b*c)*(g^2*(g+u*G+a)+g*(g+u*G)^2)+(b*d+c^2)*g^2*(g+u*G))^3/(a*c+b^2)^2)) n:=by
 rw[mul_assoc (b*d+c^2)]
 have heq:(a*c+b^2)^3=(a*c+b^2)^2*(a*c+b^2):=by ring
 refine M6g p _ _ _ _ _ _ _ _ _ _ _ _ heq hk hl ?_ ?_ ?_
 ·rw[ha,hb,hc,(K4 u g G H I hu hg).1]
  convert h.1 using 1
  field_simp
 ·rw[ha,hb,he,ht,(K4 u g G H I hu hg).2.1]
  convert h.2.1 using 1
  field_simp
 ·rw[hd,he,ht,(K4 u g G H I hu hg).2.2]
  convert h.2.2 using 1
  field_simp
theorem G2G (p:AZk F) (s:Coeff F) (u A:F) (hu:u≠0) (hg:g s u≠0)
  (ns:∀ z:F,z^2≠u) (zero:CMr s u=0)
  {n:ℤ} (h:ulp p A u (g1 s u/g s u) (g2 s u/g s u) (g3 s u/g s u)
   (y4 s u/g s u) (y5 s u/g s u) (y6 s u/g s u) (y7 s u/g s u) n):
  p.lb (DE5 s u A) n:=by
 obtain ⟨z,zt⟩:=Jsp s u hu ns zero
 obtain ⟨_,_,_,hk,hl⟩:=IA8 _ _ _ _ _ _ z zt
 have B:(s.b+1)^8=s.b^8+1:=by simpa using add_pow_char_pow s.b (1:F) 2 3
 have ga:s.a^8+u*(s.b+1)^8+u^2*s.c^8+u^3*s.d^8+u^4*s.e^8+u^5*s.h^8+
   u^6*s.i^8+u^7*s.j^8+u=g s u:=by
  rw[B]
  unfold g c0 c1 c2 c3
  linear_combination CharTwo.two_eq_zero (R:=F)*u
 have N2:u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u=u*g1 s u:=by
  rw[B]
  unfold g1 c1 c3
  linear_combination CharTwo.two_eq_zero (R:=F)*u
 dsimp only[DE5,u8j,EYg,Har,EwA]
 rw[ga,N2]
 refine Mp p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu hg ?_ ?_ ?_ ?_ ?_ ?_ hk hl h
 ·unfold g2 c2 c3;ring
 ·unfold g3 c3;ring
 ·rw[y4,mul_div_cancel₀ _ (pow_ne_zero 4 hu)]
  unfold g uoV c0 c1 c2 c3
  simp only[zero_pow (by decide:8≠0),mul_zero,add_zero]
 ·rw[show u^5=u*u^4 by ring,mul_assoc u (u^4),y5,mul_div_cancel₀ _ (pow_ne_zero 4 hu)]
  unfold g1 uoV c1 c3
  simp only[zero_pow (by decide:8≠0),mul_zero,add_zero]
  ring
 ·rw[show u^6=u^2*u^4 by ring,mul_assoc (u^2) (u^4),y6,mul_div_cancel₀ _ (pow_ne_zero 4 hu)]
  unfold g2 uoV c2 c3
  simp only[zero_pow (by decide:8≠0),mul_zero,add_zero]
  ring
 ·rw[show u^7=u^3*u^4 by ring,mul_assoc (u^3) (u^4),y7,mul_div_cancel₀ _ (pow_ne_zero 4 hu)]
  unfold g3 uoV c3
  simp only[zero_pow (by decide:8≠0),mul_zero,add_zero]
end
section
variable (s:Coeff F) (u:F) (d:AEP F)
def q7 (s:Coeff F) (u:F):F:=y7 (A8O s) u
theorem M66 (hu:u≠0):d.d1 (y5 s u)=0∧d.d1 (y6 s u)=d.d1 u*y7 s u:=by
 have ht:=pow_ne_zero 4 hu
 have e5:y5 s u*u^4=g1 (uoV s) u:=div_mul_cancel₀ _ ht
 have e6:y6 s u*u^4=g2 (uoV s) u:=div_mul_cancel₀ _ ht
 have e7:y7 s u*u^4=g3 (uoV s) u:=div_mul_cancel₀ _ ht
 have v:=congrArg d.d1 e5
 have w:=congrArg d.d1 e6
 rw[d.m1,(d.BSv u).1,mul_zero,zero_add,(F9z (uoV s) u d).1] at v
 rw[d.m1,(d.BSv u).1,mul_zero,zero_add,(F9z (uoV s) u d).2.2.1,←e7,←mul_assoc] at w
 exact ⟨(mul_eq_zero.mp v).resolve_right ht,mul_right_cancel₀ ht w⟩
theorem O3J (y:Coeff F) (du:d.d1 u≠0) (inv:g s u*g y u=1) (hu:u≠0):
  q7 s u*g y u+q6 s u*g1 y u+q5 s u*g2 y u+q4 s u*g3 y u+
   g3 s u*q4 y u+g2 s u*q5 y u+g1 s u*q6 y u+g s u*q7 y u=0:=by
 have w:=congrArg d.d1 (Jo5 s y u d du inv hu).2
 obtain ⟨s1,_,s3,_,s5,_⟩:=F9z s u d
 obtain ⟨r1,_,r3,_,r5,_⟩:=F9z y u d
 have h (z:Coeff F):d.d1 (q5 z u)=0∧d.d1 (q6 z u)=d.d1 u*q7 z u:=
  M66 (A8O z) u d hu
 simp only[map_zero,map_add,d.m1,s1,s3,s5,r1,r3,r5,(d.chain s u).1,(d.chain y u).1,
  (h s).1,(h s).2,(h y).1,(h y).2,(GAS s u d hu).1,(GAS y u d hu).1,
  zero_mul,mul_zero,add_zero,zero_add] at w
 apply mul_left_cancel₀ du
 linear_combination w
variable (J e:F) (p:AZk F)
theorem LWV (hu:u≠0) (he:e*u=J):
  let A:=e*d.d1 J+J*d.d1 e
  A^11*y7 s u=e^2*d.d1 (A^10*y6 s u):=by
 intro A
 have da:d.d1 (A^10)=0:=by rw[show A^10=(A^5)^2 by ring,d.sq1]
 rw[d.m1,da,zero_mul,add_zero,(M66 s u d hu).2]
 have aa:e^2*d.d1 u=A:=(uzI d J e u he).1
 linear_combination -A^10*(y7 s u)*aa
theorem Inj {t:F} (hc:B85 d t) (ht:t≠0)
  (htv:p.ord t=1∨p.ord t= -1) (hu:e*u=J) (un:u≠0) (hg:g s u≠0)
  {k r x:ℤ} (den:p.lb e k)
  (z:p.lb ((e*d.d1 J+J*d.d1 e)^10*y6 s u/g s u) r)
  (Kw:x≤2*k+r-p.ord t):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (A^11*y7 s u/g s u) x:=by
 have gv:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 have zg:=z.mul gv
 rw[div_mul_cancel₀ _ hg] at zg
 obtain ⟨r1,_,_,_⟩:=p.Brb d hc ht htv _ _ zg
 dsimp only
 rw[LWV s u d J e un hu]
 exact (((den.AEK 2 (by decide)).mul r1).div hg).weaken (by omega)
theorem M67 {t:F} (hc:B85 d t) (ht:t≠0)
  (htv:p.ord t=1) (hu:e*u=J) (un:u≠0)
  (den:p.lb e 0)
  (z:p.lb ((e*d.d1 J+J*d.d1 e)^10*y6 s u) 0):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (A^11*y7 s u) 0:=by
 have z1:=(p.umY d hc ht htv _ z).1
 dsimp only
 rw[LWV s u d J e un hu]
 exact ((den.AEK 2 (by decide)).mul z1).weaken (by decide)
end
section
variable (p:AZk F)
omit [CharP F 2]
theorem uoG {A x y:F} {m k:ℤ} {i:ℕ} (a:A≠0)
  (h:p.lb (A^i*x/y) m) (cost:k≤m-i*p.ord A):p.lb (x/y) k:=by
 have g:(A^i*x/y)/A^i=x/y:=by field_simp
 have r:=h.div (pow_ne_zero i a)
 rw[g,p.pow a] at r
 exact r.weaken cost
theorem HB9 {A x y:F} {m k:ℤ} (a:A≠0)
  (h:p.lb (A*x/y) m) (cost:k≤m-p.ord A):p.lb (x/y) k:=
 uoG p a (i:=1) (m:=m) (by rwa [pow_one]) (by omega)
theorem Jlx {A u P Q R S T U V:F} {x y z a b c e f g h w:ℤ}
  (hu:u≠0) (p1:p.lb P x) (q:p.lb Q y) (r:p.lb R z)
  (s:p.lb S a) (t:p.lb T b) (u6:p.lb U c) (u7:p.lb V e)
  (cc:p.lb (u⁻¹+P) f)
  (cost:g≤y-p.ord u∧g≤z∧g≤2*x+f∧h≤x+f∧h≤y∧
   w≤24*p.ord A+y+a+3*g∧w≤24*p.ord A+2*z+3*g∧
   w≤24*p.ord A+y+e+3*h∧w≤24*p.ord A+z+c+3*h∧
   w≤24*p.ord A+b+e+3*f∧w≤24*p.ord A+2*c+3*f):
  ulp p A u P Q R S T U V w:=by
 obtain ⟨l1,l2,l3,l4,l5,h1,h2,h3,h4,h5,h6⟩:=cost
 have fa:p.lb (GA5 u P Q R) g:=
  (((q.div hu).weaken l1).add (r.weaken l2)).add (((p1.AEK 2 (by decide)).mul cc).weaken l3)
 have fb:p.lb (GA6 u P Q) h:=((p1.mul cc).weaken l4).add (q.weaken l5)
 have fc:p.lb (GA7 u P) f:=cc
 have al:p.lb (A^24) (24*p.ord A):=AZk.lb.AEK (p:=p) (x:=A) (m:=p.ord A) (Or.inr (le_refl _)) 24 (by decide)
 refine ⟨?_,?_,?_⟩
 ·have m:=((q.mul s).weaken (m:=w-24*p.ord A-3*g) (by omega)).add ((r.AEK 2 (by decide)).weaken (by omega))
  exact (al.mul (m.mul (fa.AEK 3 (by decide)))).weaken (by omega)
 ·have m:=((q.mul u7).weaken (m:=w-24*p.ord A-3*h) (by omega)).add ((r.mul u6).weaken (by omega))
  exact (al.mul (m.mul (fb.AEK 3 (by decide)))).weaken (by omega)
 ·have m:=((t.mul u7).weaken (m:=w-24*p.ord A-3*f) (by omega)).add ((u6.AEK 2 (by decide)).weaken (by omega))
  exact (al.mul (m.mul (fc.AEK 3 (by decide)))).weaken (by omega)
theorem IB0 {u:F} (un:u≠0) {q:ℤ} (c:q≤ -p.ord u):p.lb u⁻¹ q:=by
 rw[←one_div]
 have h:p.lb (1:F) 0:=Or.inr (CG5 p).ge
 exact (h.div un).weaken (by omega)
variable (s:Coeff F) (u A:F)
theorem M1K (hu:u≠0) (an:A≠0)
  {P d:ℤ} (a: -P≤p.ord A) (uo:p.ord u≤0) (de:d≤0)
  (h1:p.lb (t1 s u A) (-P)) (h2:p.lb (t2 s u A) (-3*P)) (h3:p.lb (t3 s u A) (-4*P))
  (h4:p.lb (A^7*y4 s u/g s u) (-7*P+d)) (h5:p.lb (A^8*y5 s u/g s u) (-8*P+d))
  (h6:p.lb (A^10*y6 s u/g s u) (-10*P+d)) (h7:p.lb (A^11*y7 s u/g s u) (-11*P+d)):
  ulp p A u (g1 s u/g s u) (g2 s u/g s u) (g3 s u/g s u)
   (y4 s u/g s u) (y5 s u/g s u) (y6 s u/g s u) (y7 s u/g s u) (-24*P+2*d):=by
 let k:=P+p.ord A
 have hk:0≤k:=by unfold k;omega
 unfold t1 at h1
 unfold t2 at h2
 unfold t3 at h3
 have x:=HB9 p an h1 (k:= -k) (by unfold k;omega)
 apply Jlx p (g:= -4*k) (h:= -3*k) hu x
  (uoG p an h2 (k:= -3*k) (by unfold k;omega))
  (uoG p an h3 (k:= -4*k) (by unfold k;omega))
  (uoG p an h4 (k:= -7*k+d) (by unfold k;omega))
  (uoG p an h5 (k:= -8*k+d) (by unfold k;omega))
  (uoG p an h6 (k:= -10*k+d) (by unfold k;omega))
  (uoG p an h7 (k:= -11*k+d) (by unfold k;omega))
  ((IB0 p hu (q:= -k) (by omega)).add x)
 unfold k
 omega
theorem SQk (hu:u≠0) (an:A≠0)
  {m d:ℤ} (a:m-1≤p.ord A) (hm:2≤m) (uo:p.ord u≤m)
  (h1:p.lb (t1 s u A) (-1)) (h2:p.lb (t2 s u A) (d-1)) (h3:p.lb (t3 s u A) (d-2))
  (h4:p.lb (A^7*y4 s u/g s u) (d-1)) (h5:p.lb (A^8*y5 s u/g s u) (d-2))
  (h6:p.lb (A^10*y6 s u/g s u) (d-2)) (h7:p.lb (A^11*y7 s u/g s u) (d-3))
  (cc:p.lb (u⁻¹+g1 s u/g s u) (d-p.ord A-1)):
  ulp p A u (g1 s u/g s u) (g2 s u/g s u) (g3 s u/g s u)
   (y4 s u/g s u) (y5 s u/g s u) (y6 s u/g s u) (y7 s u/g s u) (5*d-6):=by
 unfold t1 at h1
 unfold t2 at h2
 unfold t3 at h3
 apply Jlx p (g:=d-4*p.ord A-2) (h:=d-3*p.ord A-1) hu
  (HB9 p an h1 (k:= -p.ord A-1) (by omega))
  (uoG p an h2 (k:=d-3*p.ord A-1) (by omega))
  (uoG p an h3 (k:=d-4*p.ord A-2) (by omega))
  (uoG p an h4 (k:=d-7*p.ord A-1) (by omega))
  (uoG p an h5 (k:=d-8*p.ord A-2) (by omega))
  (uoG p an h6 (k:=d-10*p.ord A-2) (by omega))
  (uoG p an h7 (k:=d-11*p.ord A-3) (by omega)) cc
 omega
end
section
def G2p (P Q R S T U V x y:F):F:=P^2*S+P^2*x+Q^3+Q*S+Q*x+R^2
def G2q (P Q R S T U V x y:F):F:=P^5*S+P^4*T+P^3*Q^3+P^3*U+P^2*Q^2*R+P^2*Q*T+P^2*R*S+P^2*V+P*Q*R^2+Q*V+R^3+R*U
def G2r (P Q R S T U V x y:F):F:=P^7*y+P^5*V+P^4*R*y+P^4*S^2+P^3*Q^2*T+P^3*R^3+P^2*R*V+P^2*T^2+P^2*T*y+P*Q^4*R+P*Q^2*V+P*R^2*T+P*R^2*y+Q^6+Q^2*R*T+Q^2*R*y+R^4+T*V+U^2+V*y
theorem SPe (a b c d e f g P Q R S T U V x y:F)
  (a1:a=P) (a2:b=P^2+Q) (a3:c=P^3+R)
  (a4:d=P^4+P^2*Q+Q^2+S)
  (a5:e+d*P+c*Q+b*R+a*S+T=0)
  (a6:f+e*P+d*Q+c*R+b*S+a*T+U=0)
  (a7:g+f*P+e*Q+d*R+c*S+b*T+a*U+V=0):
  b*(d+x)+c^2=G2p P Q R S T U V x y∧
  b*g+c*f=G2q P Q R S T U V x y∧
  (e+y)*g+f^2=G2r P Q R S T U V x y:=by
 subst a b c d
 have a5':e=P^5+P^2*R+P*Q^2+T:=by
  linear_combination a5-CharTwo.two_eq_zero (R:=F)*(P^5+P^3*Q+P^2*R+P*Q^2+P*S+Q*R+T)
 subst e
 have a6':f=P^6+P^4*Q+P^2*S+Q^3+R^2+U:=by
  linear_combination a6-CharTwo.two_eq_zero (R:=F)*(P^6+P^4*Q+P^3*R+P^2*Q^2+P^2*S+P*T+Q^3+Q*S+R^2+U)
 subst f
 have N8:g=P^7+P^4*R+P^2*T+P*R^2+Q^2*R+V:=by
  linear_combination a7-CharTwo.two_eq_zero (R:=F)*(P^7+P^5*Q+P^4*R+P^3*S+P^2*Q*R+P^2*T+P*Q^3+P*R^2+P*U+Q^2*R+Q*T+R*S+V)
 subst g
 refine ⟨?_,?_,?_⟩
 ·unfold G2p
  linear_combination CharTwo.two_eq_zero (R:=F)*(P^6+P^4*Q+P^3*R+P^2*Q^2)
 ·unfold G2q
  linear_combination CharTwo.two_eq_zero (R:=F)*(P^9+P^7*Q+P^6*R+P^4*Q*R+P^3*R^2+Q^3*R)
 ·unfold G2r
  linear_combination CharTwo.two_eq_zero (R:=F)*(P^12+P^10*Q+P^9*R+P^8*Q^2+P^8*S+P^7*T+P^6*Q^3+P^6*Q*S+2*P^6*R^2+P^6*U+P^5*Q^2*R+P^4*Q^4+P^4*Q*R^2+P^4*Q*U+P^4*R*T+P^2*Q^3*S+P^2*Q^2*R^2+P^2*R^2*S+P^2*S*U+Q^3*R^2+Q^3*U+R^2*U)
theorem SMt (u a b c P Q R:F) (hu:u≠0)
  (a1:a=P) (a2:b=P^2+Q) (a3:c=P^3+R):
  GA5 u a b c=Q/u+R∧GA6 u a b=P/u+Q∧GA7 u a=u⁻¹+P:=by
 subst a b c
 unfold GA5 GA6 GA7
 refine ⟨?_,?_,rfl⟩<;>field_simp
 ·linear_combination CharTwo.two_eq_zero (R:=F)*(P^2+u*P^3)
 ·linear_combination CharTwo.two_eq_zero (R:=F)*(u*P^2)
end
section
omit [CharP F 2] in
theorem SMr (p:AZk F) (u P Q R S T U V x y A:F)
  {k:ℤ} (hu:u≠0) (uo:p.ord u=0) (aa:0≤p.ord A) (hk:0≤k)
  (hP:p.lb P (-k-p.ord A))
  (hQ:p.lb Q (-k-3*p.ord A))
  (hR:p.lb R (-k-4*p.ord A))
  (hS:p.lb S (-k-7*p.ord A))
  (hT:p.lb T (-k-8*p.ord A))
  (hU:p.lb U (-k-10*p.ord A))
  (hV:p.lb V (-k-11*p.ord A))
  (hx:p.lb x k) (hy:p.lb y k):
  p.lb (A^24*(G2p P Q R S T U V x y*(Q/u+R)^3)) (-9*k)∧
  p.lb (A^24*(G2q P Q R S T U V x y*(P/u+Q)^3)) (-9*k)∧
  p.lb (A^24*(G2r P Q R S T U V x y*(u⁻¹+P)^3)) (-9*k):=by
 have P₁:=((hQ.div hu).weaken (m:= -k-4*p.ord A) (by omega)).add hR
 have P₂:=((hP.div hu).weaken (m:= -k-3*p.ord A) (by omega)).add hQ
 have M8:=(IB0 p hu (q:= -k-p.ord A) (by omega)).add hP
 have N1:p.lb A (p.ord A):=Or.inr (le_refl _)
 have ah:=N1.AEK 24 (by decide)
 refine ⟨?_,?_,?_⟩
 ·have m:p.lb (G2p P Q R S T U V x y) (-6*k-10*p.ord A):=by
   unfold G2p
   have t0:=((hP.AEK 2 (by decide)).mul hS).weaken (m:= -6*k-10*p.ord A) (by omega)
   have t1:=((hP.AEK 2 (by decide)).mul hx).weaken (m:= -6*k-10*p.ord A) (by omega)
   have t2:=(hQ.AEK 3 (by decide)).weaken (m:= -6*k-10*p.ord A) (by omega)
   have t3:=(hQ.mul hS).weaken (m:= -6*k-10*p.ord A) (by omega)
   have t4:=(hQ.mul hx).weaken (m:= -6*k-10*p.ord A) (by omega)
   have t5:=(hR.AEK 2 (by decide)).weaken (m:= -6*k-10*p.ord A) (by omega)
   exact (((((t0.add t1).add t2).add t3).add t4).add t5)
  exact (ah.mul (m.mul (P₁.AEK 3 (by decide)))).weaken (by omega)
 ·have m:p.lb (G2q P Q R S T U V x y) (-6*k-14*p.ord A):=by
   unfold G2q
   have t0:=((hP.AEK 5 (by decide)).mul hS).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t1:=((hP.AEK 4 (by decide)).mul hT).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t2:=((hP.AEK 3 (by decide)).mul (hQ.AEK 3 (by decide))).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t3:=((hP.AEK 3 (by decide)).mul hU).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t4:=(((hP.AEK 2 (by decide)).mul (hQ.AEK 2 (by decide))).mul hR).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t5:=(((hP.AEK 2 (by decide)).mul hQ).mul hT).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t6:=(((hP.AEK 2 (by decide)).mul hR).mul hS).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t7:=((hP.AEK 2 (by decide)).mul hV).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t8:=((hP.mul hQ).mul (hR.AEK 2 (by decide))).weaken (m:= -6*k-14*p.ord A) (by omega)
   have t9:=(hQ.mul hV).weaken (m:= -6*k-14*p.ord A) (by omega)
   have Sr:=(hR.AEK 3 (by decide)).weaken (m:= -6*k-14*p.ord A) (by omega)
   have Yk:=(hR.mul hU).weaken (m:= -6*k-14*p.ord A) (by omega)
   exact (((((((((((t0.add t1).add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9).add Sr).add Yk)
  exact (ah.mul (m.mul (P₂.AEK 3 (by decide)))).weaken (by omega)
 ·have m:p.lb (G2r P Q R S T U V x y) (-6*k-20*p.ord A):=by
   unfold G2r
   have t0:=((hP.AEK 7 (by decide)).mul hy).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t1:=((hP.AEK 5 (by decide)).mul hV).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t2:=(((hP.AEK 4 (by decide)).mul hR).mul hy).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t3:=((hP.AEK 4 (by decide)).mul (hS.AEK 2 (by decide))).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t4:=(((hP.AEK 3 (by decide)).mul (hQ.AEK 2 (by decide))).mul hT).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t5:=((hP.AEK 3 (by decide)).mul (hR.AEK 3 (by decide))).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t6:=(((hP.AEK 2 (by decide)).mul hR).mul hV).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t7:=((hP.AEK 2 (by decide)).mul (hT.AEK 2 (by decide))).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t8:=(((hP.AEK 2 (by decide)).mul hT).mul hy).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t9:=((hP.mul (hQ.AEK 4 (by decide))).mul hR).weaken (m:= -6*k-20*p.ord A) (by omega)
   have Sr:=((hP.mul (hQ.AEK 2 (by decide))).mul hV).weaken (m:= -6*k-20*p.ord A) (by omega)
   have Yk:=((hP.mul (hR.AEK 2 (by decide))).mul hT).weaken (m:= -6*k-20*p.ord A) (by omega)
   have VG:=((hP.mul (hR.AEK 2 (by decide))).mul hy).weaken (m:= -6*k-20*p.ord A) (by omega)
   have Ry:=(hQ.AEK 6 (by decide)).weaken (m:= -6*k-20*p.ord A) (by omega)
   have oT:=(((hQ.AEK 2 (by decide)).mul hR).mul hT).weaken (m:= -6*k-20*p.ord A) (by omega)
   have XH:=(((hQ.AEK 2 (by decide)).mul hR).mul hy).weaken (m:= -6*k-20*p.ord A) (by omega)
   have V7:=(hR.AEK 4 (by decide)).weaken (m:= -6*k-20*p.ord A) (by omega)
   have tC:=(hT.mul hV).weaken (m:= -6*k-20*p.ord A) (by omega)
   have tU:=(hU.AEK 2 (by decide)).weaken (m:= -6*k-20*p.ord A) (by omega)
   have t19:=(hV.mul hy).weaken (m:= -6*k-20*p.ord A) (by omega)
   exact (((((((((((((((((((t0.add t1).add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9).add Sr).add Yk).add VG).add Ry).add oT).add XH).add V7).add tC).add tU).add t19)
  exact (ah.mul (m.mul (M8.AEK 3 (by decide)))).weaken (by omega)
end
section
variable (s y:Coeff F) (u:F) (d:AEP F)
private theorem L6:
  y4 s u=q4 s u+u/u^4∧y5 s u=q5 s u+1/u^4:=by
 unfold q4 q5 y4 y5 uoV A8O g g1 c0 c1 c2 c3
 simp only[add_assoc _ (1:F) 1,CharTwo.add_self_eq_zero,add_zero,
  show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3,
  zero_pow (by decide:8≠0),mul_zero,add_zero]
 constructor<;>ring
theorem SMs (du:d.d1 u≠0) (inv:g s u*g y u=1)
  (hu:u≠0) (hs:g s u≠0) (hy:g y u≠0)
  (p:AZk F) (A:F) (an:A≠0)
  {k:ℤ} (uo:p.ord u=0) (aa:0≤p.ord A) (hk:0≤k) (go:p.ord (g s u)= -k)
  (h1:p.lb (t1 y u A) (-k))
  (h2:p.lb (t2 y u A) (-k))
  (h3:p.lb (t3 y u A) (-k))
  (h4:p.lb (A^7*q4 y u/g y u) (-k))
  (h5:p.lb (A^8*q5 y u/g y u) (-k))
  (h6:p.lb (A^10*q6 y u/g y u) (-k))
  (h7:p.lb (A^11*q7 y u/g y u) (-k)):
  ulp p A u (g1 s u/g s u) (g2 s u/g s u) (g3 s u/g s u)
   (y4 s u/g s u) (y5 s u/g s u) (y6 s u/g s u) (y7 s u/g s u) (-9*k):=by
 obtain ⟨a,b,c,e⟩:=IcA s y u d du inv hs hy
 obtain ⟨v,w⟩:=Jo5 s y u d du inv hu
 have z:=O3J s u d y du inv hu
 have h4':q4 s u/g s u=(g1 y u/g y u)^4+(g1 y u/g y u)^2*(g2 y u/g y u)+
   (g2 y u/g y u)^2+q4 y u/g y u:=by
  rw[Euh _ _ hu,Euh _ _ hu]
  rw[add_div,add_div,div_right_comm (g s u),div_right_comm (g y u),div_self hs,div_self hy]
  linear_combination e
 have mid:=SMt u _ _ _ _ _ _ hu a b c
 have high:=SPe _ _ _ _ (q5 s u/g s u) (q6 s u/g s u) (q7 s u/g s u)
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
   CG5,p.pow hu,uo,go]
  omega
 unfold ulp
 rw[mid.1,mid.2.1,mid.2.2,(L6 s u).1,(L6 s u).2,add_div,add_div,f6,f7,high.1,high.2.1,high.2.2]
 unfold t1 at h1
 unfold t2 at h2
 unfold t3 at h3
 exact SMr p u _ _ _ _ _ _ _ _ _ A hu uo aa hk
  (HB9 p an h1 (by omega)) (uoG p an h2 (by omega))
  (uoG p an h3 (by omega)) (uoG p an h4 (by omega))
  (uoG p an h5 (by omega)) (uoG p an h6 (by omega))
  (uoG p an h7 (by omega)) xy yy
end
section
variable (s:Coeff F) (u:F) (d:AEP F) (J e:F) (p:AZk F)
section
theorem SUj {t:F} (hc:B85 d t) (ht:t≠0) (htv:p.ord t=1)
  (hu:e*u=J) (un:u≠0) (du:d.d1 u≠0) (hg:g s u≠0)
  (ns:∀ z:F,z^2≠u) (us:p.ord u=0)
  (zero:CMr s u=0) (an:e*d.d1 J+J*d.d1 e≠0)
  (a:p.lb (e*d.d1 J+J*d.d1 e) 0) (b:p.lb (Bzm d J e) 0)
  (c:p.lb (CUH d J e) 0) (r:p.lb (DAS d J e) 0) (den:p.lb e 0)
  {k:ℤ} (go:p.ord (g s u)= -k):
  p.lb (DE5 s u (e*d.d1 J+J*d.d1 e)) (if k≤0 then 11*k else -9*k):=by
 let A:=e*d.d1 J+J*d.d1 e
 have aa:0≤p.ord A:=a.resolve_left an
 have an0:A≠0:=an
 have v4:=p.pow un 4
 have a7:=(a.AEK 7 (by decide)).weaken (m:=0) (by decide)
 by_cases h:k≤0
 ·rw[ite_eq_left h]
  have gv:p.lb (g s u) 0:=Or.inr (by omega)
  have uv:p.lb u 0:=Or.inr us.ge
  obtain ⟨r1,r2,r3,r4⟩:=p.umY d hc ht htv _ gv
  obtain ⟨l1,l2,l3,l4⟩:=B03 s u d J e p hu hg a b c r den r1 r2 r3 r4
   (BVu:=k) (BLa:=k) (BUM:=k) (BZh:=k) (by omega)
  have t4v:p.lb (A^7*g4 s u) 0:=
   Ha8 p hg go (l4.weaken (by omega))
  have Z:p.lb (A^7*y4 s u) 0:=by
   rw[HhD s u un,mul_add]
   exact t4v.add ((a7.mul ((gv.add uv).div (pow_ne_zero 4 un))).weaken (by omega))
  obtain ⟨Y5,Y6⟩:=ID8 p s u d J e hc ht htv hu un a b den Z
  have Y7:=M67 s u d J e p hc ht htv hu un den Y6
  apply G2G p s u A un hg ns zero
  unfold t1 at l1
  unfold t2 at l2
  unfold t3 at l3
  have x:=HB9 p an0 l1 (k:=k-p.ord A) (by omega)
  apply Jlx p (g:=3*k-4*p.ord A) (h:=2*k-3*p.ord A) un x
   (uoG p an0 l2 (k:=k-3*p.ord A) (by omega))
   (uoG p an0 l3 (k:=k-4*p.ord A) (by omega))
   (uoG p an0 (Z.div hg) (k:=k-7*p.ord A) (by omega))
   (uoG p an0 (Y5.div hg) (k:=k-8*p.ord A) (by omega))
   (uoG p an0 (Y6.div hg) (k:=k-10*p.ord A) (by omega))
   (uoG p an0 (Y7.div hg) (k:=k-11*p.ord A) (by omega))
   ((IB0 p un (q:=k-p.ord A) (by omega)).add x)
  omega
 rw[ite_eq_right h]
 obtain ⟨y,iy⟩:=u1z (u4r hc.split ns) (g s u)⁻¹
 have yn:g y u≠0:=by rw[←iy];exact inv_ne_zero hg
 have inv:g s u*g y u=1:=by rw[←iy,mul_inv_cancel₀ hg]
 have yo:p.ord (g y u)=k:=by
  have:=p.mul hg yn
  rw[inv,CG5] at this
  omega
 have yh:p.lb (g y u) 0:=Or.inr (by omega)
 obtain ⟨r1,r2,r3,r4⟩:=p.umY d hc ht htv _ yh
 obtain ⟨l1,l2,l3,l4⟩:=B03 y u d J e p hu yn a b c r den r1 r2 r3 r4
  (BVu:= -k) (BLa:= -k) (BUM:= -k) (BZh:= -k) (by omega)
 have t4v:p.lb (A^7*g4 y u) 0:=Ha8 p yn yo l4
 have Z:p.lb (A^7*y4 (A8O y) u) 0:=by
  change p.lb (A^7*q4 y u) 0
  rw[Euh y u un,mul_add]
  exact t4v.add ((a7.mul (yh.div (pow_ne_zero 4 un))).weaken (by omega))
 obtain ⟨Y5,Y6⟩:=ID8 p (A8O y) u d J e hc ht htv hu un a b den Z
 have Y7:=M67 (A8O y) u d J e p hc ht htv hu un den Y6
 apply G2G p s u A un hg ns zero
 exact SMs s y u d du inv un hg yn p A an us aa (by omega) go l1 l2 l3
  ((Z.div yn).weaken (by omega)) ((Y5.div yn).weaken (by omega))
  ((Y6.div yn).weaken (by omega)) ((Y7.div yn).weaken (by omega))
end
section
theorem R9k {t:F} (hc:B85 d t) (ht:t≠0) (htv:p.ord t=1)
  (hu:e*u=J) (un:u≠0) (hg:g s u≠0)
  (ns:∀ z:F,z^2≠u) (zero:CMr s u=0) (an:e*d.d1 J+J*d.d1 e≠0)
  {z:ℤ} (hz:1≤z) (eo:p.ord e=z) (uo:p.ord u= -z)
  (a:p.lb (e*d.d1 J+J*d.d1 e) 0)
  (b:p.lb (Bzm d J e) 0) (c:p.lb (CUH d J e) 0) (r:p.lb (DAS d J e) 0):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (DE5 s u A) (2*min 0 (p.ord (u/g s u))):=by
 let A:=e*d.d1 J+J*d.d1 e
 let l:=min 0 (p.ord (u/g s u))
 have hl:l≤0:=min_le_left _ _
 have den:p.lb e z:=Or.inr eo.ge
 have gv:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain ⟨a1,a2,a3,a4⟩:=p.Brb d hc ht (Or.inl htv) _ _ gv
 obtain ⟨q1,q2,q3,q4⟩:=B03 s u d J e p hu hg a b c r den a1 a2 a3 a4
  (BVu:=0) (BLa:=0) (BUM:=0) (BZh:=0) (by omega)
 have one:p.lb (1:F) l:=Or.inr (by rw[CG5];exact hl)
 have fv:p.lb (u/g s u) l:=Or.inr (min_le_right _ _)
 have z4:p.lb (A^7*y4 s u/g s u) l:=by
  rw[F9o _ _ _ un hg]
  exact (q4.weaken hl).add ((((a.AEK 3 (by decide)).mul
   ((a.div un).AEK 4 (by decide))).mul (one.add fv)).weaken (by omega))
 obtain ⟨y5,y6⟩:=EsM s u d J e p hc ht (Or.inl htv) hu un hg a b den z4
  (x:=l) (y:=l) (by omega)
 have y7:=Inj s u d J e p hc ht (Or.inl htv) hu un hg den y6 (x:=l) (by omega)
 apply G2G p s u A un hg ns zero
 have b0:=M1K p s u A un an (P:=0) (d:=l) (by simpa using a.resolve_left an)
  (by omega) hl q1 q2 q3 (by simpa using z4) (by simpa using y5) (by simpa using y6) (by simpa using y7)
 simpa only [mul_zero,zero_add] using b0
theorem SKH {t:F} (hc:B85 d t) (ht:t≠0) (htv:p.ord t= -1)
  (hu:e*u=J) (un:u≠0) (hg:g s u≠0)
  (ns:∀ z:F,z^2≠u) (zero:CMr s u=0) (an:e*d.d1 J+J*d.d1 e≠0) (u0:p.ord u≤0) {P z:ℤ}
  (hz:2*z≤P) (_z0:0≤z) (den:p.lb e (-z))
  (a:p.lb (e*d.d1 J+J*d.d1 e) (-P)) (b:p.lb (e*d.d2 J+J*d.d2 e) (-P))
  (c:p.lb (e*d.d3 J+J*d.d3 e) (-P)) (r:p.lb (e*d.d4 J+J*d.d4 e) (-P)):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (DE5 s u A) (-24*P):=by
 obtain ⟨e1,e2,e3,_⟩:=p.Brb d hc ht (Or.inr htv) e (-z) den
 obtain ⟨B,C,D⟩:=p.DZs d den (e1.weaken (by omega)) (e2.weaken (by omega))
  (e3.weaken (by omega)) a b c r
 have g0:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain ⟨g1',g2',g3',g4'⟩:=p.Brb d hc ht (Or.inr htv) _ _ g0
 obtain ⟨q1,q2,q3,q4⟩:=B03 s u d J e p hu hg a B C D den g1' g2' g3' g4'
  (BVu:= -P) (BLa:= -3*P) (BUM:= -4*P) (BZh:= -7*P) (by omega)
 let A:=e*d.d1 J+J*d.d1 e
 let l:ℤ:=0
 have hl:l≤0:=le_rfl
 have z4:p.lb (A^7*y4 s u/g s u) (-7*P+l):=by
  let w:=A^7*y4 s u/g s u
  by_cases hn:w=0
  ·exact Or.inl hn
  right
  change -7*P+0≤p.ord w
  by_contra! KG
  let m:=p.ord w
  have mw:p.lb w m:=Or.inr le_rfl
  obtain ⟨b5,b6⟩:=EsM s u d J e p hc ht (Or.inr htv) hu un hg a B den mw
   (x:=m-P) (y:=m-3*P) (by omega)
  have hh:=M4D s u A hg
  simp only [B1Y,zero,mul_zero,zero_div] at hh
  have hw:w^3=A*t2 s u A*w*(A^10*y6 s u/g s u)+
    A^2*t2 s u A*(A^8*y5 s u/g s u)^2+A^3*(t3 s u A)^2*(A^10*y6 s u/g s u):=by
   unfold w
   linear_combination hh+CharTwo.two_eq_zero (R:=F)*(A^7*y4 s u/g s u)^3
  have RA:p.lb (w^3) (2*m-7*P):=by
   rw[hw]
   refine AZk.lb.add (AZk.lb.add ?_ ?_) ?_
   ·exact (((a.mul q2).mul mw).mul b6).weaken (by omega)
   ·exact (((a.AEK 2 (by decide)).mul q2).mul (b5.AEK 2 (by decide))).weaken (by omega)
   ·exact (((a.AEK 3 (by decide)).mul (q3.AEK 2 (by decide))).mul b6).weaken (by omega)
  have AdN:=RA.resolve_left (pow_ne_zero 3 hn)
  rw[p.pow hn] at AdN
  omega
 obtain ⟨y5,y6⟩:=EsM s u d J e p hc ht (Or.inr htv) hu un hg a B den z4
  (x:= -8*P+l) (y:= -10*P+l) (by omega)
 have y7:=Inj s u d J e p hc ht (Or.inr htv) hu un hg den y6 (x:= -11*P+l) (by omega)
 apply G2G p s u A un hg ns zero
 simpa only [l,mul_zero,add_zero] using M1K p s u A un an (P:=P) (d:=l) (a.resolve_left an) u0 hl q1 q2 q3 z4 y5 y6 y7
theorem SQg {t:F} (hc:B85 d t) (ht:t≠0) (htv:p.ord t=1)
  (hu:e*u=J) (un:u≠0) (hg:g s u≠0)
  (ns:∀ z:F,z^2≠u) (zero:CMr s u=0) (an:e*d.d1 J+J*d.d1 e≠0)
  {f:F} (hf:u/g s u=f) (hp:f+1≠0)
  {m z:ℤ} (hm:2≤m) (hz:0≤z) (eo:p.ord e=z) (uo:p.ord u=m-z)
  (am:m-1≤p.ord (e*d.d1 J+J*d.d1 e))
  (b:p.lb (Bzm d J e) 0) (c:p.lb (CUH d J e) 0) (r:p.lb (DAS d J e) 0):
  let A:=e*d.d1 J+J*d.d1 e
  p.lb (DE5 s u A) (5*p.ord (f+1)-6):=by
 let A:=e*d.d1 J+J*d.d1 e
 let w:=A8O s
 have ratio:g w u/g s u=f+1:=by rw[C6b,add_div,div_self hg,hf,add_comm]
 have hw:g w u≠0:=by
  intro hn
  rw[hn,zero_div] at ratio
  exact hp ratio.symm
 have ac:p.lb A (m-1):=Or.inr am
 have den:p.lb e z:=Or.inr eo.ge
 have gv:p.lb (g w u) (p.ord (g w u)):=Or.inr (le_refl _)
 obtain ⟨a1,a2,a3,a4⟩:=p.Brb d hc ht (Or.inl htv) _ _ gv
 obtain ⟨q1,q2,q3,q4⟩:=B03 w u d J e p hu hw ac b c r den a1 a2 a3 a4
  (BVu:= -1) (BLa:= -1) (BUM:= -2) (BZh:= -1) (by omega)
 have Bur:p.lb (g w u/g s u) (p.ord (f+1)):=Or.inr (by rw[ratio])
 have t2s:p.lb (t2 s u A) (p.ord (f+1)-1):=by
  have eq:t2 s u A=t2 w u A*(g w u/g s u):=by
   unfold t2
   rw[←mul_div_assoc,div_mul_cancel₀ _ hw]
   rfl
  rw[eq]
  exact (q2.mul Bur).weaken (by omega)
 have t3s:p.lb (t3 s u A) (p.ord (f+1)-2):=by
  have eq:t3 s u A=t3 w u A*(g w u/g s u):=by
   unfold t3
   rw[←mul_div_assoc,div_mul_cancel₀ _ hw]
   rfl
  rw[eq]
  exact (q3.mul Bur).weaken (by omega)
 have z4:p.lb (A^7*y4 s u/g s u) (p.ord (f+1)-1):=by
  rw[F9o _ _ _ un hg,hf,add_comm (1:F)]
  have eq:t4 s u A=t4 w u A*(g w u/g s u):=by
   unfold t4
   rw[←mul_div_assoc,div_mul_cancel₀ _ hw]
   rfl
  have ro:=congrArg p.ord ratio
  rw[eq,←ratio]
  exact ((q4.mul Bur).weaken (by omega)).add
   ((((ac.AEK 3 (by decide)).mul ((ac.div un).AEK 4 (by decide))).mul Bur).weaken (by omega))
 obtain ⟨y5,y6⟩:=EsM s u d J e p hc ht (Or.inl htv) hu un hg ac b den z4
  (x:=p.ord (f+1)-2) (y:=p.ord (f+1)-2) (by omega)
 have y7:=Inj s u d J e p hc ht (Or.inl htv) hu un hg den y6 (x:=p.ord (f+1)-3) (by omega)
 have gs:p.lb (g s u) (p.ord (g s u)):=Or.inr (le_refl _)
 obtain ⟨s1,s2,s3,s4⟩:=p.Brb d hc ht (Or.inl htv) _ _ gs
 have N7:=(B03 s u d J e p hu hg ac b c r den s1 s2 s3 s4
  (BVu:= -1) (BLa:= -1) (BUM:= -2) (BZh:= -1) (by omega)).1
 have shift:u⁻¹+g1 s u/g s u=(u⁻¹+g1 w u/g w u)*(g w u/g s u):=by
  have gh:g1 w u=g1 s u+1:=by
   unfold w A8O g1 c1 c3
   rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
   ring
  field_simp
  rw[gh,show g w u=g s u+u from C6b s u]
  linear_combination -CharTwo.two_eq_zero (R:=F)*u
 have cc:p.lb (u⁻¹+g1 s u/g s u) (p.ord (f+1)-p.ord A-1):=by
  rw[shift]
  unfold t1 at q1
  have ha:m-1≤p.ord A:=am
  have h:=HB9 p an q1 (k:= -p.ord A-1) (by unfold A;omega)
  exact (((IB0 p un (q:= -p.ord A-1) (by omega)).add h).mul Bur).weaken (by omega)
 apply G2G p s u A un hg ns zero
 exact SQk p s u A un an am hm (by omega) N7 t2s t3s z4 y5 y6 y7 cc
end
end
end
end ProximityPrize.SubmissionBinaryLower.FifthJet.ABt
end UnitPDCGlobal47

section UnitGroupOfJPNative45
section
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.ABt
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
section
def EOR (x0 x1 x2 x3 x4 _x5 x6 x7:F):F:=
 x0*x0*x0+x0*x0*x4+x0*x1*x1+x0*x2*x4+x0*x2*x6+x0*x3*x3+x0*x4*x6+x1*x1*x2+x1*x1*x4+x1*x1*x6+x2*x2*x2+x2*x2*x6+x2*x4*x6+x2*x7*x7+x3*x3*x6+x4*x7*x7
def Efx (x0 x1 x2 x3 x4 x5 x6 x7:F):F:=
 x0*x0*x0+x0*x0*x2+x0*x0*x4+x0*x0*x6+x0*x1*x1+x0*x3*x5+x0*x3*x7+x0*x5*x7+x0*x6*x6+x1*x1*x4+x1*x2*x5+x1*x2*x7+x1*x3*x4+x1*x3*x6+x1*x4*x7+x1*x5*x6+x2*x2*x4+x2*x2*x6+x2*x5*x7+x2*x6*x6+x2*x7*x7+x3*x4*x7+x3*x5*x6+x6*x7*x7
def Dtc (x0 x1 x2 x3 _x4 _x5 x6 x7:F):F:=
 x0*x3+x0*x7+x1*x2+x1*x6+x2*x7+x3*x6
private lemma LR (p a3 I s t1:F):
  ((p+a3)*s+a3^2)*I+((p+a3)*t1+a3*s)*(I+a3)+(a3*t1+s^2)*(I+p)=
   (I+p)*s^2+a3^2*(I+s+t1)+p*I*(s+t1):=by
 linear_combination CharTwo.two_eq_zero (R:=F)*(a3*I*s+p*a3*t1+a3*I*t1)
private lemma Lg (p a3 I s t1 x3:F):
  ((I+p)*s^2+a3^2*(I+s+t1)+p*I*(s+t1))+((p+a3)*s+a3^2)*(I+p)+((p+a3)*t1+a3*s)*(I+p+a3+t1+x3)=
   p^2*s+p^2*t1+p*a3^2+p*s^2+p*t1^2+p*t1*x3+a3*I*t1+a3*s*t1+a3*s*x3+a3*t1^2+a3*t1*x3+I*s^2:=by
 linear_combination CharTwo.two_eq_zero (R:=F)*(p*a3*s+p*a3*t1+p*I*s+p*I*t1+a3^2*I+a3^2*s+a3^2*t1+a3*I*s)
private lemma LL (I p a3 x0 x1 x2 x3:F):
  x0^3+x0^2*x2+x0^2*(I+x0)+x0^2*(p+x2)+x0*x1^2+x0*x3*(a3+x3)+x0*(p+x2)^2+x1^2*(I+x0)+x1*x2*(a3+x3)+x1*x3*(I+x0)+x1*x3*(p+x2)+x1*(I+x0)*(a3+x3)+x2^2*(I+x0)+x2^2*(p+x2)+x2*(p+x2)^2+x2*(a3+x3)^2+x3*(I+x0)*(a3+x3)+(p+x2)*(a3+x3)^2=
   p^2*(x0+x2)+p*a3^2+p*(x0^2+x2^2+x3^2+x1*x3)+a3*I*(x1+x3)+a3*x1*(x0+x2)+I*(x0^2+x1^2+x2^2+x3^2):=by
 linear_combination CharTwo.two_eq_zero (R:=F)*(p*a3*x3+p*x0*x2+p*x2^2+a3^2*x2+a3*x0*x3+2*a3*x2*x3+I*x1*x3+x0^3+x0^2*x2+x0*x1^2+x0*x1*x3+x0*x2^2+x0*x3^2+x1*x2*x3+x2^3+x2*x3^2)
private lemma LI (m k l R a a1 I a3:F):
  m*((R^2+a1^2)*I+R^3)+k*((R^2+a1^2)*(I+a3)+a*R^2)+l*(R^2+a1^2)*R=
   a1^2*(m*I+k*(I+a3)+l*R)+R^2*(m*I+k*(I+a3)+l*R+m*R+k*a):=by ring
private lemma LC (A K x5 u:F):A+K*(x5+u)=(A+x5*K)+u*K:=by ring
theorem MtE (x0 x1 x2 x3 x4 x5 x6 x7 u:F):
  EwA x0 x1 x2 x3 x4 x5 x6 x7 u=
   (x1+x3+x5+x7+u)^2*EOR x0 x1 x2 x3 x4 x5 x6 x7+
   (x0+x2+x4+x6)^2*(Efx x0 x1 x2 x3 x4 x5 x6 x7+u*Dtc x0 x1 x2 x3 x4 x5 x6 x7):=by
 let a:=x0+x1+x2+x3+x4+x5+x6+x7+u
 let a1:=x1+x3+x5+x7+u
 let a2:=x2+x3+x6+x7
 let a3:=x3+x7
 let m:=a2*(x0+x1+x2+x3)+a3^2
 let k:=a2*(x1+x3)+a3*(x0+x1+x2+x3)
 let l:=a3*(x1+x3)+(x0+x1+x2+x3)^2
 let R:=x0+x2+x4+x6
 let I:=x0+x4
 let p:=x2+x6
 let s:=x0+x1+x2+x3
 let t1:=x1+x3
 have ha2:a2=p+a3:=by unfold a2 p a3;ring
 have hR:R=I+p:=by unfold R I p;ring
 have K5:s^2=x0^2+x1^2+x2^2+x3^2:=by unfold s;simp only[add_pow_char _ _ 2]
 have Ls:a3^2=x3^2+x7^2:=by unfold a3;simp only[add_pow_char _ _ 2]
 have K6:s+t1=x0+x2:=by unfold s t1;linear_combination CharTwo.two_eq_zero (R:=F)*(x1+x3)
 have Lw:I+s+t1=x2+x4:=by rw[add_assoc,K6];unfold I;linear_combination CharTwo.two_eq_zero (R:=F)*x0
 have Kj:EOR x0 x1 x2 x3 x4 x5 x6 x7=(I+p)*s^2+a3^2*(I+s+t1)+p*I*(s+t1):=by
  rw[← hR,K5,Ls,K6,Lw]
  unfold R p I EOR
  linear_combination -CharTwo.two_eq_zero (R:=F)*(x0^2*(x2+x6)+x2^2*(x0+x4)+x3^2*(x2+x4))
 have t:m*I+k*(I+a3)+l*R=EOR x0 x1 x2 x3 x4 x5 x6 x7:=by
  rw[Kj]
  have hm':m=(p+a3)*s+a3^2:=by unfold m;rw[ha2]
  have hk':k=(p+a3)*t1+a3*s:=by unfold k;rw[ha2]
  have hl':l=a3*t1+s^2:=by unfold l;rfl
  rw[hm',hk',hl',hR]
  exact LR p a3 I s t1
 have w:EOR x0 x1 x2 x3 x4 x5 x6 x7+m*R+k*a=Efx x0 x1 x2 x3 x4 x5 x6 x7+u*Dtc x0 x1 x2 x3 x4 x5 x6 x7:=by
  have hk:k=Dtc x0 x1 x2 x3 x4 x5 x6 x7:=by
   unfold k a2 a3 Dtc
   linear_combination CharTwo.two_eq_zero (R:=F)*(x2*x3+(x1+x3)*(x3+x7))
  have Lx:a=(I+p+a3+t1+x3)+(x5+u):=by
   unfold a I p a3 t1
   linear_combination -CharTwo.two_eq_zero (R:=F)*x3
  have hm':m=(p+a3)*s+a3^2:=by unfold m;rw[ha2]
  have hk':k=(p+a3)*t1+a3*s:=by unfold k;rw[ha2]
  have hw5:((I+p)*s^2+a3^2*(I+s+t1)+p*I*(s+t1))+m*R+k*(I+p+a3+t1+x3)=
    p^2*s+p^2*t1+p*a3^2+p*s^2+p*t1^2+p*t1*x3+a3*I*t1+a3*s*t1+a3*s*x3+a3*t1^2+a3*t1*x3+I*s^2:=by
   rw[hm',hk',hR];exact Lg p a3 I s t1 x3
  have hx1:x1=t1+x3:=by unfold t1;linear_combination -CharTwo.two_eq_zero (R:=F)*x3
  have DeV:x0^2+x2^2+x3^2+x1*x3=s^2+t1^2+t1*x3:=by
   rw[K5,hx1];linear_combination -CharTwo.two_eq_zero (R:=F)*(t1^2+t1*x3)
  have M5:p^2*(x0+x2)+p*a3^2+p*(x0^2+x2^2+x3^2+x1*x3)+a3*I*(x1+x3)+a3*x1*(x0+x2)+I*(x0^2+x1^2+x2^2+x3^2)=
    p^2*s+p^2*t1+p*a3^2+p*s^2+p*t1^2+p*t1*x3+a3*I*t1+a3*s*t1+a3*s*x3+a3*t1^2+a3*t1*x3+I*s^2:=by
   rw[← K6,← K5,DeV,show x1+x3=t1 from rfl,hx1];ring
  have LP:Efx x0 x1 x2 x3 x4 x5 x6 x7=
    (x0^3+x0^2*x2+x0^2*x4+x0^2*x6+x0*x1^2+x0*x3*x7+x0*x6^2+x1^2*x4+x1*x2*x7+x1*x3*x4+x1*x3*x6+x1*x4*x7+x2^2*x4+x2^2*x6+x2*x6^2+x2*x7^2+x3*x4*x7+x6*x7^2)+x5*Dtc x0 x1 x2 x3 x4 x5 x6 x7:=by
   unfold Efx Dtc;ring
  have hx4:x4=I+x0:=by unfold I;linear_combination -CharTwo.two_eq_zero (R:=F)*x0
  have N4:x6=p+x2:=by unfold p;linear_combination -CharTwo.two_eq_zero (R:=F)*x2
  have N5:x7=a3+x3:=by unfold a3;linear_combination -CharTwo.two_eq_zero (R:=F)*x3
  have Bmj:x0^3+x0^2*x2+x0^2*x4+x0^2*x6+x0*x1^2+x0*x3*x7+x0*x6^2+x1^2*x4+x1*x2*x7+x1*x3*x4+x1*x3*x6+x1*x4*x7+x2^2*x4+x2^2*x6+x2*x6^2+x2*x7^2+x3*x4*x7+x6*x7^2=
    p^2*(x0+x2)+p*a3^2+p*(x0^2+x2^2+x3^2+x1*x3)+a3*I*(x1+x3)+a3*x1*(x0+x2)+I*(x0^2+x1^2+x2^2+x3^2):=by
   rw[hx4,N4,N5];exact LL I p a3 x0 x1 x2 x3
  rw[Kj,Lx,mul_add k,← add_assoc,hw5,← M5,← Bmj,LP,hk]
  exact LC _ _ x5 u
 have ra:a=R+a1:=by unfold a R a1;ring
 have h1:a+a1=R:=by rw[ra,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have h2:R+a2=I+a3:=by
  unfold R a2 I a3
  linear_combination CharTwo.two_eq_zero (R:=F)*(x2+x6)
 have h3:I+a3+a3=I:=by rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have sq:a^2=R^2+a1^2:=by rw[ra,add_pow_char _ _ 2]
 change m*(a^2*(a+a1+a2+a3)+(a+a1)^3)+k*(a^2*(a+a1+a2)+a*(a+a1)^2)+l*a^2*(a+a1)=
  a1^2*EOR x0 x1 x2 x3 x4 x5 x6 x7+R^2*(Efx x0 x1 x2 x3 x4 x5 x6 x7+u*Dtc x0 x1 x2 x3 x4 x5 x6 x7)
 rw[h1,h2,h3,← w,← t,sq]
 exact LI m k l R a a1 I a3
end
section
end
section
variable (p:AZk F)
omit [CharP F 2] in
theorem SPd (s:Coeff F) (u:F) (hu:u≠0) (us:p.ord u=1)
  {n:ℤ} (gp:p.lb (g s u) n):
  p.lb (s.a^8) (n+(0-n)%8)∧
  p.lb (u*s.b^8) (n+(1-n)%8)∧
  p.lb (u^2*s.c^8) (n+(2-n)%8)∧
  p.lb (u^3*s.d^8) (n+(3-n)%8)∧
  p.lb (u^4*s.e^8) (n+(4-n)%8)∧
  p.lb (u^5*s.h^8) (n+(5-n)%8)∧
  p.lb (u^6*s.i^8) (n+(6-n)%8)∧
  p.lb (u^7*s.j^8) (n+(7-n)%8):=by
 obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7⟩:=p.uqY s u hu (Or.inl us) n gp
 simp only[us,mul_one] at k0 k1 k2 k3 k4 k5 k6 k7
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·apply AZG p k0
  omega
 ·have q0:=AZG p (b:=n-1+(1-n)%8) k1 (by omega)
  have pw:=p.Aze hu 1
  rw[us,pow_one] at pw
  exact (pw.mul q0).weaken (by omega)
 ·have q0:=AZG p (b:=n-2+(2-n)%8) k2 (by omega)
  have pw:=p.Aze hu 2
  rw[us] at pw
  exact (pw.mul q0).weaken (by omega)
 ·have q0:=AZG p (b:=n-3+(3-n)%8) k3 (by omega)
  have pw:=p.Aze hu 3
  rw[us] at pw
  exact (pw.mul q0).weaken (by omega)
 ·have q0:=AZG p (b:=n-4+(4-n)%8) k4 (by omega)
  have pw:=p.Aze hu 4
  rw[us] at pw
  exact (pw.mul q0).weaken (by omega)
 ·have q0:=AZG p (b:=n-5+(5-n)%8) k5 (by omega)
  have pw:=p.Aze hu 5
  rw[us] at pw
  exact (pw.mul q0).weaken (by omega)
 ·have q0:=AZG p (b:=n-6+(6-n)%8) k6 (by omega)
  have pw:=p.Aze hu 6
  rw[us] at pw
  exact (pw.mul q0).weaken (by omega)
 ·have q0:=AZG p (b:=n-7+(7-n)%8) k7 (by omega)
  have pw:=p.Aze hu 7
  rw[us] at pw
  exact (pw.mul q0).weaken (by omega)
end
end
end
section
set_option maxHeartbeats 1500000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
variable (p:AZk F) (s:Coeff F) (u:F)
theorem SK5 (hu:u≠0) (us:p.ord u=1) (ν:ℤ)
  (h:p.lb (g s u+u) (1+ν)) (v:1≤ν):
  (2≤ν→p.lb (raw s u) 7)∧(3≤ν→p.lb (raw s u) 12∧p.lb (alt s u) 8):=by
 rw[← C6b] at h
 obtain ⟨a,b,c,d,e,_,i,j⟩:=p.uqY (A8O s) u hu (Or.inl us) (1+ν) h
 simp only[A8O] at a b c d e i j
 have u1:p.lb u 1:=Or.inr us.ge
 have u2:=p.Aze hu 2
 have u3:=p.Aze hu 3
 have u4:=p.Aze hu 4
 have a8:=AZG p (b:=8) a (by omega)
 have b8:=AZG p (b:=8) b (by omega)
 have c0':=AZG p (b:=0) c (by omega)
 have d0:=AZG p (b:=0) d (by omega)
 have i0:=AZG p (b:=0) i (by omega)
 have j0:=AZG p (b:=0) j (by omega)
 have C:p.lb (c2 s u) 0:=c0'.add ((u4.mul i0).weaken (by omega))
 have D:p.lb (c3 s u) 0:=d0.add ((u4.mul j0).weaken (by omega))
 have lp:BU9 s u+u=s.a^8+u*(s.b+1)^8+u^2*s.c^8+u^3*s.d^8:=by
  unfold BU9
  rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
  ring
 have base:p.lb (s.a^8+u*(s.b+1)^8) 8:=a8.add ((u1.mul b8).weaken (by omega))
 constructor
 ·intro hn
  have c8:=AZG p (b:=8) c (by omega)
  have C4:p.lb (c2 s u) 4:=(c8.weaken (by omega)).add ((u4.mul i0).weaken (by omega))
  have L:=((base.weaken (m:=3) (by omega)).add ((u2.mul c8).weaken (by omega))).add
   ((u3.mul d0).weaken (by omega))
  have M:p.lb (s.a^8+u*s.b^8+u^2*s.c^8+u) 8:=by
   rw[add_right_comm _ (u^2*s.c^8) u,add_assoc _ (u*s.b^8) u,
    show u*s.b^8+u=u*(s.b+1)^8 by
     rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
     ring]
   exact base.add ((u2.mul c8).weaken (by omega))
  have L3:p.lb (BU9 s u+u) 3:=by rw[lp];exact L
  have id:raw s u=c2 s u*(BU9 s u+u)+
    u*c3 s u*(s.a^8+u*s.b^8+u^2*s.c^8+u)+u^8*c3 s u*s.j^8:=by
   unfold raw g3 g2 BU9 c3
   linear_combination CharTwo.two_eq_zero (R:=F)*(u^4*s.d^8*(s.d^8+u^4*s.j^8))
  rw[id]
  exact (((C4.mul L3).weaken (by omega)).add (((u1.mul D).mul M).weaken (by omega))).add
   ((((p.Aze hu 8).mul D).mul j0).weaken (by omega))
 ·intro hn
  have c8:=AZG p (b:=8) c (by omega)
  have d8:=AZG p (b:=8) d (by omega)
  have e0:=AZG p (b:=0) e (by omega)
  have C4:p.lb (c2 s u) 4:=(c8.weaken (by omega)).add ((u4.mul i0).weaken (by omega))
  have D4:p.lb (c3 s u) 4:=(d8.weaken (by omega)).add ((u4.mul j0).weaken (by omega))
  have L:=(base.add ((u2.mul c8).weaken (by omega))).add ((u3.mul d8).weaken (by omega))
  refine ⟨?_,?_⟩
  ·unfold raw g2 g3
   rw[lp]
   exact ((u4.mul (D4.AEK 2 (by decide))).weaken (by omega)).add
    (((C4.add ((u1.mul D4).weaken (by omega))).mul L).weaken (by omega))
  have C0:p.lb (c0 s u) 4:=(a8.weaken (by omega)).add ((u4.mul e0).weaken (by omega))
  exact (C0.mul C4).add ((u4.mul (D4.AEK 2 (by decide))).weaken (by omega))
theorem Jou {A f:F} (hu:u≠0) (us:p.ord u=1) (hg:g s u≠0)
  (hn:A≠0) (az:p.ord A=0) (fn:f≠0) (fp:f+1≠0)
  (hf:g s u=u/f) (unit:p.ord f=0):
  (Aya s u A≠0→
    (2≤p.ord (f+1)→1≤p.ord (Aya s u A))∧(3≤p.ord (f+1)→6≤p.ord (Aya s u A)))∧
  (BHN s u A≠0→3≤p.ord (f+1)→4≤p.ord (BHN s u A)):=by
 have gp:p.ord (g s u)=1:=by rw[hf,p.div hu fn,us,unit];omega
 have lb:p.lb (g s u+u) (1+p.ord (f+1)):=by
  right
  rw[show g s u+u=u*(f+1)/f by rw[hf];field_simp;ring,
   p.div (mul_ne_zero hu fp) fn,p.mul hu fp,us,unit]
  omega
 have bound:=SK5 p s u hu us (p.ord (f+1)) lb
 have KX {n:ℤ} (h:p.lb (raw s u) n) (nz:Aya s u A≠0):n-6≤p.ord (Aya s u A):=by
  have d:=(((p.Aze hn 10).mul h).div (mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 2 hg))).resolve_left nz
  rw[p.mul (pow_ne_zero 4 hu) (pow_ne_zero 2 hg),p.pow hu,p.pow hg,us,gp,az] at d
  unfold Aya
  omega
 refine ⟨fun nz=>⟨?_,?_⟩,?_⟩
 ·intro h
  exact KX ((bound (by omega)).1 h) nz
 ·intro h
  exact KX ((bound (by omega)).2 h).1 nz
 ·intro nz h
  have v:=((bound (by omega)).2 h).2
  have d:=(((p.Aze hn 6).mul v).div (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hg))).resolve_left nz
  rw[p.mul (pow_ne_zero 2 hu) (pow_ne_zero 2 hg),p.pow hu,p.pow hg,us,gp,az] at d
  unfold BHN
  omega
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
variable (p:AZk F)
private theorem K2 {x y:F} {n:ℤ} (a:p.lb (x+y) n) (b:p.lb y n):p.lb x n:=by
 simpa only [add_assoc,CharTwo.add_self_eq_zero,add_zero] using a.add b
omit [CharP F 2] in
private theorem L5 {x y:F} {n:ℤ} (a:p.lb (x^2*y) n)
  (b:¬ p.lb x (-4)):p.lb y (n+10):=by
 have xn:x≠0:=fun h=>b (Or.inl h)
 have xc:p.ord x< -4:=lt_of_not_ge (fun h=>b (Or.inr h))
 by_cases z:y=0
 ·exact Or.inl z
 have hh:=a.resolve_left (mul_ne_zero (pow_ne_zero 2 xn) z)
 rw[p.mul (pow_ne_zero 2 xn) z,p.pow xn] at hh
 right
 omega
def F8m (x0 x1 x2 x3 x6 x7:F):F:=
 x0*x0*x0+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+x0*x2*x6+x0*x2*x7+x0*x3*x6+x0*x3*x7+x1*x1*x1+x1*x1*x6+x1*x1*x7+x1*x2*x6+x1*x2*x7+x1*x3*x6+x1*x3*x7+x2*x2*x6+x2*x2*x7+x2*x7*x7+x3*x7*x7
def EOQ (x0 x1 x2 x3 x6 x7:F):F:=
 x0*x2+x0*x3+x0*x6+x0*x7+x1*x2+x1*x3+x1*x6+x1*x7+x2*x2+x2*x6+x2*x7+x3*x6+x3*x7+x7*x7
private theorem Mr (x0 x1 x2 x3 x4 x5 x6 x7 u:F) (hu:p.lb u 1)
  (h0:p.lb x0 0) (h1:p.lb x1 1) (h2:p.lb x2 2) (h3:p.lb x3 (-5))
  (h4:p.lb x4 (-4)) (h5:p.lb x5 (-3)) (h6:p.lb x6 (-2)) (h7:p.lb x7 (-1))
  (six:p.lb x6 0→p.lb x6 2) (sev:p.lb x7 0→p.lb x7 1)
  (tot:¬ p.lb ((x1+x3+x5+x7+u)+(x0+x2+x4+x6)) (-4))
  (vp:EwA x0 x1 x2 x3 x4 x5 x6 x7 u=0)
  (gz:F8m x0 x1 x2 x3 x6 x7=0):
  p.lb (EOQ x0 x1 x2 x3 x6 x7) (-4):=by
 have U:p.lb (x0+x2+x4+x6) (-4):=
  (((h0.add (h2.weaken (by decide))).weaken (by decide)).add h4).add (h6.weaken (by decide))
 have N:¬ p.lb (x1+x3+x5+x7+u) (-4):=fun h=>tot (h.add U)
 have K8:¬ p.lb x3 (-4):=fun h=>N (((((h1.weaken (by decide)).add h).add
  (h5.weaken (by decide))).add (h7.weaken (by decide))).add (hu.weaken (by decide)))
 have hp:p.lb (Efx x0 x1 x2 x3 x4 x5 x6 x7) (-10):=by
  exact ((((((((((((((((((((((((((h0.mul h0).mul h0).weaken (m:=(-10)) (by decide)).add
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
 have hk:p.lb (Dtc x0 x1 x2 x3 x4 x5 x6 x7) (-7):=by
  exact (((((((h0.mul h3).weaken (m:=(-7)) (by decide)).add
   ((h0.mul h7).weaken (m:=(-7)) (by decide))).add
   ((h1.mul h2).weaken (m:=(-7)) (by decide))).add
   ((h1.mul h6).weaken (m:=(-7)) (by decide))).add
   ((h2.mul h7).weaken (m:=(-7)) (by decide))).add
   ((h3.mul h6).weaken (m:=(-7)) (by decide)))
 rw[MtE] at vp
 have ht:p.lb (EOR x0 x1 x2 x3 x4 x5 x6 x7) (-8):=by
  have d:=K2 p (n:=-18) (Or.inl vp)
   (((U.AEK 2 (by decide)).mul (hp.add ((hu.mul hk).weaken (by decide)))).weaken (by decide))
  exact (L5 p d N).weaken (by decide)
 have hs:p.lb (x0+x6) 2:=by
  rw[show EOR x0 x1 x2 x3 x4 x5 x6 x7=x3^2*(x0+x6)+(x0*x0*x0+x0*x0*x4+x0*x1*x1+x0*x2*x4+x0*x2*x6+x0*x4*x6+x1*x1*x2+x1*x1*x4+x1*x1*x6+x2*x2*x2+x2*x2*x6+x2*x4*x6+x2*x7*x7+x4*x7*x7) by unfold EOR;ring] at ht
  have r:=K2 p ht ((((((((((((((((h0.mul h0).mul h0).weaken (m:=(-8)) (by decide)).add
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
  exact (L5 p r K8).weaken (by decide)
 have h6:p.lb x6 2:=by
  rw[add_comm] at hs
  exact six (K2 p (hs.weaken (by decide)) h0)
 have h0:=K2 p hs h6
 have h7:p.lb x7 1:=by
  rw[show F8m x0 x1 x2 x3 x6 x7=x3*x7^2+(x0*x0*x0+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+x0*x2*x6+x0*x2*x7+x0*x3*x6+x0*x3*x7+x1*x1*x1+x1*x1*x6+x1*x1*x7+x1*x2*x6+x1*x2*x7+x1*x3*x6+x1*x3*x7+x2*x2*x6+x2*x2*x7+x2*x7*x7) by unfold F8m;ring] at gz
  have d:=K2 p (n:=-5) (Or.inl gz) (((((((((((((((((((((h0.mul h0).mul h0).weaken (m:=(-5)) (by decide)).add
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
  apply sev
  by_cases hn:x7=0
  ·exact Or.inl hn
  have hn3:x3≠0:=fun h=>K8 (Or.inl h)
  have h3':p.ord x3< -4:=lt_of_not_ge (fun h=>K8 (Or.inr h))
  have hh:=d.resolve_left (mul_ne_zero hn3 (pow_ne_zero 2 hn))
  rw[p.mul hn3 (pow_ne_zero 2 hn),p.pow hn] at hh
  right
  omega
 exact (((((((((((((((h0.mul h2).weaken (m:=(-4)) (by decide)).add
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
private theorem Ln (x0 x1 x2 x3 x6 x7:F):
  (x2+x3+x6+x7)*(x0+x1+x2+x3)*(x2+x3)+(x2+x3+x6+x7)*(x1+x3)^2+
   (x3+x7)^2*(x2+x3)+(x0+x1+x2+x3)^3=F8m x0 x1 x2 x3 x6 x7:=by
 unfold F8m
 linear_combination CharTwo.two_eq_zero (R:=F)*(2*x1*x1*x2+2*x1*x1*x3+2*x1*x2*x2+5*x1*x2*x3+3*x1*x3*x3+x1*x3*x6+x1*x3*x7+x2*x2*x2+3*x2*x2*x3+4*x2*x3*x3+x2*x3*x6+2*x2*x3*x7+2*x3*x3*x3+x3*x3*x6+2*x3*x3*x7+2*x0*x2*x2+4*x0*x2*x3+2*x0*x3*x3+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+3*x0*x1*x2+3*x0*x1*x3)
private theorem Lo (x0 x1 x2 x3 x6 x7:F):
  (x2+x3+x6+x7)*(x0+x1+x2+x3)+(x3+x7)^2=EOQ x0 x1 x2 x3 x6 x7:=by
 unfold EOQ
 linear_combination CharTwo.two_eq_zero (R:=F)*(x2*x3+x3*x3+x3*x7)
variable (s:Coeff F) (u:F)
private theorem Mc (hu:u≠0):
  F8m (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8)=
   u^12*CMr s u∧
  EOQ (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8)=
   u^2*raw s u:=by
 constructor
 ·rw[← Ln]
  unfold CMr y4 y5 y6 uoV g g1 g2 g3 c0 c1 c2 c3
  simp only[zero_pow (by decide:8≠0),mul_zero,add_zero]
  field_simp
  ring
 ·rw[← Lo]
  unfold raw g2 g3 c2 c3 BU9
  rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
  ring
theorem PeS {A f:F} (hu:u≠0) (us:p.ord u=1) (hg:g s u≠0)
  (hn:A≠0) (az:p.ord A=0) (fn:f≠0)
  (hf:g s u=u/f) (unit:p.ord f=6)
  (hz:CMr s u=0) (hp:EYg s u=0)
  (nz:Aya s u A≠0):0≤p.ord (Aya s u A):=by
 have gp:p.ord (g s u)= -5:=by rw[hf,p.div hu fn,us,unit];omega
 have u1:p.lb u 1:=Or.inr us.ge
 have xx:p.lb (g (A8O s) u) (-5):=by
  rw[C6b]
  have gg:p.lb (g s u) (-5):=Or.inr gp.ge
  exact gg.add (u1.weaken (by decide))
 obtain ⟨a,b,c,d,e,t,i,j⟩:=p.uqY (A8O s) u hu (Or.inl us) (-5) xx
 simp only[A8O] at a b c d e t i j
 have six:p.lb (u^6*s.i^8) 0→p.lb (u^6*s.i^8) 2:=by
  intro bound
  by_cases sn:s.i=0
  ·left;simp[sn]
  right
  have d:=bound.resolve_left (mul_ne_zero (pow_ne_zero 6 hu) (pow_ne_zero 8 sn))
  rw[p.mul (pow_ne_zero 6 hu) (pow_ne_zero 8 sn),p.pow hu,p.pow sn] at d ⊢
  omega
 have sev:p.lb (u^7*s.j^8) 0→p.lb (u^7*s.j^8) 1:=by
  intro bound
  by_cases sn:s.j=0
  ·left;simp[sn]
  right
  have d:=bound.resolve_left (mul_ne_zero (pow_ne_zero 7 hu) (pow_ne_zero 8 sn))
  rw[p.mul (pow_ne_zero 7 hu) (pow_ne_zero 8 sn),p.pow hu,p.pow sn] at d ⊢
  omega
 have tot:¬ p.lb ((u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
   (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)) (-4):=by
  have id:(u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
    (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)=g s u:=by
   unfold g c0 c1 c2 c3
   rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
   linear_combination u*CharTwo.two_eq_zero (R:=F)
  rw[id];intro h;have:=h.resolve_left hg;omega
 obtain ⟨H,M⟩:=Mc s u hu
 rw[hz,mul_zero] at H
 have mm:=Mr p _ _ _ _ _ _ _ _ u u1 (AZG p (b:=0) a (by omega))
  ((u1.mul (AZG p (b:=0) b (by omega))).weaken (by decide))
  (((p.Aze hu 2).mul (AZG p (b:=0) c (by omega))).weaken (by omega))
  (((p.Aze hu 3).mul d).weaken (by omega))
  (((p.Aze hu 4).mul (AZG p (b:=-8) e (by omega))).weaken (by omega))
  (((p.Aze hu 5).mul (AZG p (b:=-8) t (by omega))).weaken (by omega))
  (((p.Aze hu 6).mul (AZG p (b:=-8) i (by omega))).weaken (by omega))
  (((p.Aze hu 7).mul (AZG p (b:=-8) j (by omega))).weaken (by omega))
  six sev tot hp H
 rw[M] at mm
 have lr:=mm.div (pow_ne_zero 2 hu)
 rw[mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero 2 hu),p.pow hu,us] at lr
 have d0:=(((p.Aze hn 10).mul lr).div (mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 2 hg))).resolve_left nz
 rw[p.mul (pow_ne_zero 4 hu) (pow_ne_zero 2 hg),p.pow hu,p.pow hg,us,gp,az] at d0
 unfold Aya
 omega
end
end
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
variable (p:AZk F)
private theorem K7 {x y:F} {n:ℤ} (a:p.lb (x+y) n) (b:p.lb y n):p.lb x n:=by
 simpa only [add_assoc,CharTwo.add_self_eq_zero,add_zero] using a.add b
omit [CharP F 2] in
private theorem K3 {x y:F} {n:ℤ} (a:p.lb (x*y) n)
  (b:¬ p.lb x (-1)):p.lb y (n+2):=by
 have xn:x≠0:=fun h=>b (Or.inl h)
 have xc:p.ord x< -1:=lt_of_not_ge (fun h=>b (Or.inr h))
 by_cases z:y=0
 ·exact Or.inl z
 have hh:=a.resolve_left (mul_ne_zero xn z)
 rw[p.mul xn z] at hh
 right
 omega
private theorem Mx (x0 x1 x2 x3 x4 x5 x6 x7 u:F) (hu:p.lb u 1)
  (h0:p.lb x0 0) (h1:p.lb x1 1) (h2:p.lb x2 2) (h3:p.lb x3 3)
  (h4:p.lb x4 4) (h5:p.lb x5 5) (h6:p.lb x6 (-2)) (h7:p.lb x7 (-1))
  (tot:¬ p.lb ((x1+x3+x5+x7+u)+(x0+x2+x4+x6)) (-1))
  (vp:EwA x0 x1 x2 x3 x4 x5 x6 x7 u=0):
  p.lb (EOQ x0 x1 x2 x3 x6 x7) (-1):=by
 have odd:p.lb (x1+x3+x5+x7+u) (-1):=
  ((((h1.weaken (by decide)).add (h3.weaken (by decide))).add
   (h5.weaken (by decide))).add h7).add (hu.weaken (by decide))
 have K9:¬ p.lb (x0+x2+x4+x6) (-1):=fun h=>tot (odd.add h)
 have N6:¬ p.lb x6 (-1):=fun h=>K9 ((((h0.weaken (by decide)).add
  (h2.weaken (by decide))).add (h4.weaken (by decide))).add h)
 have ht:p.lb (EOR x0 x1 x2 x3 x4 x5 x6 x7) 0:=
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
 have hk:p.lb (Dtc x0 x1 x2 x3 x4 x5 x6 x7) (-1):=
  (((((((h0.mul h3).weaken (m:=(-1)) (by decide)).add
   ((h0.mul h7).weaken (m:=(-1)) (by decide))).add
   ((h1.mul h2).weaken (m:=(-1)) (by decide))).add
   ((h1.mul h6).weaken (m:=(-1)) (by decide))).add
   ((h2.mul h7).weaken (m:=(-1)) (by decide))).add
   ((h3.mul h6).weaken (m:=(-1)) (by decide)))
 rw[MtE,add_comm,pow_two (x0+x2+x4+x6),mul_assoc (x0+x2+x4+x6)] at vp
 have prod:=K7 p (n:=-2) (Or.inl vp)
  (((odd.AEK 2 (by decide)).mul ht).weaken (by decide))
 have pr:=K3 p (K3 p prod K9) K9
 have hw:p.lb (Efx x0 x1 x2 x3 x4 x5 x6 x7) 0:=
  K7 p (pr.weaken (by decide)) ((hu.mul hk).weaken (by decide))
 rw[show Efx x0 x1 x2 x3 x4 x5 x6 x7=
   x6*(x0*x6+x7*x7)+(x0*x0*x0+x0*x0*x2+x0*x0*x4+x0*x0*x6+x0*x1*x1+x0*x3*x5+x0*x3*x7+x0*x5*x7+x1*x1*x4+x1*x2*x5+x1*x2*x7+x1*x3*x4+x1*x3*x6+x1*x4*x7+x1*x5*x6+x2*x2*x4+x2*x2*x6+x2*x5*x7+x2*x6*x6+x2*x7*x7+x3*x4*x7+x3*x5*x6) by unfold Efx;ring] at hw
 have sub:=K7 p (n:=-2) (hw.weaken (by decide)) ((((((((((((((((((((((((h0.mul h0).mul h0).weaken (m:=(-2)) (by decide)).add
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
 have ADK:p.lb (x0*x6+x7*x7) 0:=K3 p sub N6
 rw[show EOQ x0 x1 x2 x3 x6 x7=
   (x0*x6+x7*x7)+(x0*x2+x0*x3+x0*x7+x1*x2+x1*x3+x1*x6+x1*x7+x2*x2+x2*x6+x2*x7+x3*x6+x3*x7) by unfold EOQ;ring]
 exact (ADK.weaken (by decide)).add (((((((((((((h0.mul h2).weaken (m:=(-1)) (by decide)).add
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
private theorem Lq (x0 x1 x2 x3 x6 x7:F):
  (x2+x3+x6+x7)*(x0+x1+x2+x3)+(x3+x7)^2=EOQ x0 x1 x2 x3 x6 x7:=by
 unfold EOQ
 linear_combination CharTwo.two_eq_zero (R:=F)*(x2*x3+x3*x3+x3*x7)
variable (s:Coeff F) (u:F)
private theorem Md:
  EOQ (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8)=
   u^2*raw s u:=by
 rw[← Lq]
 unfold raw g2 g3 c2 c3 BU9
 rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
 ring
theorem S2f {A f:F} (hu:u≠0) (us:p.ord u=1) (hg:g s u≠0)
  (hn:A≠0) (az:p.ord A=0) (fn:f≠0)
  (hf:g s u=u/f) (unit:p.ord f=3)
  (hp:EYg s u=0)
  (nz:Aya s u A≠0): -3≤p.ord (Aya s u A):=by
 have gp:p.ord (g s u)= -2:=by rw[hf,p.div hu fn,us,unit];omega
 have u1:p.lb u 1:=Or.inr us.ge
 have xx:p.lb (g (A8O s) u) (-2):=by
  rw[C6b]
  have gg:p.lb (g s u) (-2):=Or.inr gp.ge
  exact gg.add (u1.weaken (by decide))
 obtain ⟨a,b,c,d,e,t,i,j⟩:=p.uqY (A8O s) u hu (Or.inl us) (-2) xx
 simp only[A8O] at a b c d e t i j
 have tot:¬ p.lb ((u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
   (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)) (-1):=by
  have id:(u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
    (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)=g s u:=by
   unfold g c0 c1 c2 c3
   rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
   linear_combination u*CharTwo.two_eq_zero (R:=F)
  rw[id];intro h;have:=h.resolve_left hg;omega
 have mm:=Mx p _ _ _ _ _ _ _ _ u u1 (AZG p (b:=0) a (by omega))
  ((u1.mul (AZG p (b:=0) b (by omega))).weaken (by decide))
  (((p.Aze hu 2).mul (AZG p (b:=0) c (by omega))).weaken (by omega))
  (((p.Aze hu 3).mul (AZG p (b:=0) d (by omega))).weaken (by omega))
  (((p.Aze hu 4).mul (AZG p (b:=0) e (by omega))).weaken (by omega))
  (((p.Aze hu 5).mul (AZG p (b:=0) t (by omega))).weaken (by omega))
  (((p.Aze hu 6).mul (AZG p (b:=-8) i (by omega))).weaken (by omega))
  (((p.Aze hu 7).mul (AZG p (b:=-8) j (by omega))).weaken (by omega))
  tot hp
 rw[Md] at mm
 have lr:=mm.div (pow_ne_zero 2 hu)
 rw[mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero 2 hu),p.pow hu,us] at lr
 have d0:=(((p.Aze hn 10).mul lr).div (mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 2 hg))).resolve_left nz
 rw[p.mul (pow_ne_zero 4 hu) (pow_ne_zero 2 hg),p.pow hu,p.pow hg,us,gp,az] at d0
 unfold Aya
 omega
end
end
end ProximityPrize.SubmissionBinaryLower.FifthJet.ABt
end
section
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
open Polynomial ubQ ABt
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
def ABt.uADh (J e:F[X]) (f:E):Prop:=
 ∃ s:Coeff E,g s (φ J/φ e)=(φ J/φ e)/f∧
  B1Y s (φ J/φ e) (φ ((J*e).derivative))=0∧
  Il6 s (φ J/φ e) (φ ((J*e).derivative))=0
def ABt.uny (k:ABt) (m b ν T:ℤ):Prop:=
 upE k m b ν T∧
 (k=.WV→m=1→(b=6→0≤T)∧(b=3→ -3≤T))∧
 (k=.WV→m=1→b=0→(2≤ν→1≤T)∧(3≤ν→6≤T))∧
 (k=.aux→m=1→b=0→3≤ν→7≤T)
theorem ABt.uny.forget {k:ABt} {m b ν T:ℤ}
  (h:uny k m b ν T):uny k m b 0 T:=
 ⟨upE.forget h.1,h.2.1,fun _ _ _=>by omega,fun _ _ _=>by omega⟩
end ProximityPrize.SubmissionBinaryLower.FifthJet
end
end UnitGroupOfJPNative45

section UnitPDCNative47
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.ABt
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
def B1I (n o r a b c q:ℤ):Prop:=
 let t0:=n+(0-n)%8
 let t1:=n+(1-n)%8
 let t2:=n+(2-n)%8
 let t3:=n+(3-n)%8
 let t4:=n+(4-n)%8
 let t5:=n+(5-n)%8
 let t6:=n+(6-n)%8
 let t7:=n+(7-n)%8
 o≤t1∧o≤t3∧o≤t5∧o≤t7∧o≤1∧
 r≤t0∧r≤t2∧r≤t4∧r≤t6∧
 a≤2*o+t4∧a≤2*r+t6∧b≤2*o+t3∧b≤2*r+t5∧b≤2*r+1∧
 c≤2*o+t2∧c≤2*r+t4∧
 q≤t6+t0+3*a∧q≤2*t7+3*a∧q≤t6+t3+3*b∧q≤t7+t2+3*b∧
 q≤t1+t3+3*c∧q≤2*t2+3*c
theorem SPf (p:AZk F) (L x0 x1 x2 x3 x4 x5 x6 x7 u:F) (z:AlR x0 x1 x2 x3 x6 x7=0)
  (zt:FpE x0 x1 x2 x3 x6 x7=0)
  {n o r a b c q h:ℤ} (KX:B1I n o r a b c q)
  (l0:p.lb L h) (pu:p.lb u 1)
  (h0:p.lb x0 (n+(0-n)%8))
  (h1:p.lb x1 (n+(1-n)%8))
  (h2:p.lb x2 (n+(2-n)%8))
  (h3:p.lb x3 (n+(3-n)%8))
  (h4:p.lb x4 (n+(4-n)%8))
  (h5:p.lb x5 (n+(5-n)%8))
  (h6:p.lb x6 (n+(6-n)%8))
  (h7:p.lb x7 (n+(7-n)%8)):
  p.lb (L*((EwA x0 x1 x2 x3 x4 x5 x6 x7 u)^3/((x2+x3+x6+x7)*(x0+x1+x2+x3)+(x3+x7)^2)^2)) (h+q):=by
 obtain ⟨_,_,hk,hl,hr⟩:=IA8 x0 x1 x2 x3 x6 x7 z zt
 have shift:=SlB x0 x1 x2 x3 x4 x5 x6 x7 u z zt
 dsimp only at shift
 have X:(x2+x3+x6+x7)*x3+(x3+x7)*(x2+x3)=x6*x3+x7*x2:=by
  linear_combination CharTwo.two_eq_zero (R:=F)*(x2*x3+x3^2+x3*x7)
 have Y:(x1+x3)*x3+(x2+x3)^2=x1*x3+x2^2:=by
  linear_combination CharTwo.two_eq_zero (R:=F)*(x3^2+x2*x3)
 rw[X] at hl
 rw[Y] at hr
 obtain ⟨o1,o3,o5,o7,ou,r0,r2,r4,r6,a1,a2,b1,b2,b3,c1,c2,q1,q2,q3,q4,q5,q6⟩:=KX
 have P:=(((((h1.weaken o1).add (h3.weaken o3)).add (h5.weaken o5)).add
  (h7.weaken o7)).add (pu.weaken ou)).AEK 2 (by decide)
 have R:=((((h0.weaken r0).add (h2.weaken r2)).add (h4.weaken r4)).add
  (h6.weaken r6)).AEK 2 (by decide)
 have A:=((P.mul h4).weaken a1).add ((R.mul h6).weaken a2)
 have B:=((P.mul h3).weaken b1).add ((R.mul ((h5.weaken
   (m:=b-2*r) (by omega)).add (pu.weaken (by omega)))).weaken (by omega:b≤_))
 have C:=((P.mul h2).weaken c1).add ((R.mul h4).weaken c2)
 rw[shift]
 refine M6g p _ _ _ _ _ _ _ _ _ _ _ _ hk hl hr ?_ ?_ ?_
 ·have m:=((h6.mul h0).weaken (m:=q-3*a) (by omega)).add
   ((h7.AEK 2 (by decide)).weaken (by omega))
  exact l0.mul ((m.mul (A.AEK 3 (by decide))).weaken (by omega))
 ·have m:=((h6.mul h3).weaken (m:=q-3*b) (by omega)).add
   ((h7.mul h2).weaken (by omega))
  exact l0.mul ((m.mul (B.AEK 3 (by decide))).weaken (by omega))
 ·have m:=((h1.mul h3).weaken (m:=q-3*c) (by omega)).add
   ((h2.AEK 2 (by decide)).weaken (by omega))
  exact l0.mul ((m.mul (C.AEK 3 (by decide))).weaken (by omega))
def MtB (b ν T:ℤ):Prop:=
 (-15+11*min 0 b≤T)∧(b=0→ -10≤T)∧(b=1→ -3≤T)∧(b=2→0≤T)∧
 (b=3→ -13≤T)∧(b=4→ -2≤T)∧(b=5→ -3≤T)∧(b=6→ -12≤T)∧(b=7→ -9≤T)∧
 (b=0→(1≤ν→ -10≤T)∧(2≤ν→ -2≤T)∧(3≤ν→6≤T)∧(4≤ν→30≤T))
theorem Slc (s:Coeff F) (u A:F) (p:AZk F) (hu:u≠0) (us:p.ord u=1) (hg:g s u≠0)
  (an:A≠0) (ao:p.ord A=0) (nn:DE5 s u A≠0)
  (ns:∀ z:F,z^2≠u) (zero:CMr s u=0) {f:F}
  (fn:f≠0) (fp:f+1≠0) (hf:g s u=u/f):
  MtB (p.ord f) (p.ord (f+1)) (p.ord (DE5 s u A)):=by
 have gp:p.ord (g s u)=1-p.ord f:=by rw[hf,p.div hu fn,us]
 obtain ⟨z,zt⟩:=Jsp s u hu ns zero
 have KX {n o r a b c q:ℤ} (lb:p.lb (g s u+u) n) (X7:B1I n o r a b c q):
   -15-11*p.ord (g s u)+q≤p.ord (DE5 s u A):=by
  rw[← C6b] at lb
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩:=SPd p (A8O s) u hu us lb
  simp only[A8O] at h0 h1 h2 h3 h4 h5 h6 h7
  have sc:p.lb (u8j s u A) (-15-11*p.ord (g s u)):=by
   right
   unfold u8j
   rw[p.div (pow_ne_zero 24 an) (mul_ne_zero (pow_ne_zero 15 hu) (pow_ne_zero 11 hg)),
    p.mul (pow_ne_zero 15 hu) (pow_ne_zero 11 hg),p.pow an,p.pow hu,p.pow hg,us,ao]
   omega
  exact (SPf p (u8j s u A) _ _ _ _ _ _ _ _ _ z zt X7 sc
   (Or.inr us.ge) h0 h1 h2 h3 h4 h5 h6 h7).resolve_left nn
 have Wu {n:ℤ} (b:p.ord f=0) (v:n≤1+p.ord (f+1)):p.lb (g s u+u) n:=by
  right
  rw[show g s u+u=u*(f+1)/f by rw[hf];field_simp;ring,
   p.div (mul_ne_zero hu fp) fn,p.mul hu fp,us,b]
  omega
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,fun b=>⟨?_,?_,?_,?_⟩⟩
 ·let d:=min (p.ord (g s u)) 1
  have ld:d≤p.ord (g s u):=min_le_left _ _
  have od:d≤1:=min_le_right _ _
  have pr:B1I d d d (3*d) (3*d) (3*d) (11*d):=by
   unfold B1I
   exact ⟨by omega,by omega,by omega,by omega,od,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,by omega⟩
  have h:=KX (AZk.lb.add (Or.inr ld) (Or.inr (by omega))) pr
  unfold d at h
  omega
 ·intro hb
  have pr:B1I (1) (1) (2) (6) (5) (4) (16):=by unfold B1I;decide
  have h:=KX (AZk.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
  omega
 ·intro hb
  have pr:B1I (0) (1) (0) (6) (1) (4) (12):=by unfold B1I;decide
  have h:=KX (AZk.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
  omega
 ·intro hb
  have pr:B1I (-1) (-1) (0) (2) (1) (0) (4):=by unfold B1I;decide
  have h:=KX (AZk.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
  omega
 ·intro hb
  have pr:B1I (-2) (-1) (-2) (-6) (-3) (0) (-20):=by unfold B1I;decide
  have h:=KX (AZk.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
  omega
 ·intro hb
  have pr:B1I (-3) (-3) (-2) (-6) (-7) (-4) (-20):=by unfold B1I;decide
  have h:=KX (AZk.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
  omega
 ·intro hb
  have pr:B1I (-4) (-3) (-4) (-10) (-11) (-12) (-32):=by unfold B1I;decide
  have h:=KX (AZk.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
  omega
 ·intro hb
  have pr:B1I (-5) (-5) (-4) (-14) (-15) (-12) (-52):=by unfold B1I;decide
  have h:=KX (AZk.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
  omega
 ·intro hb
  have pr:B1I (-6) (-5) (-6) (-14) (-15) (-16) (-60):=by unfold B1I;decide
  have h:=KX (AZk.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
  omega
 ·intro hb
  have pr:B1I (2) (1) (2) (6) (5) (4) (16):=by unfold B1I;decide
  have h:=KX (Wu b (by omega)) pr
  omega
 ·intro hb
  have pr:B1I (3) (1) (4) (6) (5) (12) (24):=by unfold B1I;decide
  have h:=KX (Wu b (by omega)) pr
  omega
 ·intro hb
  have pr:B1I (4) (1) (4) (6) (9) (12) (32):=by unfold B1I;decide
  have h:=KX (Wu b (by omega)) pr
  omega
 ·intro hb
  have pr:B1I (5) (1) (6) (14) (13) (12) (56):=by unfold B1I;decide
  have h:=KX (Wu b (by omega)) pr
  omega
end
end ProximityPrize.SubmissionBinaryLower.FifthJet.ABt
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
section
set_option maxHeartbeats 1500000
open Polynomial ubQ
noncomputable section
def ABt.utW (m z b ν T:ℤ):Prop:=
 (m=0→z=0→(if b≤0 then 11*b else -9*b)≤T)∧
 (m=0→0<z→2*min 0 b≤T)∧
 (m=1→ABt.MtB b ν T)∧
 (2≤m→5*ν-6≤T)
namespace Native
open ABt
variable {F:Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable {d:AEP (FractionRing F[X])}
variable (N:Native (F:=F) d)
include N
theorem SKM (p:AZk E)
  (src:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (infty:∀ a:F[X],p.ord (φ a)= -(a.natDegree:ℤ))
  (s:Coeff E) (J e:F[X]) (hJ:φ J≠0) (he:φ e≠0)
  (hg:g s (φ J/φ e)≠0)
  (ns:∀ z:E,z^2≠φ J/φ e) (zero:CMr s (φ J/φ e)=0)
  (ha:φ ((J*e).derivative)≠0) (P:ℤ)
  (hz:2*(e.natDegree:ℤ)≤P) (deg:e.natDegree≤J.natDegree)
  (Kw:∀ i:ℕ,((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  p.lb (DE5 s u A) (-24*P):=by
 have xn:φ (X:F[X])≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr X_ne_zero
 have xt:p.ord (φ X)= -1:=by rw[infty,natDegree_X];norm_num
 have q (i:ℕ):p.lb (φ e*φ (hasseDeriv i J)+φ J*φ (hasseDeriv i e)) (-P):=by
  right
  rw[← map_mul,← map_mul,← map_add,infty]
  exact neg_le_neg (Kw i)
 dsimp only
 rw[← N.Brc J e] at ha ⊢
 have uo:p.ord (φ J/φ e)≤0:=by rw[p.div hJ he,infty,infty];omega
 apply SKH s (φ J/φ e) d (φ J) (φ e) p (N.u9J src) xn xt
  (mul_div_cancel₀ _ he) (div_ne_zero hJ he) hg ns zero ha uo hz (by omega)
 ·exact Or.inr (infty e).ge
 ·rw[N.ApW,N.ApW]
  exact q 1
 ·rw[N.map2,N.map2]
  exact q 2
 ·rw[N.D8p,N.D8p]
  exact q 3
 ·rw[N.D8q,N.D8q]
  exact q 4
theorem SDk (p:AZk E)
  (src:∀ v:E,∃ a b:E,v=a^2+φ X*b^2)
  (x:F) (BbG:∀ a:F[X],p.ord (φ a)=(a.rootMultiplicity x:ℤ))
  (s:Coeff E) (J e:F[X]) (hJ:φ J≠0) (he:φ e≠0)
  (ha:φ ((J*e).derivative)≠0)
  (du:d.d1 (φ J/φ e)≠0) (ns:∀ z:E,z^2≠φ J/φ e)
  (hg:g s (φ J/φ e)≠0) (WU:p.ord (φ J)=1→p.ord (φ e)=0)
  (f:E) (fn:f≠0) (fp:f+1≠0) (hf:g s (φ J/φ e)=φ J/φ e/f)
  (zero:CMr s (φ J/φ e)=0):
  let A:=φ ((J*e).derivative)
  let u:=φ J/φ e
  let m:=p.ord (φ J)
  DE5 s u A≠0→utW m (p.ord (φ e)) (p.ord f) (p.ord (f+1)) (p.ord (DE5 s u A)):=by
 dsimp only
 intro hn
 by_cases hm:p.ord (φ J)=1
 ·obtain ⟨av,us,_⟩:=(N.uye p src x BbG s J e hJ he ha hg).2.2.2.2.2.2 hm (WU hm)
  exact ⟨fun h=>by omega,fun h=>by omega,fun _=>
   Slc s (φ J/φ e) _ p (div_ne_zero hJ he) us hg ha av hn ns zero fn fp hf,fun h=>by omega⟩
 classical
 have xn:φ (X-C x)≠0:=
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
 have xt:p.ord (φ (X-C x))=1:=by
  rw[BbG,rootMultiplicity_X_sub_C];simp
 have regular (a:F[X]):0≤p.ord (φ a):=by rw[BbG];exact Int.natCast_nonneg _
 have den:p.lb (φ e) 0:=Or.inr (regular _)
 have jd:=p.umY d (N.ulb src x) xn xt (φ J) (Or.inr (regular _))
 have ed:=p.umY d (N.ulb src x) xn xt (φ e) den
 have base:p.lb (φ J) 0:=Or.inr (regular _)
 have q {x y:E} (hx:p.lb x 0) (hy:p.lb y 0):
   p.lb (φ e*x+φ J*y) 0:=((den.mul hx).weaken (by decide)).add ((base.mul hy).weaken (by decide))
 obtain ⟨b,c,r⟩:=p.DZs d den ed.1 ed.2.1 ed.2.2.1 (q jd.1 ed.1)
  (q jd.2.1 ed.2.1) (q jd.2.2.1 ed.2.2.1) (q jd.2.2.2 ed.2.2.2)
 have az:p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))):=by
  rw[N.Brc]
  exact Or.inr (le_refl _)
 have mt:=p.mul hJ he
 rw[← map_mul] at mt
 have hd:=(p.Brb d (N.ulb src x) xn (Or.inl xt)
   (φ (J*e)) (p.ord (φ (J*e))) (Or.inr (le_refl _))).1
 rw[N.ApW,hasseDeriv_one] at hd
 have low:=hd.resolve_left ha
 have z0:=regular e
 have am:p.ord (φ J)-1≤p.ord (φ ((J*e).derivative)):=by omega
 have fh:φ J/φ e/g s (φ J/φ e)=f:=by
  rw[hf]
  exact div_div_cancel₀ (div_ne_zero hJ he)
 rw[←N.Brc] at ha am
 have a0:=regular ((J*e).derivative)
 rw[←N.Brc] at a0
 rw[←N.Brc] at hn ⊢
 let u:=φ J/φ e
 let A:=φ e*d.d1 (φ J)+φ J*d.d1 (φ e)
 have hc:=N.ulb src x
 have heq:φ e*u=φ J:=mul_div_cancel₀ _ he
 have un:=div_ne_zero hJ he
 have av:p.lb A 0:=Or.inr a0
 have B:=b.weaken (m:=0) (by decide)
 have C':=c.weaken (m:=0) (by decide)
 have D:=r.weaken (m:=0) (by decide)
 have uo:=p.div hJ he
 have go:=p.div un hg
 rw[fh] at go
 refine ⟨?_,?_,fun h=>False.elim (hm h),?_⟩
 ·intro j0 e0
  have us:p.ord u=0:=by unfold u;omega
  have os:p.ord (g s u)= -p.ord f:=by unfold u;omega
  exact (SUj s u d (φ J) (φ e) p hc xn xt heq un du hg ns us zero ha av B C' D den os).resolve_left hn
 ·intro j0 ep
  have q:=(R9k s u d (φ J) (φ e) p hc xn xt heq un hg ns zero ha ep rfl
   (by unfold u;omega) av B C' D).resolve_left hn
  rw[fh] at q
  exact q
 ·intro hm2
  exact (SQg s u d (φ J) (φ e) p hc xn xt heq un hg ns zero ha fh fp hm2 z0 rfl uo am B C' D).resolve_left hn
end Native
end
end
section
open Polynomial ubQ ABt
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
def ABt.uBRc (J e:F[X]) (f:E) (H Z Y δ:ℤ):Prop:=
 ∃ v:E,v≠0∧4*H*Mb v≤24*(8*Z+Y)∧
  ∀ x:F,utW (J.rootMultiplicity x:ℤ) (e.rootMultiplicity x:ℤ)
   (ord x f) (ord x (f+1)) (ord x v)
theorem ABt.uCZv (J e:F[X]) (hJ:J≠0) (he:e≠0)
  (ha:(J*e).derivative≠0)
  (WU:∀ x:F,(J.rootMultiplicity x:ℤ)=1→(e.rootMultiplicity x:ℤ)=0)
  (f:E) (fn:f≠0) (f1:f+1≠0)
  (H Z Y:ℤ) (hh:0<H) (hz:Z=H*(e.natDegree:ℤ)) (hy:0≤Y)
  (Kw:∀ i:ℕ,4*H*((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤8*Z+Y)
  (deg:e.natDegree≤J.natDegree) (gate:CRY J e f) (res:¬uADh J e f):
  uBRc J e f H Z Y (H*(Mb f-4*((J.natDegree:ℤ)-(e.natDegree:ℤ)))):=by
 obtain ⟨d,N⟩:=us7 F
 have hx:∀ P:F[X],P≠0→φ P≠0:=fun P hp=>
  (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
 have ip (a:F[X]):(infinity F).ord (φ a)= -(a.natDegree:ℤ):=
  congrArg Neg.neg (AAJ a)
 have ep (x:F) (a:F[X]):(finite x).ord (φ a)=(a.rootMultiplicity x:ℤ):=
  AKm x a
 let u:=φ J/φ e
 let A:=φ ((J*e).derivative)
 have hn:A≠0:=hx _ ha
 have un:u≠0:=div_ne_zero (hx J hJ) (hx e he)
 obtain ⟨du,ns⟩:=N.u8P J e (hx e he) ha
 obtain ⟨s,hs',EI0⟩:=gate
 have hs:u/f=g s u:=hs'.symm
 have hg:g s u≠0:=by rw[← hs];exact div_ne_zero un fn
 let P:=(8*Z+Y)/(4*H)
 have hp:2*(e.natDegree:ℤ)≤P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[hz]
  linarith
 have Bbg (i:ℕ):((e*hasseDeriv i J+J*hasseDeriv i e).natDegree:ℤ)≤P:=by
  apply (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mpr
  rw[mul_comm]
  exact Kw i
 have cost:P*(4*H)≤8*Z+Y:=
  (Int.le_ediv_iff_mul_le (by omega:0<4*H)).mp (le_refl P)
 by_cases z:Il6 s u A=0
 ·exact False.elim (res ⟨s,hs.symm,EI0,z⟩)
 have EJi:CMr s u=0:=by
  change B1Y s u A=0 at EI0
  unfold B1Y at EI0
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp EI0).resolve_right (pow_ne_zero 3 hg))).resolve_left (pow_ne_zero 21 hn)
 have raw:EYg s u≠0:=by
  intro x
  apply z
  unfold Il6
  rw[x,mul_zero,zero_div]
 have cn:=SM9 s u A un hg hn ns EJi raw
 refine ⟨DE5 s u A,cn,?_,?_⟩
 ·have q1:=N.SKM (infinity F) ukv ip s J e
   (hx J hJ) (hx e he) hg ns EJi hn P hp deg Bbg
  have high: -24*P≤ -Mb (DE5 s u A):=q1.resolve_left cn
  linarith only[mul_le_mul_of_nonneg_left high hh.le,cost]
 ·intro x
  rw[←ep x J,←ep x e]
  exact N.SDk (finite x) ukv x (ep x)
   s J e (hx J hJ) (hx e he) hn du ns hg (fun t=>by rw[ep];rw[ep] at t;exact WU x t)
   f fn f1 hs.symm EJi cn
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitPDCNative47
