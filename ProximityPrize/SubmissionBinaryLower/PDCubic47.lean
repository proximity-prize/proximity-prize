import ProximityPrize.SubmissionBinaryLower.JVP45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]
private theorem cubic_id47 (a b c d e t : F)
    (G : (a*c+b^2)*e+(a*d+b*c)*d+(b*d+c^2)*c=0)
    (T : (a*c+b^2)*t+(a*d+b*c)*e+(b*d+c^2)*d=0) :
    (a*c+b^2+(a*d+b*c)+(b*d+c^2))^3 = (a*c+b^2)^2*((a+b+e+t)*(c+d+e+t)+(b+t)^2) ∧
    (a*d+b*c)^3=(a*c+b^2)^2*(a*t+b*e) ∧
    (b*d+c^2)^3=(a*c+b^2)^2*(d*t+e^2) := by
  refine ⟨?_,?_,?_⟩
  · linear_combination (a^2*c+a^2*d+a*b^2+a*b*d+a*c^2+a*c*e+b^3+b^2*d+b^2*e+b*c^2+b*c*d+c^3)*G+(a^2*c+a*b^2+a*b*c+a*c^2+a*c*d+b^3+b^2*c+b^2*d)*T+CharTwo.two_eq_zero (R:=F)*(a^3*c^2*d-a^3*c^2*e-a^3*c^2*t+a^3*c*d^2-a^3*c*d*e+2*a^2*b^2*c*d-2*a^2*b^2*c*e-2*a^2*b^2*c*t+a^2*b^2*d^2-a^2*b^2*d*e+a^2*b*c^3+3*a^2*b*c^2*d-a^2*b*c^2*e-2*a^2*b*c^2*t+3*a^2*b*c*d^2-a^2*b*c*d*e+a^2*b*d^3+a^2*c^4+2*a^2*c^3*d-a^2*c^3*e-a^2*c^3*t+a^2*c^2*d^2-a^2*c^2*d*e-a^2*c^2*d*t-a^2*c^2*e^2-a^2*c^2*e*t-a^2*c^2*t^2-a^2*c*d^2*e+a*b^4*d-a*b^4*e-a*b^4*t+2*a*b^3*c^2+4*a*b^3*c*d-2*a*b^3*c*e-4*a*b^3*c*t+2*a*b^3*d^2-a*b^3*d*e+4*a*b^2*c^3+7*a*b^2*c^2*d-2*a*b^2*c^2*e-2*a*b^2*c^2*t+3*a*b^2*c*d^2-2*a*b^2*c*d*e-2*a*b^2*c*d*t-2*a*b^2*c*e^2-2*a*b^2*c*e*t-2*a*b^2*c*t^2+a*b^2*d^3-a*b^2*d^2*e+3*a*b*c^4+4*a*b*c^3*d-a*b*c^3*e+2*a*b*c^2*d^2-2*a*b*c^2*d*e-a*b*c*d^3+a*c^5+a*c^4*d-a*c^4*e-a*c^3*d^2+b^5*c+b^5*d-b^5*e-2*b^5*t+3*b^4*c^2+2*b^4*c*d-b^4*c*e-b^4*c*t+b^4*d^2-b^4*d*e-b^4*d*t-b^4*e^2-b^4*e*t-b^4*t^2+3*b^3*c^3+4*b^3*c^2*d-b^3*c^2*e-2*b^3*c*d*e+3*b^2*c^4+b^2*c^3*d-b^2*c^3*e+b*c^5)
  · linear_combination (a^2*d+b^3)*G+(a^2*c+a*b^2)*T+CharTwo.two_eq_zero (R:=F)*(-a^3*c^2*t-a^3*c*d*e-2*a^2*b^2*c*t-a^2*b^2*d*e-a^2*b*c^2*e-a^2*c^3*d-a*b^4*t-2*a*b^3*c*e-a*b^3*d^2+a*b^2*c^2*d-b^5*e-b^4*c*d)
  · linear_combination (a*c*e+b^2*e+b*c*d+c^3)*G+(a*c*d+b^2*d)*T+CharTwo.two_eq_zero (R:=F)*(-a^2*c^2*d*t-a^2*c^2*e^2-a^2*c*d^2*e-2*a*b^2*c*d*t-2*a*b^2*c*e^2-a*b^2*d^2*e-2*a*b*c^2*d*e-a*b*c*d^3-a*c^4*e-a*c^3*d^2-b^4*d*t-b^4*e^2-2*b^3*c*d*e-b^2*c^3*e)

private theorem split47 {u a b : F} (ns : ∀ z : F, z^2≠u) (h : a^2+u*b^2=0) :
    u*b^2 = 0 := by
  by_cases z : b = 0
  · rw [z,zero_pow (by decide : 2≠0),mul_zero]
  exfalso
  apply ns (a/b)
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero 2 z)).mpr
  linear_combination h-CharTwo.two_eq_zero (R:=F)*(u*b^2)

def oddG47 (x0 x1 x2 x3 x6 x7 : F) : F :=
  x0^2*x1+x0^2*x3+x0*x2*x7+x0*x3*x6+x1^3+x1^2*x7+x1*x2*x6+x1*x3*x7+x2^2*x7+x3*x7^2

theorem zeroG47 (s : Coeff F) (u : F) (hu : u ≠ 0)
    (ns : ∀ z : F, z^2≠u) (zero : tri45 s u = 0) :
    Gpoly (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8)=0 ∧
    oddG47 (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8)=0 := by
  have zh := gpoly_expansion s u hu
  rw [zero,mul_zero] at zh
  refine ⟨zh.symm,?_⟩
  unfold Gpoly at zh
  generalize s.b+1 = b at zh ⊢
  let p0 := (s.a)^4*(s.a)^4*(s.a)^4+u^1*(s.a)^4*(s.a)^4*(s.c)^4+u^1*(s.a)^4*(b)^4*(b)^4+u^4*(s.a)^4*(s.c)^4*(s.i)^4+u^5*(s.a)^4*(s.d)^4*(s.j)^4+u^4*(b)^4*(b)^4*(s.i)^4+u^5*(b)^4*(s.c)^4*(s.j)^4+u^5*(b)^4*(s.d)^4*(s.i)^4+u^5*(s.c)^4*(s.c)^4*(s.i)^4+u^8*(s.c)^4*(s.j)^4*(s.j)^4
  let p1 := (s.a)^4*(s.a)^4*(b)^4+u^1*(s.a)^4*(s.a)^4*(s.d)^4+u^4*(s.a)^4*(s.c)^4*(s.j)^4+u^4*(s.a)^4*(s.d)^4*(s.i)^4+u^1*(b)^4*(b)^4*(b)^4+u^4*(b)^4*(b)^4*(s.j)^4+u^4*(b)^4*(s.c)^4*(s.i)^4+u^5*(b)^4*(s.d)^4*(s.j)^4+u^5*(s.c)^4*(s.c)^4*(s.j)^4+u^8*(s.d)^4*(s.j)^4*(s.j)^4
  have h : p0^2+u*p1^2=0 := by
    unfold p0 p1
    simp only [add_pow_char _ _ 2,mul_pow]
    convert zh.symm using 1
    ring
  have q := split47 ns h
  unfold p1 at q
  simp only [add_pow_char _ _ 2,mul_pow] at q
  unfold oddG47
  convert q using 1
  ring

theorem components47 (x0 x1 x2 x3 x6 x7 : F) (g0 : Gpoly x0 x1 x2 x3 x6 x7=0)
    (t0 : oddG47 x0 x1 x2 x3 x6 x7=0) :
    let a := x2+x3+x6+x7
    let b := x3+x7
    let c := x0+x1+x2+x3
    let d := x1+x3
    let e := x2+x3
    let m := a*c+b^2
    let k := a*d+b*c
    let l := b*d+c^2
    m*e+k*d+l*c=0 ∧ m*x3+k*e+l*d=0 ∧
    (m+k+l)^3=m^2*(x6*x0+x7^2) ∧ k^3=m^2*(a*x3+b*e) ∧ l^3=m^2*(d*x3+e^2) := by
  intro a b c d e m k l
  have g : m*e+k*d+l*c=0 := by
    unfold m k l a b c d e
    unfold Gpoly at g0
    linear_combination g0+CharTwo.two_eq_zero (R:=F)*(x0^2*x1+x0^2*x2+x0^2*x3+x0*x1^2+3*x0*x1*x2+4*x0*x1*x3+x0*x1*x7+2*x0*x2^2+4*x0*x2*x3+3*x0*x3^2+x0*x3*x7+2*x1^2*x2+3*x1^2*x3+x1^2*x7+2*x1*x2^2+6*x1*x2*x3+x1*x2*x7+5*x1*x3^2+x1*x3*x6+3*x1*x3*x7+x2^3+3*x2^2*x3+5*x2*x3^2+x2*x3*x6+3*x2*x3*x7+3*x3^3+x3^2*x6+3*x3^2*x7)
  have z : m*x3+k*e+l*d=0 := by
    unfold m k l a b c d e
    unfold oddG47 at t0
    linear_combination t0+CharTwo.two_eq_zero (R:=F)*(x0*x1^2+x0*x1*x2+2*x0*x1*x3+2*x0*x2*x3+2*x0*x3^2+x0*x3*x7+x1^2*x2+2*x1^2*x3+x1*x2^2+4*x1*x2*x3+x1*x2*x7+4*x1*x3^2+x1*x3*x6+2*x1*x3*x7+2*x2^2*x3+4*x2*x3^2+x2*x3*x6+2*x2*x3*x7+3*x3^3+x3^2*x6+3*x3^2*x7)
  have h6 : a+b+e+x3=x6 := by
    unfold a b e
    linear_combination CharTwo.two_eq_zero (R:=F)*(x2+2*x3+x7)
  have h0 : c+d+e+x3=x0 := by
    unfold c d e
    linear_combination CharTwo.two_eq_zero (R:=F)*(x1+x2+2*x3)
  have h7 : b+x3=x7 := by
    unfold b
    linear_combination CharTwo.two_eq_zero (R:=F)*x3
  have q := cubic_id47 a b c d e x3 g z
  rw [h6,h0,h7] at q
  exact ⟨g,z,q⟩

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
