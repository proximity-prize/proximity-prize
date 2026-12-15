import ProximityPrize.SubmissionBinaryLower.PDCubic47
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

theorem shiftVP47 (x0 x1 x2 x3 x4 x5 x6 x7 u : F) (z : Gpoly x0 x1 x2 x3 x6 x7=0)
    (zt : oddG47 x0 x1 x2 x3 x6 x7=0) :
    let a := x2+x3+x6+x7
    let b := x3+x7
    let c := x0+x1+x2+x3
    let d := x1+x3
    let m := a*c+b^2
    let k := a*d+b*c
    let l := b*d+c^2
    let P := x1+x3+x5+x7+u
    let R := x0+x2+x4+x6
    VP45 x0 x1 x2 x3 x4 x5 x6 x7 u =
      (m+k+l)*(P^2*x4+R^2*x6)+k*(P^2*x3+R^2*(x5+u))+l*(P^2*x2+R^2*x4) := by
  intro a b c d m k l P R
  obtain ⟨G,T,_⟩ := components47 x0 x1 x2 x3 x6 x7 z zt
  have gp : m*x0+k*(x0+x7)+l*(x0+x6)=0 := by
    unfold m k l a b c d
    linear_combination G+T+CharTwo.two_eq_zero (R:=F)*(-x0^2*x1+x0^2*x6+x0^2*x7-2*x0*x1^2-2*x0*x1*x2-3*x0*x1*x3+2*x0*x1*x6+x0*x1*x7-x0*x2^2-3*x0*x2*x3+x0*x2*x6-2*x0*x3^2+x0*x3*x6+x0*x3*x7+x0*x7^2-x1^3-3*x1^2*x2-5*x1^2*x3-2*x1^2*x7-3*x1*x2^2-10*x1*x2*x3-2*x1*x2*x7-9*x1*x3^2-x1*x3*x6-5*x1*x3*x7+x1*x6*x7+x1*x7^2-x2^3-5*x2^2*x3-x2^2*x7-9*x2*x3^2-x2*x3*x6-4*x2*x3*x7-6*x3^3-x3^2*x6-5*x3^2*x7+x3*x6*x7)
  have gr : m*x2+k*(x1+x2)+l*(x0+x2)=0 := by
    unfold m k l a b c d
    linear_combination G+T+CharTwo.two_eq_zero (R:=F)*(-x0^2*x1-x0^2*x3-2*x0*x1^2-2*x0*x1*x2-4*x0*x1*x3-3*x0*x2*x3-4*x0*x3^2-x0*x3*x6-2*x0*x3*x7-x1^3-2*x1^2*x2-4*x1^2*x3-x1^2*x7-x1*x2^2-6*x1*x2*x3-8*x1*x3^2-2*x1*x3*x6-5*x1*x3*x7-2*x2^2*x3-6*x2*x3^2-x2*x3*x6-2*x2*x3*x7-6*x3^3-2*x3^2*x6-6*x3^2*x7-x3*x7^2)
  let f := x0+x1+x2+x3+x4+x5+x6+x7+u
  have fp : f=P+R := by unfold f P R; ring
  have sum : f+P=R := by rw [fp,add_comm P R,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have sq : f^2=P^2+R^2 := by rw [fp,add_pow_char _ _ 2]
  have a0 : f^2*(R+a+b)+R^3=P^2*(x0+x4)+R^2*(x2+x6) := by
    have e : R+a+b=x0+x4 := by
      unfold R a b
      linear_combination CharTwo.two_eq_zero (R:=F)*(x2+x3+x6+x7)
    have h : x2+x6+R=x0+x4 := by
      unfold R
      linear_combination CharTwo.two_eq_zero (R:=F)*(x2+x6)
    rw [sq,e,←h]
    linear_combination CharTwo.two_eq_zero (R:=F)*R^3
  have a1 : f^2*(R+a)+f*R^2=P^2*(x0+x4+x3+x7)+R^2*(x1+x2+x5+x6+u) := by
    have e : R+a=x0+x4+x3+x7 := by
      unfold R a
      linear_combination CharTwo.two_eq_zero (R:=F)*(x2+x6)
    have h : x1+x2+x5+x6+u= P+a := by
      unfold P a
      linear_combination -CharTwo.two_eq_zero (R:=F)*(x3+x7)
    rw [sq,h,←e,fp]
    linear_combination CharTwo.two_eq_zero (R:=F)*R^3
  have a2 : f^2*R=P^2*(x0+x2+x4+x6)+R^2*(x0+x2+x4+x6) := by
    rw [sq,mul_comm (P^2+R^2)]
    change R*(P^2+R^2)=P^2*R+R^2*R
    ring
  change m*(f^2*(f+P+a+b)+(f+P)^3)+k*(f^2*(f+P+a)+f*(f+P)^2)+l*f^2*(f+P)=_
  rw [sum,a0,a1,mul_assoc l,a2]
  linear_combination P^2*gp+R^2*gr

omit [CharP F 2] in
theorem triple47 (p : Place F) (L m a b c x y z u v w : F) (q : ℤ)
    (a3 : a^3=m^2*u) (b3 : b^3=m^2*v) (c3 : c^3=m^2*w)
    (x3 : p.lb (L*(u*x^3)) q) (y3 : p.lb (L*(v*y^3)) q)
    (z3 : p.lb (L*(w*z^3)) q) : p.lb (L*((a*x+b*y+c*z)^3/m^2)) q := by
  by_cases hn : m=0
  · left; simp [hn]
  by_cases ln : L=0
  · left; simp [ln]
  have lower (a x u : F) (h : a^3=m^2*u) (g : p.lb (L*(u*x^3)) q) :
      p.lb (a*x) ((q+2*p.ord m-p.ord L+2)/3) := by
    by_cases zero : a*x=0
    · exact Or.inl zero
    have h1 : (a*x)^3=m^2*(u*x^3) := by rw [mul_pow,h,mul_assoc]
    have hn' : u*x^3≠0 := by
      intro hx
      rw [hx,mul_zero] at h1
      exact pow_ne_zero 3 zero h1
    have ho := congrArg p.ord h1
    rw [p.pow zero,p.mul (pow_ne_zero 2 hn) hn',p.pow hn] at ho
    have g1 := g.resolve_left (mul_ne_zero ln hn')
    rw [p.mul ln hn'] at g1
    right; omega
  have s := ((lower a x u a3 x3).add (lower b y v b3 y3)).add (lower c z w c3 z3)
  by_cases h : a*x+b*y+c*z=0
  · left; simp [h]
  right
  rw [p.mul ln (div_ne_zero (pow_ne_zero 3 h) (pow_ne_zero 2 hn)),
    p.div (pow_ne_zero 3 h) (pow_ne_zero 2 hn),p.pow h,p.pow hn]
  have := s.resolve_left h
  omega

def rawM47 (s : Coeff F) (u : F) : F :=
    (u^2*s.c^8+u^3*s.d^8+u^6*s.i^8+u^7*s.j^8)*(s.a^8+u*(s.b+1)^8+u^2*s.c^8+u^3*s.d^8)
      +(u^3*s.d^8+u^7*s.j^8)^2

def scale47 (s : Coeff F) (u A : F) : F := A^24/(u^15*g s u^11)

def jetC47 (s : Coeff F) (u A : F) : F :=
    scale47 s u A * ((rawP45 s u)^3/(rawM47 s u)^2)

theorem jetC47_nonzero (s : Coeff F) (u A : F) (hu : u≠0) (hg : g s u≠0) (an : A≠0)
    (ns : ∀ z : F, z^2≠u) (zero : tri45 s u=0) (nz : rawP45 s u≠0) :
    jetC47 s u A≠0 := by
  obtain ⟨z,zt⟩ := zeroG47 s u hu ns zero
  have mn : rawM47 s u≠0 := by
    intro hz
    obtain ⟨_,_,_,hk,hl⟩ := components47 _ _ _ _ _ _ z zt
    unfold rawM47 at hz
    rw [hz,zero_pow (by decide : 2≠0),zero_mul] at hk hl
    have kz := (pow_eq_zero_iff (by decide : 3≠0)).mp hk
    have lz := (pow_eq_zero_iff (by decide : 3≠0)).mp hl
    apply nz
    dsimp only [rawP45,VP45]
    rw [hz,kz,lz]
    ring
  exact mul_ne_zero (div_ne_zero (pow_ne_zero 24 an)
    (mul_ne_zero (pow_ne_zero 15 hu) (pow_ne_zero 11 hg)))
    (div_ne_zero (pow_ne_zero 3 nz) (pow_ne_zero 2 mn))

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
