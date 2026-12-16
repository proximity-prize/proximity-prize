import ProximityPrize.SubmissionBinaryLower.JVP45

-- Source unit JVPSplit45.lean
section UnitOfJVPSplit45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

def pT45 (x0 x1 x2 x3 x4 _x5 x6 x7 : F) : F :=
  x0*x0*x0+x0*x0*x4+x0*x1*x1+x0*x2*x4+x0*x2*x6+x0*x3*x3+x0*x4*x6+x1*x1*x2+x1*x1*x4+x1*x1*x6+x2*x2*x2+x2*x2*x6+x2*x4*x6+x2*x7*x7+x3*x3*x6+x4*x7*x7

def pW45 (x0 x1 x2 x3 x4 x5 x6 x7 : F) : F :=
  x0*x0*x0+x0*x0*x2+x0*x0*x4+x0*x0*x6+x0*x1*x1+x0*x3*x5+x0*x3*x7+x0*x5*x7+x0*x6*x6+x1*x1*x4+x1*x2*x5+x1*x2*x7+x1*x3*x4+x1*x3*x6+x1*x4*x7+x1*x5*x6+x2*x2*x4+x2*x2*x6+x2*x5*x7+x2*x6*x6+x2*x7*x7+x3*x4*x7+x3*x5*x6+x6*x7*x7

def pK45 (x0 x1 x2 x3 _x4 _x5 x6 x7 : F) : F :=
  x0*x3+x0*x7+x1*x2+x1*x6+x2*x7+x3*x6

theorem VP45_split (x0 x1 x2 x3 x4 x5 x6 x7 u : F) :
    VP45 x0 x1 x2 x3 x4 x5 x6 x7 u =
      (x1+x3+x5+x7+u)^2*pT45 x0 x1 x2 x3 x4 x5 x6 x7 +
      (x0+x2+x4+x6)^2*(pW45 x0 x1 x2 x3 x4 x5 x6 x7+u*pK45 x0 x1 x2 x3 x4 x5 x6 x7) := by
  let a := x0+x1+x2+x3+x4+x5+x6+x7+u
  let a1 := x1+x3+x5+x7+u
  let a2 := x2+x3+x6+x7
  let a3 := x3+x7
  let m := a2*(x0+x1+x2+x3)+a3^2
  let k := a2*(x1+x3)+a3*(x0+x1+x2+x3)
  let l := a3*(x1+x3)+(x0+x1+x2+x3)^2
  let R := x0+x2+x4+x6
  let I := x0+x4
  have t : m*I+k*(I+a3)+l*R = pT45 x0 x1 x2 x3 x4 x5 x6 x7 := by
    unfold m k l R I a2 a3 pT45
    linear_combination CharTwo.two_eq_zero (R:=F)*(x0^2*x1+2*x0^2*x2+2*x0^2*x3+x0^2*x6+x0^2*x7+3*x0*x1*x2+3*x0*x1*x3+x0*x1*x4+2*x0*x1*x6+2*x0*x1*x7+2*x0*x2^2+4*x0*x2*x3+x0*x2*x4+x0*x2*x6+x0*x2*x7+3*x0*x3^2+2*x0*x3*x4+2*x0*x3*x6+4*x0*x3*x7+x0*x4*x7+x0*x7^2+x1*x2^2+2*x1*x2*x3+2*x1*x2*x4+x1*x2*x6+x1*x2*x7+x1*x3^2+3*x1*x3*x4+2*x1*x3*x6+2*x1*x3*x7+x1*x4*x6+2*x1*x4*x7+x1*x6*x7+x1*x7^2+x2^2*x3+x2^2*x4+2*x2*x3^2+3*x2*x3*x4+x2*x3*x6+2*x2*x3*x7+x2*x4*x7+x3^3+3*x3^2*x4+x3^2*x6+2*x3^2*x7+x3*x4*x6+3*x3*x4*x7+x3*x6*x7+x3*x7^2)
  have w : pT45 x0 x1 x2 x3 x4 x5 x6 x7+m*R+k*a = pW45 x0 x1 x2 x3 x4 x5 x6 x7+u*pK45 x0 x1 x2 x3 x4 x5 x6 x7 := by
    unfold m R a k a2 a3 pT45 pW45 pK45
    linear_combination CharTwo.two_eq_zero (R:=F)*(x0^2*x3+x0^2*x7+x0*x1*x2+2*x0*x1*x3+x0*x1*x6+2*x0*x1*x7+x0*x2^2+3*x0*x2*x3+x0*x2*x4+2*x0*x2*x6+2*x0*x2*x7+3*x0*x3^2+x0*x3*x4+2*x0*x3*x6+3*x0*x3*x7+x0*x4*x6+x0*x4*x7+x0*x6*x7+x0*x7^2+x1^2*x2+x1^2*x3+x1^2*x6+x1^2*x7+x1*x2^2+3*x1*x2*x3+x1*x2*x4+2*x1*x2*x6+2*x1*x2*x7+2*x1*x3^2+x1*x3*x4+x1*x3*x5+2*x1*x3*x6+3*x1*x3*x7+x1*x3*u+x1*x4*x6+x1*x4*x7+x1*x5*x7+x1*x6^2+2*x1*x6*x7+x1*x7^2+x1*x7*u+x2^3+2*x2^2*x3+x2^2*x6+x2^2*x7+3*x2*x3^2+2*x2*x3*x4+x2*x3*x5+3*x2*x3*x6+4*x2*x3*x7+x2*x3*u+x2*x4*x6+x2*x4*x7+x2*x6*x7+x2*x7^2+x3^3+2*x3^2*x4+x3^2*x5+3*x3^2*x6+2*x3^2*x7+x3^2*u+x3*x4*x6+2*x3*x4*x7+x3*x5*x7+x3*x6^2+3*x3*x6*x7+x3*x7^2+x3*x7*u+x4*x7^2)
  have ra : a=R+a1 := by unfold a R a1; ring
  have h1 : a+a1=R := by rw [ra,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have h2 : R+a2=I+a3 := by
    unfold R a2 I a3
    linear_combination CharTwo.two_eq_zero (R:=F)*(x2+x6)
  have h3 : I+a3+a3=I := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have sq : a^2=R^2+a1^2 := by rw [ra,add_pow_char _ _ 2]
  change m*(a^2*(a+a1+a2+a3)+(a+a1)^3) + k*(a^2*(a+a1+a2)+a*(a+a1)^2) + l*a^2*(a+a1) =
    a1^2*pT45 x0 x1 x2 x3 x4 x5 x6 x7 + R^2*(pW45 x0 x1 x2 x3 x4 x5 x6 x7+u*pK45 x0 x1 x2 x3 x4 x5 x6 x7)
  rw [h1,h2,h3,← w,← t,sq]
  ring

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJVPSplit45

-- Source unit JVPG45.lean
section UnitOfJVPG45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]






end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJVPG45

-- Source unit JVPFloor45.lean
section UnitOfJVPFloor45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]


variable (p : Place F)


omit [CharP F 2] in
theorem lowerCoordP45 (s : Coeff F) (u : F) (hu : u ≠ 0) (us : p.ord u=1)
    {n : ℤ} (gp : p.lb (g s u) n) :
    p.lb (s.a^8) (n+(0-n)%8) ∧
    p.lb (u*s.b^8) (n+(1-n)%8) ∧
    p.lb (u^2*s.c^8) (n+(2-n)%8) ∧
    p.lb (u^3*s.d^8) (n+(3-n)%8) ∧
    p.lb (u^4*s.e^8) (n+(4-n)%8) ∧
    p.lb (u^5*s.h^8) (n+(5-n)%8) ∧
    p.lb (u^6*s.i^8) (n+(6-n)%8) ∧
    p.lb (u^7*s.j^8) (n+(7-n)%8) := by
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7⟩ := p.weight_lower s u hu (Or.inl us) n gp
  simp only [us,mul_one] at k0 k1 k2 k3 k4 k5 k6 k7
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply improve p k0
    omega
  · have q0 := improve p (b:=n-1+(1-n)%8) k1 (by omega)
    have pw := p.power_lb hu 1
    rw [us,pow_one] at pw
    exact (pw.mul q0).weaken (by omega)
  · have q0 := improve p (b:=n-2+(2-n)%8) k2 (by omega)
    have pw := p.power_lb hu 2
    rw [us] at pw
    exact (pw.mul q0).weaken (by omega)
  · have q0 := improve p (b:=n-3+(3-n)%8) k3 (by omega)
    have pw := p.power_lb hu 3
    rw [us] at pw
    exact (pw.mul q0).weaken (by omega)
  · have q0 := improve p (b:=n-4+(4-n)%8) k4 (by omega)
    have pw := p.power_lb hu 4
    rw [us] at pw
    exact (pw.mul q0).weaken (by omega)
  · have q0 := improve p (b:=n-5+(5-n)%8) k5 (by omega)
    have pw := p.power_lb hu 5
    rw [us] at pw
    exact (pw.mul q0).weaken (by omega)
  · have q0 := improve p (b:=n-6+(6-n)%8) k6 (by omega)
    have pw := p.power_lb hu 6
    rw [us] at pw
    exact (pw.mul q0).weaken (by omega)
  · have q0 := improve p (b:=n-7+(7-n)%8) k7 (by omega)
    have pw := p.power_lb hu 7
    rw [us] at pw
    exact (pw.mul q0).weaken (by omega)

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJVPFloor45
