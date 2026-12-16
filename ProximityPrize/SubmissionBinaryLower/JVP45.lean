import ProximityPrize.SubmissionBinaryLower.GroupOfJINative45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]



/-- A fifth-degree expression in the eight coordinates of g+u. -/
def VP45 (x0 x1 x2 x3 x4 x5 x6 x7 u : F) : F :=
  let a := x0+x1+x2+x3+x4+x5+x6+x7+u
  let a1 := x1+x3+x5+x7+u
  let a2 := x2+x3+x6+x7
  let a3 := x3+x7
  let m := a2*(x0+x1+x2+x3)+a3^2
  let k := a2*(x1+x3)+a3*(x0+x1+x2+x3)
  let l := a3*(x1+x3)+(x0+x1+x2+x3)^2
  m*(a^2*(a+a1+a2+a3)+(a+a1)^3) + k*(a^2*(a+a1+a2)+a*(a+a1)^2) + l*a^2*(a+a1)

def rawP45 (s : Coeff F) (u : F) : F :=
  VP45 (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^4*s.e^8)
    (u^5*s.h^8) (u^6*s.i^8) (u^7*s.j^8) u

def jetP45 (s : Coeff F) (u A : F) : F := A^15*rawP45 s u / (u^9*(g s u)^5)

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial

