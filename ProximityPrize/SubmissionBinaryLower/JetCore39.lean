import ProximityPrize.SubmissionBinaryLower.JetPole39
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section

namespace Trial
variable {F : Type*} [Field F] [CharP F 2]
variable (s : Coeff F) (u : F)

def raw : F := u^4*(g3 s u)^2 + g2 s u*(lowPart s u+u)
def alt : F := c0 s u*c2 s u+u^4*(c3 s u)^2
def psiV (A : F) : F := A^10*raw s u / (u^4*(g s u)^2)
def auxV (A : F) : F := A^6*alt s u / (u^2*(g s u)^2)

theorem low_eq : lowPart s u + u = (g s u+u) + u^4*g4 s u := by
  rw [g_split]
  linear_combination -CharTwo.two_eq_zero (R:=F)*(u^4*g4 s u)
theorem alt_eq : alt s u = (g s u+u*g1 s u)*(g2 s u+u*g3 s u)+u^2*(g2 s u)^2 := by
  unfold alt g g1 g2 g3
  rw [add_pow_char _ _ 2]
  linear_combination -CharTwo.two_eq_zero (R:=F)*(
    u*(c1 s u*c2 s u+c0 s u*c3 s u)+
    u^2*(2*c1 s u*c3 s u+(c2 s u)^2)+2*u^3*c2 s u*c3 s u+2*u^4*(c3 s u)^2)

private theorem pair_zero {u a b : F} (ns : ∀ z : F, z^2 ≠ u) (h : a^2+u*b^2=0) : a = 0 := by
  by_cases z : b = 0
  · rw [z,zero_pow (by decide : 2≠0),mul_zero,add_zero] at h
    exact (sq_eq_zero_iff).mp h
  exfalso
  apply ns (a/b)
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero 2 z)).mpr
  linear_combination h-CharTwo.two_eq_zero (R:=F)*(u*b^2)
private theorem four_zero {u a b c d : F} (ns : ∀ z : F, z^2 ≠ u)
    (h : a^4+u*b^4+u^2*c^4+u^3*d^4=0) : a=0 := by
  apply pair_zero (b:=c) ns
  apply pair_zero (b:=b^2+u*d^2) ns
  rw [add_pow_char _ _ 2, add_pow_char _ _ 2]
  convert h using 1
  ring

private theorem fourth (x y : F) : (x+y)^4=x^4+y^4 := by
  simpa using add_pow_char_pow x y 2 2

theorem alt_reduced (ns : ∀ z : F, z^2≠u) (zero : raw s u=0) :
    alt s u=u^4*(s.e^8*c2 s u+s.d^8*c3 s u) := by
  let L := s.c^2+u*s.i^2
  let R := s.d^2+u*s.j^2
  have l4 : c2 s u=L^4 := by unfold L c2; rw [fourth]; ring
  have r4 : c3 s u=R^4 := by unfold R c3; rw [fourth]; ring
  have A := four_zero (a:=L*s.a^2+u*R*s.d^2+u*R^2)
    (b:=L*(s.b^2+1)+R*s.a^2)
    (c:=L*s.c^2+R*(s.b^2+1)) (d:=L*s.d^2+R*s.c^2) ns
  have h : L*s.a^2+u*R*s.d^2+u*R^2=0 := by
    apply A
    unfold raw g2 g3 lowPart at zero
    rw [l4,r4] at zero
    simp only [fourth,one_pow,mul_pow]
    convert zero using 1
    ring
  have h4 := congrArg (fun x : F => x^4) h
  simp only [fourth,zero_pow (by decide : 4≠0)] at h4
  unfold alt c0
  rw [l4,r4]
  linear_combination h4-CharTwo.two_eq_zero (R:=F)*(u^4*R^4*s.d^8)

end Trial
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
