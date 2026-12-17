import ProximityPrize.SubmissionLower.Jet91Caps

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace Jet91
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open scoped Pointwise

theorem lam_H (p : Shape) (k : ℕ) : (lam p k).H = 1+k := by
  simp only [lam,Wide.H]; omega

theorem valid_gamma {p : Shape} (hb : p.j ≤ p.b) (hj : 3*p.t+3 ≤ p.j) (ht : 2 ≤ p.t) :
    Valid (delta p) (gamma p) := by
  simp only [Valid,delta,gamma,Wide.H,Contact83Low48BentSupport.graph]
  omega

theorem valid_lam {p : Shape} (hb : p.j ≤ p.b) (hj : 3*p.t+3 ≤ p.j) (ht : 2 ≤ p.t)
    {k : ℕ} (hk : 3 ≤ k) : Valid (delta p) (lam p k) := by
  have eh := Contact83Low48BentSupport.lifted_chamber hb hj hk
  unfold Valid
  refine ⟨eh.1,eh.2.1,?_⟩
  let v := k/2
  have hd : 2*v ≤ k := by unfold v; omega
  have e (x : ℕ) : k*x = (k-2*v)*x+2*(v*x) := by
    rw [←Nat.mul_assoc,←Nat.add_mul,Nat.sub_add_cancel hd]
  have eB : 1+k*(p.b-1) = 1+k+(k-2*v)*(p.b-2)+2*(v*(p.b-2)) := by
    rw [show p.b-1=p.b-2+1 by omega,Nat.mul_add,Nat.mul_one,e (p.b-2)]
    omega
  have eJ : 4+k*(p.j-2) = 4+4*k+(k-2*v)*(p.j-6)+2*(v*(p.j-6)) := by
    rw [show p.j-2=p.j-6+4 by omega,Nat.mul_add,Nat.mul_comm k 4,e (p.j-6)]
    omega
  have eT : 2+k*p.t = 2+2*k+(k-2*v)*(p.t-2)+2*(v*(p.t-2)) := by
    have hh := Nat.mul_sub_left_distrib k p.t 2
    rw [Nat.mul_comm k 2] at hh
    have htk := Nat.mul_le_mul_right k ht
    rw [Nat.mul_comm p.t k] at htk
    have := e (p.t-2)
    omega
  have hx := Nat.mul_le_mul_left (k-2*v) (show p.j-6 ≤ p.b-2 by omega)
  have hy := Nat.mul_le_mul_left (k-2*v) (show 3*(p.t-2) ≤ p.j-6 by omega)
  rw [Nat.mul_left_comm] at hy
  rw [lam_H]
  simp only [lam,delta,Contact83Low48BentSupport.lifted,Nat.mul_assoc]
  dsimp [v] at *
  omega

end Jet91
