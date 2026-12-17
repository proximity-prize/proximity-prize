import ProximityPrize.SubmissionLower.Link09Taper

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace Jet91
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open scoped Pointwise

structure Wide where
  L : Shape
  u : ℕ
  v : ℕ

def Wide.H (W : Wide) := W.u + W.v

def Valid (A : Shape) (W : Wide) : Prop :=
  W.L.j ≤ W.L.b ∧ 3*W.L.t ≤ W.L.j ∧ 2*W.H+2*W.v*A.t ≤ W.L.t ∧
  W.L.j+W.H+2*W.v*A.b ≤ W.L.b+4*W.H+2*W.v*A.j ∧
  3*W.L.t+4*W.H+2*W.v*A.j ≤ W.L.j+6*W.H+6*W.v*A.t

def Scale (n : ℕ) (W : Wide) : Wide := ⟨W.L.scale n,n*W.u,n*W.v⟩
def Plus (P Q : Wide) : Wide := ⟨P.L.plus Q.L, P.u+Q.u, P.v+Q.v⟩

def Allowed (A : Shape) (W : Wide) (m : Exponent) : Prop :=
  m 0 + m 1 + m 2 + m 3 + m 4 + 2*(m 4 - W.u)*A.b ≤ W.L.b ∧
  m 1 + 2*m 2 + 3*m 3 + 4*m 4 + 2*(m 4 - W.u)*A.j ≤ W.L.j ∧
  m 3 + 2*m 4 + 2*(m 4 - W.u)*A.t ≤ W.L.t ∧ m 4 ≤ W.H

def latticePoints (A : Shape) (W : Wide) : Set Exponent := {m | Allowed A (Scale 2 W) m}

theorem scale_H (n : ℕ) (W : Wide) : (Scale n W).H = n*W.H := Nat.mul_add _ _ _ |>.symm
theorem plus_H (P Q : Wide) : (Plus P Q).H = P.H + Q.H := by
  simp only [Plus,Wide.H]; omega

theorem coords (A : Shape) (W : Wide) (m : Exponent) : m ∈ latticePoints A W ↔
    m 0 + m 1 + m 2 + m 3 + m 4 + 2*(m 4 - 2*W.u)*A.b ≤ 2*W.L.b ∧
    m 1 + 2*m 2 + 3*m 3 + 4*m 4 + 2*(m 4 - 2*W.u)*A.j ≤ 2*W.L.j ∧
    m 3 + 2*m 4 + 2*(m 4 - 2*W.u)*A.t ≤ 2*W.L.t ∧ m 4 ≤ 2*W.H := by
  change Allowed A (Scale 2 W) m ↔ _
  rw [Allowed,scale_H]
  rfl

theorem finite (A : Shape) (W : Wide) : (latticePoints A W).Finite := by
  refine (Finsupp.finite_of_degree_le (2 * W.L.b)).subset ?_
  intro m hm
  rw [Set.mem_ofPred_eq, Finsupp.degree_eq_sum, Fin.sum_univ_five]
  exact le_trans (Nat.le_add_right _ _) ((coords A W m).mp hm).1

instance (A : Shape) (W : Wide) : Finite (latticePoints A W) := (finite A W).to_subtype

end Jet91
