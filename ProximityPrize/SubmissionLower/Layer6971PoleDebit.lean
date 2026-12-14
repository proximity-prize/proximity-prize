import ProximityPrize.SubmissionLower.Layer6971PoleTests

set_option Elab.async false
namespace Koala6971.PolePower
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open K1_13_4_2_3_1 (SmallerTests reduced_tests)
open scoped Polynomial BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
def shorter (a : Shape) (u : ℕ) : Shape := ⟨a.b+a.j-u,0,0⟩
def debit (a : Shape) (u C : ℕ) :=
  ∑ q ∈ Finset.range (a.b+1),
    (gradeLength a.b a.j u q-q) * gradeCount a q * (C+1+(a.b-q))

def Clearing (a : Shape) (C : ℕ) (V : Submodule Geom PhysicalRow) : Prop :=
  ∀ (α : Geom) (N D : Polynomial Geom), D ≠ 0 →
    N.natDegree ≤ 1 → D.natDegree ≤ 1 →
    let z₀ : GenericSeed := algebraMap (Polynomial Geom) GenericSeed N /
      algebraMap (Polynomial Geom) GenericSeed D
    ∃ p : ∀ q : Fin (a.b+1), PhysicalRow →ₗ[Geom] (JetCoeff a q.val → Polynomial Geom),
      ∀ F ∈ V,
      (∀ e ∈ (centered z₀ F).support, admissible a e) ∧
      ∀ (q : Fin (a.b+1)) (c : JetCoeff a q.val),
        (p q F c).natDegree ≤ C+(a.b-q.val) ∧
        algebraMap (Polynomial Geom) GenericSeed (p q F c) =
        (algebraMap (Polynomial Geom) GenericSeed D)^(a.b-q.val) * localCoeff a α q.val c (centered z₀ F)
















































































































end
end Koala6971.PolePower

