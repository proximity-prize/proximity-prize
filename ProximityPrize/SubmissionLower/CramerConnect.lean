import ProximityPrize.SubmissionLower.Rows
import ProximityPrize.SubmissionLower.CramerSpace
import ProximityPrize.SubmissionLower.CramerUnique
import ProximityPrize.SubmissionLower.CramerMinor
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
noncomputable section
namespace Koala29.Cramer
open Finset Polynomial
open scoped Classical
variable {F α κ ι : Type*} [Field F] {U : Finset α} {I : Finset ι} {e : ℕ}

/-- Evaluate an augmented row at the solution with last coordinate one. -/
def solutionTest (p : α → Poly F) (z : α) : Rows F →ₗ[F] F where
  toFun r := r (p z, 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem solutionTest_ne (p : α → Poly F) (z : α) : solutionTest p z ≠ 0 := by
  intro h
  have ha := DFunLike.congr_fun h (LinearMap.snd F (Poly F) F)
  exact one_ne_zero (show (1:F) = 0 from ha)

theorem polynomial_rule
    (original : α → κ → Rows F) (p : α → Poly F) (pt : α → F) (pin msg : ι → F)
    (hpt : Set.InjOn pt ↑U) (hpin : Set.InjOn pin ↑I)
    (hdist : Set.InjOn (fun z => (p z).val) ↑U)
    (hpol : ∀ ℓ : Rows F →ₗ[F] F, ∀ w, ∃ P : Polynomial F, P.natDegree ≤ e ∧
      ∀ z ∈ U, ℓ (original z w) = P.eval (pt z))
    (horig : ∀ z ∈ U, ∀ w, original z w (p z,1) = 0) :
    Rule (fun z i => (p z).val.eval (pin i) = msg i) I e (Module.finrank F (Rows F))
      (rowRank F original (hitRow pin msg)) U := by
  apply row_rule original (hitRow pin msg) (solutionTest p) (fun z _ => solutionTest_ne p z) horig
  · intro z _ i _
    change ((p z).val.eval (pin i) = msg i) ↔ hitRow pin msg i (p z,1) = 0
    rw [hitRow_apply,one_mul,sub_eq_zero]
  · have hdeg (z : α) (_ : z ∈ U) : (p z).val.natDegree ≤ 132300 :=
      natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp (p z).property)
    exact unique_hits (fun z => (p z).val) pin msg hdeg hdist hpin (fun _ _ _ _ h => h)
  · intro S hs hn z hz B hb hdrop
    have hi : Set.InjOn pin ↑S := fun _ ha _ hb => hpin (hs ha) (hs hb)
    have h := rowRank_minor F original (hitRow pin msg) pt U e hpt hpol S
      (hitRow_independent pin msg S hi hn) z hz B hb hdrop
    rw [rows_dim] at h
    exact h

end Koala29.Cramer
end
