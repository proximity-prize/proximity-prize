import ProximityPrize.SubmissionLower.Pack_K1_14_3_2_7Proof

/-! A common counting interface at 179526, with no previous numeric ceilings. -/
set_option autoImplicit false
namespace Koala6979.Part01
open P1 (K I Words ModelAt FamilyAt)
abbrev A : ℕ := 179526
abbrev H : ℕ := 34163
def WindowBound (lo hi : ℤ) (cap : ℕ) : Prop :=
  ∀ (u : Words) (D : Finset I) (M : ModelAt H u D) (Γ : Finset K),
    FamilyAt A M Γ → lo ≤ M.overhead → M.overhead ≤ hi → Γ.card ≤ cap

def WindowBoundAt (agreement : ℕ) (lo hi : ℤ) (cap : ℕ) : Prop :=
  ∀ (u : Words) (D : Finset I) (M : ModelAt 34203 u D) (Γ : Finset K),
    FamilyAt agreement M Γ → lo ≤ M.overhead → M.overhead ≤ hi → Γ.card ≤ cap

theorem WindowBound.mono {lo hi : ℤ} {c d : ℕ} (hw : WindowBound lo hi c)
    (hcd : c ≤ d) : WindowBound lo hi d := by
  intro u D M Γ F hlo hhi
  exact (hw u D M Γ F hlo hhi).trans hcd

end Koala6979.Part01
