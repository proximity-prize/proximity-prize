import ProximityPrize.SubmissionLower.Closing93

/-!
Common low-window interface at `A = 179,506`, `H = 34,203` for 69.93,
leaving shared `Port79_01.lean` untouched.
-/

set_option autoImplicit false
namespace Koala6993.LowPart01
open P1 (K I Words ModelAt FamilyAt)
abbrev A : ℕ := 179506
abbrev H : ℕ := 34203
def WindowBound (lo hi : ℤ) (cap : ℕ) : Prop :=
  ∀ (u : Words) (D : Finset I) (M : ModelAt H u D) (Γ : Finset K),
    FamilyAt A M Γ → lo ≤ M.overhead → M.overhead ≤ hi → Γ.card ≤ cap

theorem WindowBound.mono {lo hi : ℤ} {c d : ℕ} (hw : WindowBound lo hi c)
    (hcd : c ≤ d) : WindowBound lo hi d :=
  fun u D M Γ F hlo hhi => (hw u D M Γ F hlo hhi).trans hcd
end Koala6993.LowPart01
