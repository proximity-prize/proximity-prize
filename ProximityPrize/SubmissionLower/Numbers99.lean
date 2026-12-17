import ProximityPrize.SubmissionLower.Bank99

/-!
Adapted from `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
(commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6) for 69.93 (`A = 179,506`,
`H = 34,203`, `h ≤ 2411`, `g = 48437`).
-/

set_option autoImplicit false
set_option Elab.async false
namespace Koala6980.Height2415
open Koala6993.HeightFactors

abbrev fast99 (b j u : ℕ) : ℕ := Koala6994.BankTaxChecks2403.fast99 b j u

theorem fast_eq99 (b j u : ℕ) : payment99 b j u = fast99 b j u := by
  unfold fast99
  rw [Koala6994.BankTaxChecks2403.fast99_eq_sum]
  rfl

abbrev fixedB99 (i : ℕ) : ℕ := Koala6994.BankTaxChecks2403.fixedB99 i
abbrev fixedJ99 (i : ℕ) : ℕ := Koala6994.BankTaxChecks2403.fixedJ99 i
abbrev maxU99 : ℕ → ℕ → ℕ := Koala6994.BankTaxChecks2403.maxU99

abbrev conditions99 (a u i r n c t : ℕ) : Prop :=
  Koala6994.BankTaxChecks2403.conditions99_2403 a u i r n c t

abbrev Ticket99 (a u : ℕ) : Prop :=
  Koala6994.BankTaxChecks2403.Ticket99_2403 a u

end Koala6980.Height2415
