import ProximityPrize.SubmissionLower.R6966ProofFarFreeChecks
import ProximityPrize.SubmissionLower.Opt6972MidPhase
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

/-! ## Section 1: `Koala6993.FarBanks` (ALL 89 Requests at `A = 179,506`, `3063..34,203`) -/

namespace Koala6993.FarBanks

open Research6966.FarSourceArithmetic (Request fastPhase fastPhase_eq)
open Research6966.FarSourceData (free helper rescue)
open Lower6960.HelperSource (WidthGuard gain surplus gain_eq_compressed width_at_height surplus_positive)
open Opt6972MidPhase (fastValue far_value_eq)

abbrev agreement : ℕ := 179506
abbrev firstHeight : ℕ := 3063
abbrev heightCap : ℕ := 34203

def value (q : Request) (h : ℕ) : ℤ := fastValue q agreement h

theorem value_eq (q : Request) (h : ℕ) (pos : 0 < q.slope) (narrow : q.bank.shape.J < 131071 - h) :
    value q h = surplus q.bank agreement h q.reserve q.slope q.excess q.seed := by
  unfold value
  rw [← far_value_eq q agreement h narrow]
  unfold surplus
  rw [gain_eq_compressed _ _ _ _ _ _ _ pos,
    fastPhase_eq _ _ _ _ _ _ _ _ narrow, fastPhase_eq _ _ _ _ _ _ _ _ narrow]

structure Checked (q : Request) : Prop where
  rank : P3_7_1.BankOK q.bank
  width : WidthGuard q.bank agreement firstHeight q.reserve
  reserve_fit : 2 * q.reserve ≤ q.bank.shape.B
  positive_slope : 0 < q.slope
  narrow : q.bank.shape.J < 131071 - (firstHeight + 1)
  positive : 0 < value q firstHeight
  increases : value q firstHeight ≤ value q (firstHeight + 1)

theorem Checked.gain_all {q : Request} (cert : Checked q) {h : ℕ}
    (lo : firstHeight ≤ h) (hi : h ≤ heightCap) :
    WidthGuard q.bank agreement h q.reserve ∧
    P1_7.debit h q.bank < gain q.bank.shape agreement h q.reserve q.slope q.excess q.seed := by
  have earlier : q.bank.shape.J < 131071 - firstHeight :=
    cert.narrow.trans_le (Nat.sub_le_sub_left (Nat.le_succ firstHeight) _)
  have pos := cert.positive
  have next := cert.increases
  rw [value_eq _ _ cert.positive_slope earlier] at pos
  rw [value_eq _ _ cert.positive_slope earlier, value_eq _ _ cert.positive_slope cert.narrow] at next
  exact ⟨width_at_height _ _ _ _ _ lo (hi.trans (by decide)) cert.reserve_fit cert.width,
         surplus_positive _ _ _ _ _ _ _ _ lo (hi.trans (by decide)) pos next⟩

private theorem checked_of_eval {q : Request}
    (hr : P3_7_1.BankOK q.bank)
    (hw : WidthGuard q.bank agreement firstHeight q.reserve)
    (hf : 2 * q.reserve ≤ q.bank.shape.B)
    (hs : 0 < q.slope)
    (hn : q.bank.shape.J < 131071 - (firstHeight + 1))
    (hp : 0 < value q firstHeight)
    (hi : value q firstHeight ≤ value q (firstHeight + 1)) :
    Checked q :=
  ⟨hr, hw, hf, hs, hn, hp, hi⟩

theorem free_all (i : Fin 17) : Checked (free i) := by
  fin_cases i <;>
    exact checked_of_eval (Lower6960.FreeSource.checked _).debit_ok
      (by unfold WidthGuard; decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

theorem helper_all (t : Lower6960.HelperSource.HelperTest) : Checked (helper t) := by
  cases t <;>
    exact checked_of_eval Lower6960.HelperSource.helper_bank_checked
      (by unfold WidthGuard; decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

theorem rescue0_all (i : Fin 17) : Checked (rescue 0 i) := by
  fin_cases i <;>
    exact checked_of_eval (Lower6960.RescueSource.checked 0 _).bank_ok
      (by unfold WidthGuard; decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

theorem rescue1_all (i : Fin 17) : Checked (rescue 1 i) := by
  fin_cases i <;>
    exact checked_of_eval (Lower6960.RescueSource.checked 1 _).bank_ok
      (by unfold WidthGuard; decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

theorem rescue2_all (i : Fin 17) : Checked (rescue 2 i) := by
  fin_cases i <;>
    exact checked_of_eval (Lower6960.RescueSource.checked 2 _).bank_ok
      (by unfold WidthGuard; decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

theorem rescue3_all (i : Fin 17) : Checked (rescue 3 i) := by
  fin_cases i <;>
    exact checked_of_eval (Lower6960.RescueSource.checked 3 _).bank_ok
      (by unfold WidthGuard; decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

#print axioms Checked.gain_all
#print axioms free_all
#print axioms helper_all
#print axioms rescue3_all

end Koala6993.FarBanks
