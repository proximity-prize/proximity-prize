import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false

def extra51 (R A B:ℕ):ℕ := (2*R+20-(20*B+10*A))/3
def profit51 (x:L) (R:ℕ) (a b:L[X]):ℕ :=
  if b=0 then 0 else extra51 R (a.rootMultiplicity x) (b.rootMultiplicity x)

def cash51 (x:L) (a b:L[X]) (R due:ℕ) : ℕ :=
  (R-due) + (if due≤R then profit51 x R a b else 0)

theorem cash_mono51 {x:L} {a b:L[X]} {R due cost:ℕ} (h:cost≤due) :
    cash51 x a b R due ≤ cash51 x a b R cost := by
  unfold cash51
  split_ifs <;> omega

theorem cash_base51 {x:L} {a b:L[X]} {R due:ℕ} :
    R-due ≤ cash51 x a b R due := Nat.le_add_right _ _

theorem cash_cap51 {x:L} {a b:L[X]} {R due:ℕ} :
    cash51 x a b R due ≤ 2*(R-due)+due+7 ∧ (R<due → cash51 x a b R due=0) := by
  unfold cash51 profit51 extra51
  split_ifs <;> omega

def guarded51 (x:L) (a b:L[X]) (R due toll:ℕ) : ℕ :=
  min (cash51 x a b R due) ((R-due)+4*(R-due+34-toll))

theorem guard_base51 {x:L} {a b:L[X]} {R due toll:ℕ} :
    R-due ≤ guarded51 x a b R due toll := le_min cash_base51 (Nat.le_add_right _ _)

theorem guard_mono51 {x:L} {a b:L[X]} {R due toll cost:ℕ} (h:cost≤due) :
    guarded51 x a b R due toll ≤ cash51 x a b R cost :=
  (min_le_left _ _).trans (cash_mono51 h)

theorem guard_due51 {x:L} {a b:L[X]} {R due toll debit fee:ℕ}
    (d:debit≤toll) (f:fee+34≤due+debit) (e:fee≤R) :
    guarded51 x a b R due toll-debit+5*fee ≤ 5*R := by
  by_cases h:R<due
  · rw [guarded51,(cash_cap51).2 h]
    omega
  unfold guarded51
  omega

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
