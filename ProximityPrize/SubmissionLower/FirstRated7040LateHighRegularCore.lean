import ProximityPrize.SubmissionLower.Rated7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateHighRegular7040

def Regular (d r h : Nat) : Prop :=
  ¬(h = 1 ∧ (r = 2 ∧ d ≤ 11 ∨ r = 3 ∧ 5 ≤ d ∧ d ≤ 11)) ∧ ¬(d = 11 ∧ r = 4)

def HasBook (d r h : Nat) : Prop :=
  ∃ (count : Nat) (book : Nat → BankSpec) (ivs : List AQInterval),
    (∀ i : Fin count, (book i).D ≤ (book i).A) ∧
      Rated.checkProfileCanon count book 3101 3349 6084920 (384, 129, 62, 4200000) d r h ivs = true


end Koala7000.Anchor25QCert.LateHighRegular7040
