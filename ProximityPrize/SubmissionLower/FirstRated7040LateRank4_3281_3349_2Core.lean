import ProximityPrize.SubmissionLower.Rated7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.LateRank4_3281_3349_2

def HasBook (d r h : Nat) : Prop :=
  ∃ (count : Nat) (book : Nat → BankSpec) (ivs : List AQInterval),
    (∀ i : Fin count, (book i).D ≤ (book i).A) ∧
      Rated.checkProfileCanon count book 3281 3349 6084920 (390, 132, 64, 4500000) d r h ivs = true


end Koala7000.Anchor25QCert.LateRank4_3281_3349_2
