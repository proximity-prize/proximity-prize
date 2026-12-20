import ProximityPrize.SubmissionLower.FirstRated7040TailLowBundle000

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

namespace Koala7000.Anchor25QCert.TailLow7040

def CheapProfile (d r h : Nat) : Prop :=
  h = 1 ∧ (r = 2 ∧ (1 ≤ d ∧ d ≤ 3 ∨ 9 ≤ d ∧ d ≤ 11) ∨
           r = 3 ∧ (d = 5 ∨ d = 6 ∨ d = 10 ∨ d = 11))

theorem rated_book {d r h : Nat} (hc : CheapProfile d r h) : HasBook d r h := by
  obtain ⟨rfl, h2 | h3⟩ := hc
  · obtain ⟨rfl, h2⟩ := h2
    have hp : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact R2.p1.offer
    · exact R2.p2.offer
    · exact R2.p3.offer
    · exact R2.p9.offer
    · exact R2.p10.offer
    · exact R2.p11.offer
  · obtain ⟨rfl, rfl | rfl | rfl | rfl⟩ := h3
    · exact R3.p5.offer
    · exact R3.p6.offer
    · exact R3.p10.offer
    · exact R3.p11.offer

end Koala7000.Anchor25QCert.TailLow7040
