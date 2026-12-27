import ProximityPrize.SubmissionLower.LegacyPart171
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
namespace Koala7014.IsolatedJet22J

open Koala7014.Bezout4Cap (Cap4)

/-- Absorb rounding at large degrees. At small degrees the fixed charge suffices. -/
theorem lam_upper {s : Cap4} (hs : s.2.1 ≤ s.1) {h : ℕ} (hl : 980 ≤ h) (hh : h ≤ 5433) :
    lamMode1 178363 (131071+h) s ≤ max 18720360 ((9920+h)*s.1 + 122920*s.2.1) := by
  have hx : (131071+h-121358)*(s.1-s.2.1)+235368+(131071+h)*s.2.1 =
      (9713+h)*s.1+121358*s.2.1+235368 := by
    rw [show 131071+h-121358=9713+h by omega]
    nlinarith only [congrArg (fun x => (9713+h)*x) (Nat.sub_add_cancel hs)]
  unfold lamMode1
  rw [hx]
  rcases le_or_gt ((9713+h)*s.1+121358*s.2.1+235368) 18720360 with he|he
  · exact le_max_of_le_left he
  have hc : 235368 ≤ 207*s.1+1562*s.2.1 := by
    have hu := Nat.mul_le_mul_right s.1 (show 9713+h ≤ 15146 by omega)
    omega
  apply le_max_of_le_right
  linarith only [hc]

theorem lam_scale {s : Cap4} (hs : s.2.1 ≤ s.1) {h : ℕ} (hl : 980 ≤ h) (hh : h ≤ 5433) :
    (lamMode1 178363 (131071+h) s:ℚ) ≤ max 18720360 ((9920+(h:ℚ))*s.1 + 122920*s.2.1) := by
  exact_mod_cast lam_upper hs hl hh

end Koala7014.IsolatedJet22J

