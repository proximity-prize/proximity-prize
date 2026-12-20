import ProximityPrize.SubmissionLower.Terminal7024

set_option autoImplicit false

namespace Koala7024

open Finset K1 Koala7000.Cascade26A Koala7000.MiddleBanks Koala7014.Bezout4Cap
open Koala7014.ReverseCheck (rowClass4)
open Koala7000.IsolatedJet22J (Poly4)
open Koala7024.Contact

theorem Terminal.rowNineSeed7045 {W : WindowCert} {A : Finset K} {J : Marks}
    {D : Donors W A J} {p : Poly4} (hp : Terminal D p) :
    (exactClass4 p).2 ≤ (W.ones 9).A / ((W.ones 9).g + 1) := by
  have h9 := leClass4_trans (exactClass4_le_of_dvd (D.ne 9) hp.div9)
    (leClass4_exactClass4_of_hasCap4 (D.cap 9))
  rw [exactClass4_pow hp.ne] at h9
  have ha := h9.2
  change ((W.ones 9).g+1) * (exactClass4 p).2 ≤ (W.ones 9).A at ha
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by rwa [mul_comm])

#print axioms Terminal.rowNineSeed7045

end Koala7024
