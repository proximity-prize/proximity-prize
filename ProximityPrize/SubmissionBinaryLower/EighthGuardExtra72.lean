import ProximityPrize.SubmissionBinaryLower.EighthGuard72

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

def sharpGuard72 (t n m v E z N:ℚ):Prop:=
 N≤32000 → t+4*n+2*m-2*v≤278120 →
 0≤901326774-t-3806*z-3568*(n+m)+11128*v+4*N →
 10000000*t+23180823*n+11589552*m-10680301*v+15*E-825342*z+3550*N<2897151088037

def eighthGuardExtra72 (x:ℕ→ℚ) (z:ℚ):Prop:=
 eighthGuard72 x z ∧ sharpGuard72 (x 1) (x 4) (x 5) (x 6) (x 7) z (x 20)

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
