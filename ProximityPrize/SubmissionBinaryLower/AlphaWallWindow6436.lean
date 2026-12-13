import ProximityPrize.SubmissionBinaryLower.AlphaWallArithmetic6435

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

inductive Window6436 where
  | low
  | high
  | special

def Window6436.bound (t : Window6436) (H : ℤ) : Prop :=
  match t with
  | .low => H = 16 ∨ H = 32 ∨ H = 64 ∨ H = 128 ∨ H = 256
  | .high => 512 ≤ H
  | .special => H = 512

def Window6436.score (t : Window6436) (K r w G e c L X z v i b joint : ℤ) : ℤ :=
  match t with
  | .low =>
    128*K+119*r-70*w-68*G-49*e+13*c+8*L+12*X+3*z-288*v+380*i-52*b
  | .high =>
    95*K+85*r-53*w-47*G-178*e+10*c+5*L+9*X+2*z-212*v+202*i
  | .special =>
    381*K+344*r-209*w-196*G-725*e+38*c+22*L+36*X-854*v+590*i+1169*joint

theorem Window6436.minimum {t : Window6436} {H : ℤ} (h : t.bound H) :
    (t = .low → 16 ≤ H ∧ H ≤ 256) ∧ (t = .high → 512 ≤ H) ∧ (t = .special → H = 512) := by
  cases t <;> simp only [Window6436.bound] at h <;> simp <;> omega


end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
