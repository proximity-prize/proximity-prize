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
  | sharp
  | fallback

def Window6436.bound (t : Window6436) (H : ℤ) : Prop :=
  match t with
  | .low => H = 16 ∨ H = 32 ∨ H = 64 ∨ H = 128
  | .high => 512 ≤ H
  | .special => H = 512
  | .sharp => H = 256
  | .fallback => H = 256

def Window6436.score (t : Window6436) (K r w G e c L X z v i b joint a : ℤ) : ℤ :=
  match t with
  | .low =>
    313*K+280*r-170*w-162*G-113*e+32*c+18*L+30*X+8*z-700*v+957*i-170*b
  | .high =>
    489*K+447*r-268*w-253*G-936*e+48*c+28*L+47*X+11*z-1103*v+1239*i
  | .special =>
    377*K+344*r-207*w-196*G-721*e+38*c+22*L+36*X-850*v+584*i+1162*joint
  | .sharp =>
    1416*K+1310*r-784*w-741*G-821*e+146*c+84*L+135*X+32*z-3230*v+3547*i+148*(a-a%2)
  | .fallback =>
    345*K+317*r-191*w-179*G-128*e+36*c+20*L+33*X+8*z-1155*v+662*i

theorem Window6436.minimum {t : Window6436} {H : ℤ} (h : t.bound H) :
    (t = .low → 16 ≤ H ∧ H ≤ 128) ∧ (t = .high → 512 ≤ H) ∧ (t = .special → H = 512) ∧
      (t = .sharp → H = 256) ∧ (t = .fallback → H = 256) := by
  cases t <;> simp only [Window6436.bound] at h <;> simp <;> omega


end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
