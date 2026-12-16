import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogArithmetic6430
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6300
namespace AstraLog6430

structure EvenSite47 (P i b v kd r e w a G c : ℤ) : Prop extends Site i b v kd r e w where
  an : 0 ≤ a
  av : v=1 → a=1
  cn : 0 ≤ c
  gap : P ∣ 2*(kd-r+w)
  gdiv : P ∣ G
  cases : w≤ r+i ∨ (w=2*G+a-r ∧ w≤2*r+i-4*v ∧ 5*w≤4*G+4*r-2*e+5*i+2 ∧
    (G=P ∨ (2*P≤ G ∧ 2*G≤3*c)))

end AstraLog6430
