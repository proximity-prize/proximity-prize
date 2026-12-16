import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogArithmetic6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open BetaKernel.Table
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
structure RoofRows48 (x:ℕ→ℚ) (e:ℚ) : Prop where
  low : 0≤ e
  ldet : x 10+x 12+3*e+5≤2*x 1
  lphi : 2*x 13+x 12+5*e+3≤2*x 1
  ldeg : 2*x 13+1≤ x 8+x 9
  lbs : x 9+2*e+2≤ x 1
  fst : 2*(x 17+x 14)+e≤2*x 16+x 1-4 ∨
    4*(x 17+x 14)+3*e≤4*x 16+2*(x 9+x 1-x 13)-x 12-7
  sh : x 11+e≤ x 13+x 1-4 ∨ terminalSmall.Predicate33 x

  lk : x 10+5*e+5≤2*x 1
  lq : 2*x 13+7*e+3≤2*x 1

theorem RoofRows48.cut {x:ℕ→ℚ} {e:ℚ} (h:RoofRows48 x e) (row:DegreeRows x) :
    x 11-x 13-x 1+7/2-x 12/2+e ≤ 0 ∨
      (terminalSmall.Predicate33 x ∧ terminalSmall.Predicate35 x ∧
        4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11+7*e ≤ 0) := by
  have n:=row.p8
  unfold terminalSmall.Predicate8 at n
  rcases h.sh with a|a
  · left;linarith only [a,n]
  rcases row.polar with b|b
  · left
    unfold terminalSmall.Predicate33 at a
    unfold terminalSmall.Predicate34 at b
    linarith only [a,b,h.ldet,h.low]
  right
  refine ⟨a,b,?_⟩
  rcases h.fst with c|c
  · linarith only [c,h.lphi]
  linarith only [c,h.lbs]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
