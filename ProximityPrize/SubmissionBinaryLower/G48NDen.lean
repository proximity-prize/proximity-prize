import ProximityPrize.SubmissionBinaryLower.G48NHigh
import ProximityPrize.SubmissionBinaryLower.G48NArea
import ProximityPrize.SubmissionBinaryLower.G48Core

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 6300

theorem Core48.Den {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z) (ar:Core48.still x z):
    256600≤ z:=by
  unfold Core48.still Grows48 at ar
  obtain ⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base
  unfold evenObjective47 at op1
  unfold leadingObjective at op2
  unfold directObjective at op3
  have disj:=cut_disjunction row
  obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  unfold wall1Correction qDegree uDegree yDegree at cor
  rcases ar with ⟨ri,le,ar⟩|⟨ri,le,ar⟩
  · unfold wall1RowI qDegree uDegree yDegree at ri
    unfold lossE at le
    rcases disj with cc | ⟨c,p,bb⟩
    · cases ar
      case pe hh=> cases hh <;> linarith
      all_goals linarith
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      cases ar
      case pe hh=> cases hh <;> linarith
      all_goals linarith
  unfold wall1RowIII qDegree uDegree yDegree at ri
  unfold lossEven72 qDegree uDegree yDegree at le
  rcases disj with cc | ⟨c,p,bb⟩
  · cases ar <;> simp only [EvenRow49,qDegree,uDegree,yDegree] at * <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    cases ar <;> simp only [EvenRow49,qDegree,uDegree,yDegree] at * <;> linarith

theorem Core48.Peak {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z) (ar:Core48.still x z):
    2*x 1+3*(x 4+x 5)≤86400+2*z:=by
  unfold Core48.still Grows48 at ar
  obtain ⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base
  unfold evenObjective47 at op1
  unfold leadingObjective at op2
  unfold directObjective at op3
  have disj:=cut_disjunction row
  obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  unfold wall1Correction qDegree uDegree yDegree at cor
  rcases ar with ⟨ri,le,ar⟩|⟨ri,le,ar⟩
  · unfold wall1RowI qDegree uDegree yDegree at ri
    unfold lossE at le
    rcases disj with cc | ⟨c,p,bb⟩
    · cases ar
      case pe hh=> cases hh <;> linarith
      all_goals linarith
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      cases ar
      case pe hh=> cases hh <;> linarith
      all_goals linarith
  unfold wall1RowIII qDegree uDegree yDegree at ri
  unfold lossEven72 qDegree uDegree yDegree at le
  rcases disj with cc | ⟨c,p,bb⟩
  · cases ar <;> simp only [EvenRow49,qDegree,uDegree,yDegree] at * <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    cases ar <;> simp only [EvenRow49,qDegree,uDegree,yDegree] at * <;> linarith

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
