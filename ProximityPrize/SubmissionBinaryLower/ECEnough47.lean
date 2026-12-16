import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogArithmetic6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open BetaKernel.Table B6430Wall1R
set_option autoImplicit false
set_option maxHeartbeats 41000000
set_option maxRecDepth 8000

/-- The final projection for the E branch. -/
theorem ec_enough47 {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 301115000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 302325000+1142*x 6)
    (ri : wall1RowI x) (cor : wall1Correction x) (le : lossE x)
    (ar : Erows45 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
      (x 4 + x 5) (x 5) (x 6)) : False := by
  have disj := cut_disjunction row
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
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
  have r : 524288+4*x 6-x 14-x 10-3*(x 4+x 5) ≤ 0 := by linarith only [s, p14, n1]
  have hzt : z ≤ x 1 := hz.trans p9
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold wall1Correction qDegree uDegree yDegree at cor
  unfold lossE at le
  rcases disj with cc | ⟨c, p, bb⟩
  · cases ar <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    cases ar <;> linarith

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
