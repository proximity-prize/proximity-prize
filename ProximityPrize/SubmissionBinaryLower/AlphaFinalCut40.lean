import ProximityPrize.SubmissionBinaryLower.AlphaTerminalLogCuts6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open BetaKernel.Table B6430Wall1R
set_option autoImplicit false
set_option maxHeartbeats 41000000
set_option maxRecDepth 8000

/-- The five complementary certificates use the same geometric projection. -/
theorem complementary_cut {x : ℕ → ℚ} {z : ℚ} {count : ℕ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1314*(2*x 4+x 5) ≤ 296700000+1186*x 6)
    (cases : smallRow x ∨ (wall1RowI x ∧ wall1Correction x ∧ lossE x ∧ WallRows_x36 count x) ∨ wall1RowII x ∨
      (wall1RowIII x ∧ lossEven72 x ∧ wall1Correction x) ∨ (wall1Fourth x ∧ wall1Correction x ∧ tsA x)) :
    terminalPrices x z := by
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
  unfold terminalPrices directObjective leadingObjective
  rcases cases with sm | ⟨ri,cor,le,ar⟩ | rii | ⟨riii, le, mass⟩ | ⟨riii, mass, ta⟩
  · left
    unfold smallRow at sm
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,sm,hz,hzt]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,sm,hz,hzt]
  · unfold wall1RowI qDegree uDegree yDegree at ri
    unfold wall1Correction qDegree uDegree yDegree at cor
    unfold lossE at le
    unfold WallRows_x36 WallRows6436 at ar
    rcases ar with ⟨bound,cost⟩ | ⟨bound,cost⟩ | ⟨bound,cost⟩ | ⟨bound,cost⟩ | ⟨bound,hi,cost⟩ | ⟨den,hi,cost⟩
    · simp only [Point39.Window.row40, Point39.Window.row] at cost
      rcases cost with price | price | price
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,c,p,bb]
    · simp only [Point39.Window.row40, Point39.Window.row] at cost
      rcases cost with price | price | price | price | price
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,c,p,bb]
    · simp only [Point39.Window.row40, Point39.Window.row] at cost
      rcases cost with price | price | price | price | price
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,c,p,bb]
    · simp only [Point39.Window.row40, Point39.Window.row] at cost
      rcases cost with price | price | price | price | price
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,c,p,bb]
    · simp only [Point39.Window.row40, Point39.Window.row] at cost
      rcases cost with price | price | price | price | price
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,hi,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,hi,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,hi,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,hi,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,hi,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,hi,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,hi,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,hi,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,hi,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,bound,hi,c,p,bb]
    · simp only [Point39.Window.row40, Point39.Window.row] at cost
      rcases cost with price | price | price | price | price
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,den,hi,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,den,hi,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,den,hi,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,den,hi,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,den,hi,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,den,hi,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,den,hi,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,den,hi,c,p,bb]
      · right
        rcases disj with cc | ⟨c, p, bb⟩
        · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,den,hi,cc]
        · unfold terminalSmall.Predicate33 at c
          unfold terminalSmall.Predicate35 at p
          linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,ri,cor,le,price,short39,hz,hzt,den,hi,c,p,bb]
  · right
    unfold wall1RowII qDegree uDegree yDegree at rii
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,rii,hz,hzt]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,rii,hz,hzt]
  · right
    unfold wall1RowIII qDegree uDegree yDegree at riii
    unfold wall1Correction qDegree uDegree yDegree at mass
    unfold lossEven72 qDegree uDegree yDegree at le
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,riii,le,mass,short39,hz,hzt]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,riii,le,mass,short39,hz,hzt]
  · left
    unfold wall1Correction qDegree uDegree yDegree at mass
    unfold wall1Fourth qDegree uDegree yDegree at riii
    unfold tsA at ta
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,riii,mass,ta,hz,hzt,short39]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,riii,mass,ta,hz,hzt,short39]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
