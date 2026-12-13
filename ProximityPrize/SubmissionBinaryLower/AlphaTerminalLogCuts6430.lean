import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalSmallRows

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open BetaKernel.Table

set_option autoImplicit false
set_option maxHeartbeats 800000

def leadingObjective (x : ℕ → ℚ) (z : ℚ) : ℚ :=
  (10000*x 1 + 25547*x 4 + 12777*x 5 - 11410*x 6 - 593*z)/10000

def qDegree (x : ℕ → ℚ) : ℚ := 524288+(x 18-x 19)/2
def uDegree (x : ℕ → ℚ) : ℚ := x 17+x 15-x 19
def yDegree (x : ℕ → ℚ) : ℚ := x 15-2*x 19

def sRow (x : ℕ → ℚ) : Prop :=
  4*x 6-2*x 5-3*x 4 ≤ x 10+x 14-qDegree x

def logRow (x : ℕ → ℚ) : Prop :=
  34*qDegree x-14*x 14-15*x 10-30*uDegree x+10*yDegree x-94*x 4-80*x 5+64*x 6 ≤ 0

def smallRow (x : ℕ → ℚ) : Prop :=
  4*(1048576+x 13-x 11-x 10) ≤ 2*x 17+x 15+20*(x 4+x 5)-16*x 6

def wall1RowI (x : ℕ → ℚ) : Prop :=
  4*(5566*524288-2944*x 14+3616*(qDegree x-524288)-2500*x 10-5000*uDegree x-
    13000*(x 4+x 5)+12000*x 6)+6725*yDegree x ≤ 0

def wall1RowII (x : ℕ → ℚ) : Prop :=
  5550*524288-2400*x 14+4050*(qDegree x-524288)-1200*x 10-7600*uDegree x+
    3225*yDegree x-12500*(x 4+x 5)+12000*x 6 ≤ 0

def wall1RowIII (x : ℕ → ℚ) : Prop :=
  40*524288-40*x 14+28*(qDegree x-524288)-20*x 10-30*uDegree x+
    7*yDegree x-104*(x 4+x 5)+88*x 6 ≤ 0

def lossEven72 (x : ℕ → ℚ) : Prop :=
  40*524288-40*x 14+28*(qDegree x-524288)-12*x 10-50*uDegree x+
    15*yDegree x-72*(x 4+x 5)+120*x 6 ≤ 0

/-- The native LossE inequality, including the signed degree correction. -/
def lossE (x : ℕ → ℚ) : Prop :=
  44*(524288-x 14)+16*x 18-22*x 19 ≤
    12*x 10+60*x 17+27*x 15+4*(-13*x 6+28*x 5+30*x 4)

def tsA (x : ℕ → ℚ) : Prop :=
  24*(1048576+x 13-x 11-x 10) ≤
    18*x 17+14*x 15+4*x 18-14*x 19+4*(-36*x 6+24*x 5+33*x 4)

/-- The geometric rows used in the terminal projection. -/
structure DegreeRows (x : ℕ → ℚ) : Prop where
  n0 : terminalSmall.Predicate0 x
  n1 : terminalSmall.Predicate1 x
  n3 : terminalSmall.Predicate2 x
  p8 : terminalSmall.Predicate8 x
  p9 : terminalSmall.Predicate9 x
  p10 : terminalSmall.Predicate10 x
  p11 : terminalSmall.Predicate11 x
  p12 : terminalSmall.Predicate12 x
  p13 : terminalSmall.Predicate13 x
  p14 : terminalSmall.Predicate14 x
  p15 : terminalSmall.Predicate15 x
  p16 : terminalSmall.Predicate16 x
  p17 : terminalSmall.Predicate17 x
  odd : 2*x 18+1 ≤ x 15
  first : terminalSmall.FirstPlaneUpper x
  shifted : terminalSmall.ShiftedUpper x
  polar : terminalSmall.PolarUpper x
  s : sRow x

theorem derivative_cut {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8) (log : logRow x) :
    273144 ≤ leadingObjective x z := by
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, _, _, p14, p15, _, p17, _, _, _, _, s⟩ := row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate17 at p17
  unfold logRow qDegree uDegree yDegree at log
  unfold sRow qDegree at s
  have cut : 20971690 ≤ 72*x 1+112*x 4+92*x 5-88*x 6 := by
    linarith only [log, s, p8, p9, p10, p11, p14, p15, p17]
  unfold leadingObjective
  linarith only [cut, n0, n1, n3, p9, hz]

private theorem cut_disjunction {x : ℕ → ℚ} (row : DegreeRows x) :
    x 11-x 13-x 1+7/2-x 12/2 ≤ 0 ∨
      (terminalSmall.Predicate33 x ∧ terminalSmall.Predicate35 x ∧
        4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11 ≤ 0) := by
  have p8 := row.p8
  have p11 := row.p11
  have p12 := row.p12
  have p10 := row.p10
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  rcases row.shifted with c | c
  · unfold terminalSmall.Predicate32 at c
    exact Or.inl (by linarith only [p8, c])
  · rcases row.polar with p | p
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate34 at p
      exact Or.inl (by linarith only [c, p, p11])
    · refine Or.inr ⟨c, p, ?_⟩
      rcases row.first with f | f
      · unfold terminalSmall.Predicate20 at f
        linarith only [p12, f]
      · unfold terminalSmall.Predicate24 at f
        linarith only [p10, f]

/-- The five complementary certificates use the same geometric projection. -/
theorem complementary_cut {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (cases : smallRow x ∨ (wall1RowI x ∧ lossE x) ∨ wall1RowII x ∨
      (wall1RowIII x ∧ lossEven72 x) ∨ (wall1RowIII x ∧ tsA x)) :
    273144 ≤ leadingObjective x z := by
  have disj := cut_disjunction row
  obtain ⟨n0, n1, n3, _, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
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
  unfold leadingObjective
  rcases cases with sm | ⟨ri, le⟩ | rii | ⟨riii, le⟩ | ⟨riii, ta⟩
  · unfold smallRow at sm
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0, n3, p9, p10, p11, p13, p14, p15, p16, p17, odd, s, cc, sm, hzt]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0, n3, p9, p11, p12, p13, p14, p17, odd, s, c, p, bb, sm, hzt]
  · unfold wall1RowI qDegree uDegree yDegree at ri
    unfold lossE at le
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, p17, r, cc, ri, le, hzt]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0, n1, p9, p11, p13, p14, p16, p17, r, odd, c, p, bb, ri, hzt]
  · unfold wall1RowII qDegree uDegree yDegree at rii
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, p17, odd, s, cc, rii, hzt]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0, n1, p9, p10, p11, p13, p14, p15, p16, r, odd, c, p, bb, rii, hzt]
  · unfold wall1RowIII qDegree uDegree yDegree at riii
    unfold lossEven72 qDegree uDegree yDegree at le
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0, n3, p9, p10, p11, p13, p15, p16, p17, odd, s, cc, riii, le, hzt]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0, n3, p9, p11, p13, p16, p17, odd, s, c, p, bb, riii, le, hzt]
  · unfold wall1RowIII qDegree uDegree yDegree at riii
    unfold tsA at ta
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0, n3, p9, p10, p11, p13, p15, p16, p17, odd, s, cc, riii, ta, hzt]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0, n3, p9, p11, p12, p16, p17, odd, s, c, p, bb, riii, ta, hzt]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
