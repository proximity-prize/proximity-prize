import ProximityPrize.SubmissionBinaryLower.AlphaWallRows6436
import ProximityPrize.SubmissionBinaryLower.BetaKernelTerminalSmallRows

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open BetaKernel.Table B6430Wall1R

set_option autoImplicit false
set_option maxHeartbeats 5000000

def leadingObjective (x : ℕ → ℚ) (z : ℚ) : ℚ :=
  (1000000*x 1 + 2486891*x 4 + 1243347*x 5 - 1104111*x 6 - 63522*z)/1000000

def directObjective (x : ℕ → ℚ) (z : ℚ) : ℚ :=
  (1000000*x 1 + 2503246*x 4 + 1251537*x 5 - 1061813*x 6 - 56084*z)/1000000

def terminalPrices (x : ℕ → ℚ) (z : ℚ) : Prop :=
  278374 ≤ directObjective x z ∨ 275525 ≤ leadingObjective x z

def qDegree (x : ℕ → ℚ) : ℚ := 524288+(x 18-x 19)/2
def uDegree (x : ℕ → ℚ) : ℚ := x 17+x 15-x 19
def yDegree (x : ℕ → ℚ) : ℚ := x 15-2*x 19

def sRow (x : ℕ → ℚ) : Prop :=
  4*x 6-2*x 5-3*x 4 ≤ x 10+x 14-qDegree x

def logRow (x : ℕ → ℚ) : Prop :=
  18*qDegree x-8*x 14-8*x 10-16*uDegree x+6*yDegree x-50*x 4-42*x 5+36*x 6 ≤ 0

def smallRow (x : ℕ → ℚ) : Prop :=
  8*(1048576+x 13-x 11-x 10) ≤ 4*x 17+x 15+2*x 18+40*(x 4+x 5)-8*x 5-32*x 6

def wall1RowI (x : ℕ → ℚ) : Prop :=
  4*(111*524288-57*x 14+66*(qDegree x-524288)-52*x 10-95*uDegree x-
    260*(x 4+x 5)+260*x 6)+127*yDegree x ≤ 0

def wall1Correction (x : ℕ → ℚ) : Prop :=
  qDegree x + 2*yDegree x ≤ x 10/2 + uDegree x + x 14 + 2*x 6 + 2*(x 4 + x 5)

def wall1RowII (x : ℕ → ℚ) : Prop :=
  9*524288 - 3*x 14 + 5*(qDegree x-524288) ≤
    2*x 10 + 12*uDegree x - 6*yDegree x + 10*(x 4+x 5) - 18*x 6

def wall1RowIII (x : ℕ → ℚ) : Prop :=
  40*524288-40*x 14+28*(qDegree x-524288)-20*x 10-30*uDegree x+
    7*yDegree x-104*(x 4+x 5)+88*x 6 ≤ 0

def wall1Fourth (x : ℕ → ℚ) : Prop :=
  40*524288-40*x 14+28*(qDegree x-524288)-20*x 10-30*uDegree x+
    7*yDegree x-80*(x 4+x 5)+88*x 6 ≤ 0

def lossEven66 (x : ℕ → ℚ) : Prop :=
  40*524288-40*x 14+28*(qDegree x-524288)-12*x 10-50*uDegree x+
    9*yDegree x-66*(x 4+x 5)+120*x 6 ≤ 0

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
    278374 ≤ directObjective x z := by
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, _, _, p14, p15, _, p17, odd, _, _, _, s⟩ := row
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
  unfold directObjective
  linarith only [log,s,p8,p9,p10,p11,p14,p15,p17,n0,n1,n3,odd,hz]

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
    (cases : smallRow x ∨ (wall1RowI x ∧ wall1Correction x ∧ lossE x ∧ WallRows_x36 x) ∨ wall1RowII x ∨
      (wall1RowIII x ∧ lossEven66 x ∧ wall1Correction x) ∨ (wall1Fourth x ∧ tsA x)) :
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
  rcases cases with sm | ⟨ri,cor,le,ar⟩ | rii | ⟨riii, le, mass⟩ | ⟨riii, ta⟩
  · right
    unfold smallRow at sm
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,sm,hz,hzt]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,sm,hz,hzt]
  · right
    unfold wall1RowI qDegree uDegree yDegree at ri
    unfold wall1Correction qDegree uDegree yDegree at cor
    unfold lossE at le
    unfold WallRows_x36 WallRows6436 at ar
    simp only [Window6436.row] at ar
    rcases disj with cc | ⟨c, p, bb⟩
    · rcases ar with ⟨hd,h⟩ | ⟨hd,hq,h⟩ | ⟨hd,hq,h⟩
      · rcases h with h | ⟨he,h⟩ | ⟨he,h⟩ | h | ⟨he,h⟩ | ⟨he,h⟩ | h <;> try linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,ri,cor,le,hz,hzt,hd,h]
        all_goals first | linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,ri,cor,le,hz,hzt,hd,he,h] | linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,ri,cor,le,hz,hzt,hd,h]
      · rcases h with h | h | h <;> linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,ri,cor,le,hz,hzt,hd,hq,h]
      · rcases h with h | h | h <;> linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,ri,cor,le,hz,hzt,hd,hq,h]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      rcases ar with ⟨hd,h⟩ | ⟨hd,hq,h⟩ | ⟨hd,hq,h⟩
      · rcases h with h | ⟨he,h⟩ | ⟨he,h⟩ | h | ⟨he,h⟩ | ⟨he,h⟩ | h <;> try linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,ri,cor,le,hz,hzt,hd,h]
        all_goals first | linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,ri,cor,le,hz,hzt,hd,he,h] | linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,ri,cor,le,hz,hzt,hd,h]
      · rcases h with h | h | h <;> linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,ri,cor,le,hz,hzt,hd,hq,h]
      · rcases h with h | h | h <;> linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,ri,cor,le,hz,hzt,hd,hq,h]
  · left
    unfold wall1RowII qDegree uDegree yDegree at rii
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,rii,hz,hzt]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,rii,hz,hzt]
  · right
    unfold wall1RowIII qDegree uDegree yDegree at riii
    unfold wall1Correction qDegree uDegree yDegree at mass
    unfold lossEven66 qDegree uDegree yDegree at le
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,riii,le,mass,hz,hzt]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,riii,le,mass,hz,hzt]
  · right
    unfold wall1Fourth qDegree uDegree yDegree at riii
    unfold tsA at ta
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,riii,ta,hz,hzt]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,riii,ta,hz,hzt]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
