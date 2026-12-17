import ProximityPrize.SubmissionBinaryLower.G48Envelope
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
abbrev Grows45 := Grows48
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

set_option autoImplicit false

section
inductive Prows45 (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop where
  | p16m1 (b0 : 4*zDen+32 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row : 30761090304+16464*zDen+23028*degY+118064*nThree+129428*nOne ≤ 24118*degK+50696*degU+14928*degR+258984*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
  | p16m0 (b0 : 4*zDen+32 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row : 30761090304+28112*zDen+23028*degY+118064*nThree+129428*nOne ≤ 21206*degK+56520*degU+20752*degR+258984*nLow) : Prows45 degR zDen degK degU degY nLow nOne nThree
end
section
inductive Erows45 (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop where
  | aux16m0 (b0 : 4*zDen+32 ≤ degY)
      (row : 30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne ≤ 24760*degK+49520*degU+11572*degR+259096*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | high16m1 (b0 : 4*zDen+32 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row : 30530387200+16984*zDen+18592*degY+118064*nThree+129428*nOne ≤ 28476*degK+42252*degU+20808*degR+259256*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | high16m0 (b0 : 4*zDen+32 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row : 30530387200+39384*zDen+18592*degY+118064*nThree+129428*nOne ≤ 22876*degK+53452*degU+32008*degR+259256*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | flat16m1 (b0 : 4*zDen+32 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row : 30821943552+28696*zDen+22657*degY+118064*nThree+129428*nOne ≤ 26358*degK+46216*degU+10784*degR+258984*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | flat16m0 (b0 : 4*zDen+32 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row : 30821943552+47064*zDen+22657*degY+118064*nThree+129428*nOne ≤ 21766*degK+55400*degU+19968*degR+258984*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | skip (b0 : 4*zDen+32 ≤ degY)
      (row : 30131888256+6528*zDen+29487*degY+117936*nThree+129300*nOne ≤ 18058*degK+62940*degU+42800*degR+258984*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | znew (b0 : 4*zDen+32 ≤ degY)
      (row : 29932758592+33792*zDen+25176*degY+118064*nThree+129424*nOne ≤ 21600*degK+55608*degU+10496*degR+258860*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e16m0 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15104)
      (row0 : 4515146085504+453640*zDen+1701897*degY+17709900*nThree+19414200*nOne ≤ 3705160*degK+7410320*degU+1751380*degR+38829040*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e32m0 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 16128) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 753109078784+1134110*zDen+213057*degY+2951650*nThree+3235700*nOne ≤ 575405*degK+1319520*degU+520600*degR+6471720*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e32m1 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 16128) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 753109078784+687230*zDen+213057*degY+2951650*nThree+3235700*nOne ≤ 687125*degK+1096080*degU+297160*degR+6471720*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e33m0 (b0 : 4*zDen+64 ≤ degY) (b1 : 16128 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 862843904384+1178520*zDen+2760824*degY+3541980*nThree+2182980*nOne ≤ 679686*degK+1607032*degU+761832*degR+6068224*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree
  | e33m1 (b0 : 4*zDen+64 ≤ degY) (b1 : 16128 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 862843904384+628376*zDen+2760824*degY+3541980*nThree+2182980*nOne ≤ 817222*degK+1331960*degU+486760*degR+6068224*nLow) : Erows45 degR zDen degK degU degY nLow nOne nThree

end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

def WallRows45 (_count : ℕ) (degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop :=
  Grows45 degR zDen degK degU degY nLow nOne nThree ∨
    Prows45 degR zDen degK degU degY nLow nOne nThree ∨
    Erows45 degR zDen degK degU degY nLow nOne nThree

def WallRows_x45 (count : ℕ) (x : ℕ → ℚ) : Prop :=
  WallRows45 count (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
    (x 4 + x 5) (x 5) (x 6)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalSmall
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (75001 : ℚ))
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (423870 : ℚ))
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
def Predicate9 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 19) ≤ (x 18))
def Predicate15 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 17)) + (x 15) + (1 : ℚ)) ≤ ((x 8) + (x 9)))
def Predicate16 (x : ℕ → ℚ) : Prop := ((x 11) = (((2 : ℚ) * (x 15)) + ((2 : ℚ) * (x 16)) + (x 17) + (-(x 18)) + ((2 : ℚ) * (x 14))))
def Predicate17 (x : ℕ → ℚ) : Prop := (((x 8) + ((x 15) - ((2 : ℚ) * (x 19))) + ((4 : ℚ) * (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ))))) + (2097176 : ℚ)) ≤ ((9 : ℚ) * (x 1)))
def Predicate18 (x : ℕ → ℚ) : Prop := (((24 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11) - (x 10))) ≤ (((20 : ℚ) * ((x 17) + (x 19))) + ((3 : ℚ) * ((x 15) - ((2 : ℚ) * (x 19)))) + ((16 : ℚ) * (((x 10) + (x 14)) - ((524288 : ℚ) + (((x 18) - (x 19)) / (2 : ℚ))))) + ((184 : ℚ) * (x 4)) + ((144 : ℚ) * (x 5)) + ((-24 : ℚ) * (x 7)) + ((-208 : ℚ) * (x 6))))
def Predicate20 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
def Predicate24 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
def Predicate26 (x : ℕ → ℚ) : Prop := (((((((-(21541067527994279299652 : ℚ)) + ((3897828614895838 : ℚ) * (x 2))) + ((10733513081111996 : ℚ) * (x 4))) + ((5365823801004356 : ℚ) * (x 5))) + ((-(3415371313416986 : ℚ)) * (x 6))) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate30 (x : ℕ → ℚ) : Prop := (((25165824 : ℚ) + ((-(134 : ℚ)) * (x 4)) + ((-(96 : ℚ)) * (x 5)) + ((126 : ℚ) * (x 6)) + ((-(24 : ℚ)) * (x 10)) + ((-(24 : ℚ)) * (x 11)) + ((24 : ℚ) * (x 13)) + ((-(9 : ℚ)) * (x 15)) + ((-(19 : ℚ)) * (x 17)) + ((-(1 : ℚ)) * (x 19))) ≤ (0 : ℚ))
def Predicate31 (x : ℕ → ℚ) : Prop := ((x 16) ≥ (0 : ℚ))
structure NativeRows (x : ℕ → ℚ) : Prop where
  row0 : Predicate0 x
  row1 : Predicate1 x
  row2 : Predicate2 x
  row3 : Predicate3 x
  row4 : Predicate4 x
  row5 : Predicate5 x
  row6 : Predicate6 x
  row7 : Predicate7 x
  row8 : Predicate8 x
  row9 : Predicate9 x
  row10 : Predicate10 x
  row11 : Predicate11 x
  row12 : Predicate12 x
  row13 : Predicate13 x
  row14 : Predicate14 x
  row15 : Predicate15 x
  row16 : Predicate16 x
  row17 : Predicate17 x
  row18 : Predicate18 x
  row30 : Predicate30 x
  row31 : Predicate31 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate24 x

def Predicate32 (x : ℕ→ℚ) := x 11≤ x 13+x 1-4
def Predicate33 (x : ℕ→ℚ) := x 11≤2*x 13+2*x 12-2
def ShiftedUpper (x : ℕ→ℚ) := Predicate32 x ∨ Predicate33 x

def Predicate34 (x : ℕ→ℚ) : Prop := x 11≤ x 10
def Predicate35 (x : ℕ→ℚ) : Prop := x 11≤2*x 8+4*x 14
def PolarUpper (x : ℕ→ℚ) : Prop := Predicate34 x ∨ Predicate35 x

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalSmall
end
section
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open BetaKernel.Table B6430Wall1R

set_option autoImplicit false
set_option maxHeartbeats 18000000

def leadingObjective (x : ℕ → ℚ) (z : ℚ) : ℚ :=
  (1000000*x 1 + 2486881*x 4 + 1243338*x 5 - 1104114*x 6 - 63521*z)/1000000

def directObjective (x : ℕ → ℚ) (z : ℚ) : ℚ :=
  (1000000*x 1 + 2501795*x 4 + 1250811*x 5 - 1061750*x 6 - 56231*z)/1000000

def evenObjective47 (x : ℕ → ℚ) (z : ℚ) : ℚ :=
  (1000000*x 1 + 2411625*x 4 + 1205709*x 5 - 1110330*x 6 - 75537*z)/1000000

def terminalPrices (x : ℕ → ℚ) (z : ℚ) : Prop :=
  287465 ≤ directObjective x z ∨ 283982 ≤ leadingObjective x z ∨ 279757 ≤ evenObjective47 x z

def qDegree (x : ℕ → ℚ) : ℚ := 524288+(x 18-x 19)/2
def uDegree (x : ℕ → ℚ) : ℚ := x 17+x 15-x 19
def yDegree (x : ℕ → ℚ) : ℚ := x 15-2*x 19

def sRow (x : ℕ → ℚ) : Prop :=
  4*x 6-2*x 5-3*x 4 ≤ x 10+x 14-qDegree x

def logRow (x : ℕ → ℚ) (z:ℚ) : Prop :=
  126*qDegree x-46*x 14-40*x 10-137*uDegree x+57*yDegree x-576*x 4-288*x 5+256*x 6 ≤ 0 ∨
  348*qDegree x-200*x 14-198*x 10-188*uDegree x+30*yDegree x-1200*x 4-804*x 5+568*x 6-
    40*(qDegree x-524288)-16*(x 8-z) ≤ 0 ∨
  59*qDegree x-10*x 14-25*x 10-50*uDegree x+22*yDegree x-125*x 4-125*x 5+120*x 6 ≤ 0

def smallRow (x : ℕ → ℚ) : Prop :=
  8*(1048576+x 13-x 11-x 10)+(x 15-2*x 19) ≤
    2*(2*x 17+x 15+20*(x 4+x 5)-4*x 5-20*x 6)+2*(x 18-x 19)

def wall1RowI (x : ℕ → ℚ) : Prop :=
  4*(111*524288-57*x 14+66*(qDegree x-524288)-52*x 10-95*uDegree x-
    260*(x 4+x 5)+260*x 6)+127*yDegree x ≤ 0

def wall1Correction (x : ℕ → ℚ) : Prop :=
  qDegree x + 2*yDegree x ≤ x 10/2 + uDegree x + x 14 + 2*x 6 + 2*(x 4 + x 5)

def wall1RowIII (x : ℕ → ℚ) : Prop :=
  80*524288-80*x 14+60*(qDegree x-524288)-40*x 10-60*uDegree x+
    15*yDegree x-200*(x 4+x 5)+176*x 6+16*x 5 ≤ 0

def wall1Fourth (x : ℕ → ℚ) : Prop :=
  80*524288-80*x 14+60*(qDegree x-524288)-40*x 10-60*uDegree x+
    15*yDegree x-160*(x 4+x 5)+176*x 6 ≤ 0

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

theorem cut_disjunction {x : ℕ → ℚ} (row : DegreeRows x) :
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

theorem derivative_cut {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 302400759+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 303738428+1142*x 6)
    (log : logRow x z) :
    terminalPrices x z := by
  unfold terminalPrices directObjective leadingObjective evenObjective47
  by_contra fail
  push Not at fail
  obtain ⟨direct,leading,even⟩:=fail
  have disj := cut_disjunction row
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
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
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate16 at p16
  rcases disj with cc | ⟨c, p, bb⟩
  · rcases log with log|log|log <;> linarith only [direct,leading,even,log,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,cc]
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    rcases log with log|log|log <;> linarith only [direct,leading,even,log,s,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,hz,short39,tight42,c,p,bb]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
section
-- site data common to all G. i = lowAllowance, b = orderOneCredit.
namespace AstraLog6430
set_option maxHeartbeats 5100000
set_option maxRecDepth 6000
structure Site (i b v K r e w : ℤ) : Prop where
  ii : 0 ≤ i
  bi : b ≤ i
  bn : 0 ≤ b
  vn : 0 ≤ v
  iv : i + v ≤ 1
  en : 0 ≤ e
  eu : e ≤ 1
  er : (r-e)%2 = 0
  rn : 0 ≤ r
  k : -i ≤ K
  so : 4*v-3*i+b ≤ 2*K-w

/-- The order of the logarithmic root is chosen once for the entire curve.
A separable ratio has charge at least −1. At all greater depths the order
K−r+w, after subtracting the even second denominator, is even. -/
def gain (j l : ℕ) (i b v K r e w G L a : ℤ) : ℤ :=
  if l=0 then 80*K+137*r-46*w-57*e-80*G+80*L-256*v+576*i-288*b
  else if j=3 then 99*K+47*r-10*e-50*w-37*G+37*L-142*v+300*i-99*b+10*(G-G%16)+4*(a-a%2)
  else 50*K+50*r-22*e-10*w-49*G+50*L-120*v+125*i
variable {i b v K r e w G L a : ℤ} {j l : ℕ}

def Depth (l : ℕ) (G L t : ℤ) : Prop :=
  (l=1 → -2≤ L ∧ (L<0 → t%4=2)) ∧
  (2≤ l → 32∣G ∧ t%4=0 ∧ (0< G → -G≤8*L))

theorem zero (s : Site i b v K r e w) (an:0≤a)
    (upper : w ≤ r+i) (neg : w < 0 → -w ≤ K)
    (three : v=1 → 2 ≤ r ∧ w ≤ 0 ∧ (w<0 → 1-w ≤ K))
    (log : -(K-r+w) ≤ L ∨ K-r+w ≤ L)
    (sep : l=0 → -1≤ L) (par : l≠0 → (K-r+w)%2=0)
    (depth : Depth l 0 L (K-r+w)) :
    0 ≤ gain j l i b v K r e w 0 L a := by
  rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k,so⟩
  have iu : i≤1 := by omega
  unfold gain
  split
  · rename_i h0
    have sl := sep h0
    by_cases hv : v=1 <;> by_cases hw : w<0 <;> interval_cases i <;> interval_cases e <;> by_cases hw0 : K≤0 <;> omega
  · rename_i h0
    have pl := par h0
    split
    · have ap:a%2≤a:=by omega
      norm_num
      by_cases hv : v=1 <;> by_cases hw : w<0 <;> interval_cases i <;> interval_cases e <;> by_cases hk : K≤0 <;> omega
    · by_cases h1 : l=1
      · obtain ⟨hl,ht⟩ := depth.1 h1
        by_cases hv : v=1 <;> by_cases hw : w<0 <;> interval_cases i <;> interval_cases e <;> by_cases hw0 : K≤0 <;> omega
      · have ht := (depth.2 (by omega)).2.1
        by_cases hv : v=1 <;> by_cases hw : w<0 <;> interval_cases i <;> interval_cases e <;> by_cases hw0 : K≤0 <;> omega

theorem far (s : Site i b v K r e w) (an:0≤a) (jl:j=3→l=0∨l=1) (g8 : 8 ≤ G)
    (far : G ≤ r) (log : -G ≤ 4*L) (gdiv : 8 ∣ G)
    (wu : w ≤ 2*r+i) (sep : l=0 → -1≤ L) (depth : Depth l G L (K-r+w))
    (j16 : j≠3 → 16 ∣ G)
    (wide : l≠0 → j≠3 → 5*G≤4*r ∨ 2*G≤ w+r) :
    0 ≤ gain j l i b v K r e w G L a := by
  rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k,so⟩
  have iu : i≤1 := by omega
  unfold gain
  split
  · rename_i h0
    have := sep h0
    omega
  · rename_i hl
    split
    · rename_i hj
      obtain ⟨ls,md⟩:=depth.1 ((jl hj).resolve_left hl)
      have ap:a%2≤a:=by omega
      have gg:G%16≤8:=by omega
      by_cases hi:16≤G
      · linarith only [ls,ap,gg,hi,far,so,wu,iv,vn,ii,bi,eu]
      have fix:G=8:=by omega
      subst G
      norm_num
      by_cases lv:L<0
      · have h:=md lv
        have rep : 4 ≤ 2*K-w+3*i-b-4*v+2*r+i-w ∨ 9≤r ∨ v=1 ∨ i=1 := by
          by_cases rr:r=8
          · clear * - rr h so wu iv vn ii bn bi
            by_cases hw:w≤14 <;> omega
          omega
        clear * - rep far ls so ii bi bn iv vn wu en eu er ap
        rcases rep with h|h|h|h <;> by_cases rr:r=8 <;> omega
      omega
    · rename_i hj
      have div := j16 hj
      have big : 16 ≤ G := by omega
      have hh : -G≤8*L := by
        by_cases h1 : l=1
        · have := (depth.1 h1).1
          omega
        · exact (depth.2 (by omega)).2.2 (by omega)
      rcases wide hl hj with wide | wide <;> omega

theorem near (s : Site i b v K r e w) (an:0≤a) (three : v=1 → 2 ≤ r)
    (unit : K=r-w) (log : G-L ≤ r+i)
    (g8 : 8 ≤ G) (gdiv : 8 ∣ G) (ve : v=1 → e=1) (j16 : j≠3 → 16 ∣ G) :
    0 ≤ gain j l i b v K r e w G L a := by
  rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k,so⟩
  have iu : i≤1 := by omega
  unfold gain
  split
  · by_cases hv : v=1 <;> interval_cases i <;> interval_cases e <;> by_cases hr : r≤1 <;> omega
  split
  · have c : 0 ≤ G-G%16 := by omega
    have ap:a%2≤a:=by omega
    by_cases rr:r≤1
    · interval_cases r <;> interval_cases i <;> interval_cases e <;> omega
    by_cases hv:v=1
    · have := three hv
      linarith only [log,unit,c,ap,ii,bi,so,eu,hv,rr,show 2≤r by omega]
    have vv:v=0:=by omega
    by_cases r2:r=2
    · interval_cases i <;> interval_cases e <;> omega
    linarith only [log,unit,c,ap,ii,bi,so,eu,vv,show 3≤r by omega]
  · rename_i hj
    have big : 16 ≤ G := by omega
    by_cases hv : v=1
    · have h3 := three hv
      have h4 := ve hv
      have h5 : 3≤ r := by omega
      have h6 : 3≤ K := by omega
      omega
    · by_cases hk : K≤0 <;> interval_cases i <;> interval_cases e <;> omega

theorem mainCase (s : Site i b v K r e w) (g8 : 8 ≤ G)
    (an : 0 ≤ a) (three : v=1 → a=1)
    (we : w=2*G+a-r) (wu : w≤2*r+i-4*v) (pay : 5*w≤4*G+4*r-2*e+5*i+2)
    (badLog : 24*L < -G →
        (8*L = -G ∧ G%3 ≠ 0 ∧ (8*(K-r+w) ≤ 9*G ∨ 11*G ≤ 8*(K-r+w))) ∨
        (16*L = -G ∧ G%3 ≠ 0 ∧ (16*(K-r+w) ≤ 21*G ∨ 23*G ≤ 16*(K-r+w))) ∨
        (L = -2 ∧ (G=8 ∨ G=16 ∨ G=24 ∨ G=32 ∨ G=40) ∧ (K-r+w)%4 = 2))
    (sep : l=0 → -1≤ L) (gdiv : 8 ∣ G) (depth : Depth l G L (K-r+w))
    (jl : j=3 → l=0 ∨ l=1) (j16 : j≠3 → 16 ∣ G)
    (par:l≠0→(K-r+w)%2=0) :
    0 ≤ gain j l i b v K r e w G L a := by
  let D := 3*r-2*G
  have dl : a-i+4*v ≤ D := by dsimp [D]; omega
  have au : 5*a ≤ 3*D-2*e+5*i+2 := by dsimp [D]; omega
  have pe : (D-e)%2=0 := by have := s.er; dsimp [D]; omega
  rcases s with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k,so⟩
  have iu : i≤1 := by omega
  unfold gain
  split
  · rename_i hh
    have ls := sep hh
    let row := 80*K+137*r-46*w-57*e-80*G+80*L-256*v+576*i-288*b
    change 0 ≤ row
    have core : 10*G+143*D-18*a-171*e-288*v+1368*i-744*b-240 ≤ 3*row := by
      unfold row D
      linarith only [so,we,ls]
    by_cases ok : 0 ≤ row
    · exact ok
    have bd : i=0 ∧ v=0 ∧ (D=0 ∨ D=1) := by
      clear * - core ok dl pe an ii vn bn bi eu en g8 iv iu
      clear_value D row
      have vv : v=0 ∨ v=1 := by omega
      rcases vv with vv|vv <;> interval_cases i <;> interval_cases e <;> omega
    rcases bd with ⟨i0,v0,hD|hD⟩
    · have lo : 24≤ G := by unfold D at hD; omega
      omega
    · have he : e=1 := by omega
      have ha : a=0 := by omega
      have lo : 16≤ G := by unfold D at hD; omega
      have hw : w+1≤2*K := by omega
      unfold row D at *
      omega
  · rename_i hl
    split
    · rename_i hj
      have h1 : l=1 := (jl hj).resolve_left hl
      obtain ⟨ls,mod⟩ := depth.1 h1
      have gg:G%16≤8:=by omega
      have ap:a%2≤a:=by omega
      have pe2:=par hl
      by_cases big:48≤G
      · linarith only [ls,gg,ap,big,so,wu,we,an,ii,vn,eu,bi]
      have casesG:G=8∨G=16∨G=24∨G=32∨G=40:=by omega
      by_contra! bad
      have low : -1≤3*r-2*G := by clear * - we wu an iv vn;omega
      have high : 3*r-2*G≤8 := by
        clear * - bad ls so we an ii vn en eu bi gg g8
        have h8 : -3 ≤ 21*a-24*(a%2) := by clear * - an;omega
        by_contra! nh
        have dh : 9≤3*r-2*G := by omega
        linarith only [bad,ls,so,we,ii,vn,eu,bi,gg,h8,dh,g8]
      have a6 : a≤6 := by unfold D at au; clear * - au high en iu;omega
      clear * - casesG low high ls mod pe2 so wu we an a6 ii iu vn en eu bi bn iv er three pay bad
      rcases casesG with rfl|rfl|rfl|rfl|rfl <;> norm_num at *
      · obtain ⟨hr,hu⟩ : 5≤r ∧ r≤8 := by omega
        interval_cases r <;> by_cases neg:L<0 <;>
          first | omega | (interval_cases i <;> first | omega | (interval_cases a <;> first | omega | (by_cases hv:v=1 <;> omega)))
      · obtain ⟨hr,hu⟩ : 11≤r ∧ r≤13 := by omega
        interval_cases r <;> by_cases neg:L<0 <;>
          first | omega | (interval_cases i <;> first | omega | (interval_cases a <;> first | omega | (by_cases hv:v=1 <;> omega)))
      · obtain ⟨hr,hu⟩ : 16≤r ∧ r≤18 := by omega
        interval_cases r <;> by_cases neg:L<0 <;>
          first | omega | (interval_cases i <;> first | omega | (interval_cases a <;> first | omega | (by_cases hv:v=1 <;> omega)))
      · obtain ⟨hr,hu⟩ : 21≤r ∧ r≤24 := by omega
        interval_cases r <;> by_cases neg:L<0 <;>
          first | omega | (interval_cases i <;> first | omega | (interval_cases a <;> first | omega | (by_cases hv:v=1 <;> omega)))
      · obtain ⟨hr,hu⟩ : 27≤r ∧ r≤29 := by omega
        interval_cases r <;> by_cases neg:L<0 <;>
          first | omega | (interval_cases i <;> first | omega | (interval_cases a <;> first | omega | (by_cases hv:v=1 <;> omega)))
    · rename_i hj
      by_cases h1 : l=1
      · have div := j16 hj
        have big : 16≤ G := by omega
        obtain ⟨lo,parity⟩ := depth.1 h1
        by_cases h16 : G=16
        · by_cases hj : 12≤ r
          · omega
          have r11 : r=11 := by omega
          by_cases hL : L<0
          · have := parity hL
            have hi : a≤2 := by omega
            interval_cases i <;> interval_cases a <;> omega
          · omega
        have big' : 32≤ G := by omega
        linarith only [big',lo,so,we,wu,an,ii,eu,bn,vn]
      have h2 : 2≤ l := by omega
      obtain ⟨d,mod,lg⟩ := depth.2 (by omega)
      have big : 32≤ G := by omega
      by_cases hl : -G≤16*L
      · linarith only [big,hl,so,we,wu,an,ii,eu,bn,vn]
      rcases badLog (by omega) with ⟨ls,_,low|high⟩ | ⟨ls,_,_⟩ | ⟨_,_,km⟩
      · linarith only [big,low,ls,so,we,wu,an,ii,eu,bn,vn]
      · by_cases hv : v=1
        · have := three hv
          linarith only [big,high,ls,we,wu,ii,eu,this,hv]
        · have vz : v=0 := by omega
          by_cases wide : 160 ≤ G
          · linarith only [wide,high,ls,we,pay,wu,en,eu,ii,vz]
          · have hG : G=32 ∨ G=64 ∨ G=96 ∨ G=128 := by omega
            rcases hG with hG|hG|hG|hG <;> interval_cases i <;> interval_cases e <;> omega
      · omega
      · omega

-- Residual III at G=8. The fourth-power congruence is essential.

theorem pow_two_mod_three (j : ℕ) : ((2 : ℤ)^j) % 3 ≠ 0 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ, Int.mul_emod]
    have small : (2 : ℤ)^j % 3 = 1 ∨ (2 : ℤ)^j % 3 = 2 := by omega
    rcases small with h | h <;> rw [h] <;> decide

/-- The only negative logarithmic orders which require the hard-case residues. -/
theorem bad_log_of_powers (j l : ℕ) (G h u d : ℤ)
    (j3 : 3 ≤ j) (hl : l + 3 ≤ j ∨ (j = 3 ∧ l = 1))
    (he : h = (2 : ℤ)^l) (hg : (2 : ℤ)^j ∣ G) (g8 : 8 ≤ G)
    (dl : -(u % 2) ≤ d) (bad : 24 * (h * d) < -G) :
    (8*(h*d) = -G ∧ G%3 ≠ 0 ∧ (8*(h*u) ≤ 9*G ∨ 11*G ≤ 8*(h*u))) ∨
      (16*(h*d) = -G ∧ G%3 ≠ 0 ∧ (16*(h*u) ≤ 21*G ∨ 23*G ≤ 16*(h*u))) ∨
      (h*d = -2 ∧ (G=8 ∨ G=16 ∨ G=24 ∨ G=32 ∨ G=40) ∧ (h*u)%4 = 2) := by
  have hp : 0 < h := by rw [he]; positivity
  have dn : d < 0 := by
    by_contra! d0
    have pp := mul_nonneg hp.le d0
    omega
  have de : d = -1 := by omega
  have odd : u % 2 = 1 := by omega
  rw [de, mul_neg_one] at bad ⊢
  rcases hl with hl | ⟨rfl, rfl⟩
  · obtain ⟨q, hq⟩ := hg
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
    have size : (2 : ℤ)^(l+3+k) = 8*h*((2 : ℤ)^k) := by
      rw [he, pow_add, pow_add]
      norm_num
      <;> ring
    rw [size] at hq
    have qeq : (2 : ℤ)^k * q = 1 ∨ (2 : ℤ)^k * q = 2 := by
      have eq : G = (8*h)*((2 : ℤ)^k*q) := by rw [hq]; ring
      have lo : 1 ≤ (2 : ℤ)^k*q := by
        by_contra! hn
        rw [eq] at g8
        have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 8*h by positivity) (show (2 : ℤ)^k*q ≤ 0 by omega)
        omega
      have hi : (2 : ℤ)^k*q < 3 := by
        by_contra! hn
        have hh := mul_le_mul_of_nonneg_left hn (show 0 ≤ 8*h by positivity)
        omega
      omega
    have branches : G=8*h ∨ G=16*h := by
      have eq : G = (8*h)*((2 : ℤ)^k*q) := by rw [hq]; ring
      rcases qeq with hx|hx <;> rw [hx] at eq <;> omega
    rcases branches with gEq|gEq
    · have gmod : G % 3 ≠ 0 := by
        rw [gEq, he, show (8 : ℤ)=2^3 by decide, ← pow_add]
        exact pow_two_mod_three _
      refine Or.inl ⟨by omega, gmod, ?_⟩
      rw [gEq]
      have hu : u ≤ 9 ∨ 11 ≤ u := by omega
      rcases hu with hu | hu
      · left; nlinarith only [mul_le_mul_of_nonneg_left hu hp.le]
      · right; nlinarith only [mul_le_mul_of_nonneg_left hu hp.le]
    · have gmod : G % 3 ≠ 0 := by
        rw [gEq, he, show (16 : ℤ)=2^4 by decide, ← pow_add]
        exact pow_two_mod_three _
      refine Or.inr (Or.inl ⟨by omega, gmod, ?_⟩)
      rw [gEq]
      have hu : u ≤ 21 ∨ 23 ≤ u := by omega
      rcases hu with hu | hu
      · left; nlinarith only [mul_le_mul_of_nonneg_left hu hp.le]
      · right; nlinarith only [mul_le_mul_of_nonneg_left hu hp.le]
  · norm_num at he hg
    subst h
    exact Or.inr (Or.inr (by omega))

/-- Round the near-place error order down to an even integer before scaling. -/
theorem near_log_bound {h t C G a w r i d1 L : ℤ}
    (hp : 0 < h) (gdiv : 2*h ∣ G) (hc : 2*C ≤ r+i)
    (cn : 0 ≤ C) (d1n : 0 ≤ d1) (an : 0 ≤ a) (hw : w-G+h ≤ i)
    (log : h*(t-t%2) ≤ L)
    (order : min (a+2*G-w-r) (G+d1-C) ≤ h*t) :
    G-L ≤ r+i := by
  have loss := mul_le_mul_of_nonneg_left (show t%2 ≤ 1 by omega) hp.le
  rw [mul_sub] at log
  rw [mul_one] at loss
  have ht : h*t-h ≤ L := by linarith only [log, loss]
  rcases min_cases (a+2*G-w-r) (G+d1-C) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin] at order
    linarith only [order, ht, hw, an]
  · rw [hmin] at order
    by_cases ch : h ≤ C
    · linarith only [order, ht, hc, d1n, ch]
    · obtain ⟨k, ke⟩ := gdiv
      have te : 2*k ≤ t := by
        by_contra! lt
        have hh := mul_le_mul_of_nonneg_left (show t ≤ 2*k-1 by omega) hp.le
        rw [mul_sub, mul_one] at hh
        have ee : h*(2*k) = G := by rw [ke]; ring
        omega
      have te' : 2*k ≤ t-t%2 := by omega
      have hh := mul_le_mul_of_nonneg_left te' hp.le
      rw [mul_sub] at hh
      have ee : h*(2*k)=G := by rw [ke]; ring
      linarith only [hh, log, ee, hc, cn]

theorem scale_dvd (j l : ℕ) (hl : l+3 ≤ j ∨ (j=3 ∧ l=1)) :
    4*(2:ℤ)^l ∣ (2:ℤ)^j := by
  have h : l+2 ≤ j := by omega
  rw [← show (2:ℤ)^2=4 by decide, ← pow_add, add_comm 2 l]
  exact pow_dvd_pow _ h

theorem depth_of_log (j l : ℕ) (G h u d z t : ℤ)
    (hl : l+3 ≤ j ∨ (j=3 ∧ l=1)) (he : h=(2:ℤ)^l)
    (gd : (2:ℤ)^j ∣ G) (zd : (2:ℤ)^j ∣ z) (ord : h*u=z+t)
    (lo : -(u%2)≤ d) : Depth l G (h*d) t := by
  constructor
  · intro l1
    have d4 : (4:ℤ) ∣ z :=
      dvd_trans (show (2:ℤ)^2 ∣ (2:ℤ)^j from pow_dvd_pow _ (by omega)) zd
    rw [l1] at he
    norm_num at he
    subst h
    omega
  · intro l2
    have jl : l+3≤ j := by omega
    have d32 : (32:ℤ) ∣ G :=
      dvd_trans (show (2:ℤ)^5 ∣ (2:ℤ)^j from pow_dvd_pow _ (by omega)) gd
    have d4 : (4:ℤ) ∣ z :=
      dvd_trans (show (2:ℤ)^2 ∣ (2:ℤ)^j from pow_dvd_pow _ (by omega)) zd
    have d4' : (4:ℤ) ∣ h*u := dvd_mul_of_dvd_left
      (show (4:ℤ) ∣ h by rw [he]; exact pow_dvd_pow 2 l2) _
    refine ⟨d32,by omega,?_⟩
    intro gp
    have div : 8*h ∣ G := by
      rw [he,show (8:ℤ)=2^3 by decide,←pow_add,add_comm]
      exact dvd_trans (pow_dvd_pow _ jl) gd
    have large := Int.le_of_dvd gp div
    have dp : -1 ≤ d := by omega
    have hp : 0 < h := by rw [he]; positivity
    linarith only [large,mul_le_mul_of_nonneg_left dp hp.le]

theorem away_log_bound {h z u y d : ℤ} (hp : 0 < h) (zd : 2*h ∣ z)
    (ordEq : h*u=z+y) (log : -(u%2) ≤ d) :
    -y ≤ h*d ∨ y ≤ h*d := by
  obtain ⟨k, ke⟩ := zd
  have dy : y = h*(u-2*k) := by rw [mul_sub, ← mul_assoc, show h*2=2*h by ring, ← ke]; omega
  have hn : -h ≤ h*d := by
    have d1 : -1 ≤ d := by omega
    simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left d1 hp.le
  by_cases even : u%2=0
  · have d0 : 0 ≤ d := by omega
    have hh := mul_nonneg hp.le d0
    omega
  · by_cases low : u-2*k ≤ -1
    · right
      have hh := mul_le_mul_of_nonneg_left low hp.le
      rw [mul_neg_one, ← dy] at hh
      omega
    · left
      have high : 1 ≤ u-2*k := by omega
      have hh := mul_le_mul_of_nonneg_left high hp.le
      rw [mul_one, ← dy] at hh
      omega

end AstraLog6430
end
section
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open BetaKernel.Table B6430Wall1R
set_option autoImplicit false
set_option maxHeartbeats 41000000
set_option maxRecDepth 8000

def wall1RowII48 (x : ℕ → ℚ) : Prop :=
  104*524288 - 8*x 14 + 44*(qDegree x-524288) ≤
    32*x 10 + 116*uDegree x - 57*yDegree x + 212*(x 4+x 5) - 216*x 6

def smallRow47 (x : ℕ → ℚ) (z : ℚ) : Prop :=
  32*(1048576+x 13-x 11)+12*x 17+16*x 15+20*z ≤
    44*x 10+176*(x 4+x 5)-80*x 6+20*x 8+10*(x 18-x 19)+5*(x 15-2*x 19)+20*x 19

/-- The small and Hasse-flat certificates use the same geometric projection. -/
theorem complementary_cut {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 302400759+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 303738428+1142*x 6)
    (cases : (smallRow x ∧ smallRow47 x z) ∨ wall1RowII48 x) :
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
  unfold terminalPrices directObjective leadingObjective evenObjective47
  rcases cases with sm|rii
  · by_contra fail
    push Not at fail
    obtain ⟨objD,objL,objE⟩:=fail
    obtain ⟨sm, sm47⟩ := sm
    unfold smallRow at sm
    unfold smallRow47 at sm47
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,sm,sm47,hz,hzt,short39,tight42,objD,objL,objE]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,sm,sm47,hz,hzt,short39,tight42,objD,objL,objE]
  · by_contra fail
    push Not at fail
    obtain ⟨objD,objL,objE⟩:=fail
    unfold wall1RowII48 qDegree uDegree yDegree at rii
    rcases disj with cc | ⟨c, p, bb⟩
    · linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,cc,rii,hz,hzt,short39,tight42,objD,objL,objE]
    · unfold terminalSmall.Predicate33 at c
      unfold terminalSmall.Predicate35 at p
      linarith only [n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,odd,r,c,p,bb,rii,hz,hzt,short39,tight42,objD,objL,objE]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
