import ProximityPrize.SubmissionBinaryLower.CapsBilling65
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
def LLNarrow70 (x:ℕ→ℚ) (z db dp dt cash:ℚ) : Prop :=
  yDegree x=1024 ∧
  169*db+106*dp≤53*(x 10/2)+53*uDegree x-106*yDegree x-10*(qDegree x-x 14)-53*qDegree x+
    63*(x 4+x 5)-212*x 6-3392+142*1 ∧
  83*db+52*dp≤26*(x 10/2)+26*uDegree x-52*yDegree x-5*(qDegree x-x 14)-26*qDegree x+
    31*(x 4+x 5)-104*x 6-1664+160*1+cash
def LLShort70 (x:ℕ→ℚ) (db dp:ℚ):Prop :=
 64≤yDegree x ∧
 76*db+47*dp≤24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((yDegree x)) ∧
 99*db+62*dp≤31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)-75*x 6+31*(-4)
def LLArc70 (x:ℕ→ℚ) (db dp:ℚ):Prop :=
 256≤yDegree x ∧
 83*db+52*dp≤26*(x 10/2)+26*uDegree x-52*yDegree x-5*(qDegree x-x 14)-26*qDegree x+47*(x 4+x 5)-79*x 6+26*(-16)+57*(((yDegree x)+44)/2) ∧
 182*db+114*dp≤57*(x 10/2)+57*uDegree x-114*yDegree x-11*(qDegree x-x 14)-57*qDegree x+129*(x 4+x 5)-138*x 6+57*(-16)+99*((yDegree x+44)/2)
def LLLow70 (x:ℕ→ℚ) (db dp:ℚ):Prop :=
 512≤yDegree x ∧
 67*db+42*dp≤21*(x 10/2)+21*uDegree x-42*yDegree x-4*(qDegree x-x 14)-21*qDegree x+28*(x 4+x 5)-58*x 6+21*(-32)+48*((yDegree x)/3) ∧
 265*db+166*dp≤83*(x 10/2)+83*uDegree x-166*yDegree x-16*(qDegree x-x 14)-83*qDegree x+99*(x 4+x 5)-202*x 6+83*(-32)+233*(yDegree x/3)
def LLDeep70 (x:ℕ→ℚ) (db dp:ℚ):Prop :=
 2048≤yDegree x ∧
 51*db+32*dp≤16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+32*(x 4+x 5)-45*x 6+16*(-64)+38*((yDegree x)/4) ∧
 1470*db+922*dp≤461*(x 10/2)+461*uDegree x-922*yDegree x-87*(qDegree x-x 14)-461*qDegree x+1185*(x 4+x 5)-1207*x 6+461*(-64)+659*(yDegree x/4)
def LLWide70 (x:ℕ→ℚ) (db dp:ℚ):Prop :=
 2048≤yDegree x ∧
 51*db+32*dp≤16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+40*(x 4+x 5)-64*x 6+16*(-128)+15*(1) ∧
 41*db+26*dp≤13*(x 10/2)+13*uDegree x-26*yDegree x-2*(qDegree x-x 14)-13*qDegree x+15*(x 4+x 5)-31*x 6+13*(-128)+37*(1)
def LLBroad70 (x:ℕ→ℚ) (db dp:ℚ):Prop :=
 4096≤yDegree x ∧
 35*db+22*dp≤11*(x 10/2)+11*uDegree x-19*yDegree x-2*(qDegree x-x 14)-11*qDegree x+25*(x 4+x 5)-30*x 6+11*(-16) ∧
 35*db+22*dp≤11*(x 10/2)+11*uDegree x-22*yDegree x-2*(qDegree x-x 14)-11*qDegree x+23*(x 4+x 5)-28*x 6+11*(-16)
def LLBill69 (x:ℕ→ℚ) (z db dp dt cash:ℚ) : Prop :=
 LLNarrow70 x z db dp dt cash ∨
 LLShort70 x db dp ∨
 LLArc70 x db dp ∨
 LLLow70 x db dp ∨
 LLDeep70 x db dp ∨
 LLWide70 x db dp ∨
 LLBroad70 x db dp
end ProximityPrize.SubmissionBinaryLower.T60
