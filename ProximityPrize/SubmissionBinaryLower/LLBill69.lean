import ProximityPrize.SubmissionBinaryLower.CapsBilling65
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
def LLNarrow70 (x:ℕ→ℚ) (z db dp dt cash:ℚ) : Prop :=
  yDegree x=1024 ∧
  169*db+106*dp≤53*(x 10/2)+53*uDegree x-106*yDegree x-10*(qDegree x-x 14)-53*qDegree x+
    63*(x 4+x 5)-212*x 6-3392+142*1 ∧
  166*db+104*dp≤52*(x 10/2)+52*uDegree x-104*yDegree x-10*(qDegree x-x 14)-52*qDegree x+
    92*(x 4+x 5)-208*x 6-3328+320*1+cash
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
 41*db+26*dp≤13*(x 10/2)+13*uDegree x-26*yDegree x-2*(qDegree x-x 14)-13*qDegree x+15*(x 4+x 5)-31*x 6+13*(-128)+37*(1) ∧
 22322*db+14000*dp≤7000*(x 10/2)+7000*uDegree x-14000*yDegree x-1322*(qDegree x-x 14)-7000*qDegree x+12008*(x 4+x 5)-17061*x 6+7000*(-128)+19678*(1)
def LLBroad70 (x:ℕ→ℚ) (db dp:ℚ):Prop :=
 4096≤yDegree x ∧
 35*db+22*dp≤11*(x 10/2)+11*uDegree x-19*yDegree x-2*(qDegree x-x 14)-11*qDegree x+25*(x 4+x 5)-30*x 6+11*(-16) ∧
 35*db+22*dp≤11*(x 10/2)+11*uDegree x-22*yDegree x-2*(qDegree x-x 14)-11*qDegree x+23*(x 4+x 5)-28*x 6+11*(-16) ∧
 484*db+304*dp≤152*(x 10/2)+152*uDegree x-304*yDegree x-28*(qDegree x-x 14)-152*qDegree x+390*(x 4+x 5)-368*x 6+152*(-16)
def LLBill69 (x:ℕ→ℚ) (z db dp dt cash:ℚ) : Prop :=
 LLNarrow70 x z db dp dt cash ∨
 (LLShort70 x db dp ∧ (96*db+60*dp≤30*(x 10/2)+30*uDegree x-13*yDegree x-6*(qDegree x-x 14)-30*qDegree x+62*(x 4+x 5)-73*x 6+30*(-4) ∨ 246*db+157*dp≤76*(x 10/2)+81*uDegree x-37*yDegree x-13*(qDegree x-x 14)-81*qDegree x+129*(x 4+x 5)-191*x 6+81*(-4)+2*cash)) ∨
 (LLArc70 x db dp ∧ (62*db+40*dp≤19*(x 10/2)+21*uDegree x-40*yDegree x-3*(qDegree x-x 14)-21*qDegree x+38*(x 4+x 5)-49*x 6+21*(-16)+46*((yDegree x+44)/2)+1*cash)) ∨
 (LLLow70 x db dp ∧ (39*db+39*dp≤7*(x 10/2)+32*uDegree x-29*yDegree x+7*(qDegree x-x 14)-32*qDegree x+52*(x 4+x 5)-52*x 6+32*(-32)+52*(yDegree x/3)+5*cash)) ∨
 (LLDeep70 x db dp ∧ (78*db+53*dp≤23*(x 10/2)+30*uDegree x-53*yDegree x-2*(qDegree x-x 14)-30*qDegree x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(yDegree x/4)+1*cash)) ∨
 LLWide70 x db dp ∨
 LLBroad70 x db dp
end ProximityPrize.SubmissionBinaryLower.T60
