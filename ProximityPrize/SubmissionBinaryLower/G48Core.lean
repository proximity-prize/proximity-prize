import ProximityPrize.SubmissionBinaryLower.EvenShape48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table
set_option maxHeartbeats 42000000
set_option maxRecDepth 6300
structure Core48 (x:ℕ→ℚ) (z:ℚ):Prop where
 row:DegreeRows x
 hz:z≤x 8
 short39:1000*x 1+1310*(2*x 4+x 5)≤304300000+1195*x 6
 tight42:1000*x 1+1317*(x 4+x 5)≤305860000+1142*x 6
 cor:wall1Correction x
 op1:evenObjective47 x z<281289
 op2:leadingObjective x z<285937
 op3:directObjective x z<289577
def Core48.still (x:ℕ→ℚ) (z:ℚ):=(wall1RowI x∧lossE x∧Grows48 (x 14) ((x 18 - x 19)/2) (x 10) (x 17+x 15 - x 19)
 (x 15 - 2*x 19) (x 4+x 5) (x 5) (x 6)) ∨
  (wall1RowIII x∧lossEven72 x∧EvenRows49 x z 0 0)
