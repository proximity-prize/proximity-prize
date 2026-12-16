import ProximityPrize.SubmissionBinaryLower.BetaKernelTableEndpoints
import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroAll
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open B6401Params B6407IntFarkas B6407Table4Common B6407Table4NonK
open NonzeroP0
set_option maxHeartbeats 6000000
set_option maxRecDepth 8500

attribute [local irreducible] pointA
noncomputable def withTableA {D : KerD45Data} (S : KerD45Syzygy D) (x : Assignment) : Assignment :=
  { x with
    z0 := pointA S 0
    z1 := pointA S 1
    z2 := pointA S 2
    z3 := pointA S 3
    z4 := pointA S 4
    z5 := pointA S 5
    z6 := pointA S 6
    z7 := pointA S 7
    z8 := pointA S 8
    z9 := pointA S 9
    z10 := pointA S 10
    z11 := pointA S 11
    z12 := pointA S 12
    z13 := pointA S 13
    z14 := pointA S 14
    z15 := pointA S 15
    z16 := pointA S 16
    z17 := pointA S 17
    z18 := pointA S 18
    z19 := pointA S 19
    z20 := pointA S 20
    z21 := pointA S 21
    z22 := pointA S 22
  }



































end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
