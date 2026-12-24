import ProximityPrize.SubmissionBinaryLower.Narrow62
import ProximityPrize.SubmissionBinaryLower.BetaJointSparse63
import ProximityPrize.SubmissionBinaryLower.BetaJointGrid63
import ProximityPrize.SubmissionBinaryLower.BetaJointMixed63
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1600000

namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
open Polynomial B6444Field
open scoped Classical
variable {F : Type} [Field F] [CharP F 2] {S : Source F} {p : F[X]}
variable (η : BF64 →+* F)
local notation "Hi" => linear η high6
local notation "Lo" => linear η low6
attribute [local irreducible] linear

/-- Uniform bound for the joint locus of the 256 by 8192 split. -/
theorem finish_joint63 [IsAlgClosed F] {R : Finset F}
    (f : Frame S 256 8192 Hi Lo p) (rt : B6445Zero.Joint S R) :
    4 * R.card ≤ 3 * S.U.natDegree + 146 := by
  by_cases large : 3640 ≤ S.U.natDegree
  · have h := finish_joint62 η f rt
    omega
  by_cases pos : 0 < S.e.natDegree
  · have h := B6445Zero.cut_card (Pole53.at6_9344 η f pos (by omega)) rt
    omega
  by_cases med : 3200 ≤ S.U.natDegree
  · have h := B6445Zero.cut_card (Uniform53.price6a η f med (by omega)) rt
    omega
  have e : S.e.natDegree = 0 := by omega
  have top : S.U.natDegree = max (256*S.e.natDegree+128) (256*p.natDegree) := f.top
  by_cases zero : p.natDegree = 0
  · have h := B6445Zero.cut_card (f.direct 128 (by omega)) rt
    omega
  by_cases one : p.natDegree = 1
  · have h := B6445Zero.cut_card (JointSparse63.sparse1_63 η f e one.le) rt
    omega
  by_cases two : p.natDegree = 2
  · have h := B6445Zero.cut_card (JointSparse63.sparse2_63 η f e two.le) rt
    omega
  by_cases four : p.natDegree = 4
  · by_cases miss : p.coeff 3 = 0
    · have h := B6445Zero.cut_card (JointSparse63.sparse4_63 η f e four.le miss) rt
      omega
    have h := B6445Zero.cut_card (JointMixed63.mixed4_63 η f e four miss) rt
    omega
  by_cases eight : p.natDegree = 8
  · have h := B6445Zero.cut_card (JointGrid63.eight63 η f e (by omega)) rt
    omega
  have h := B6445Zero.cut_card (JointGrid63.ordinary63 η f e (by omega) (by omega) four eight) rt
  omega

end ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
