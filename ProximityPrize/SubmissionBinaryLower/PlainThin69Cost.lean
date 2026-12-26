import ProximityPrize.SubmissionBinaryLower.GateShort41B
import ProximityPrize.SubmissionBinaryLower.ThinTotal69
import ProximityPrize.SubmissionBinaryLower.BetaDirectBase6436

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B64PlainThin69
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402LocalMoments
open B6407NativeLabelAssembly B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear B6407Table4Common B6407IntFarkas
open B6407TotalDegree
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407GateOrdinary (count same_counts)
open B6407HybridP64 (A linePow)
open B6401FactorBound (G_val)
open B6407H16Total (exceptionalCount nativeExceptional)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open B6430StrongFourthGates (moments_eq_affineMoments)
private theorem g2_src_early:
  affineMoments 1048575 4352 25345 4353 =
   ![9476481,27494430208,0,28829958408138496,94108191733766085568,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_src_full:
  affineMoments 1048575 4352 25345 25345 =
   ![100844161,1384167431936,0,1451403152401843712,24735369824026630067648,0,0,0]:=by
 apply extendPairReceipt 1048575 4352 25345 4353 10496 0 4352 0 4353 0 0 (by decide) _ _ g2_src_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_src_moments:
  moments 1048575 4352 25345 =
   (100844161,1384167431936,1451403152401843712,24735369824026630067648):=by
 rw[moments_eq_affineMoments,g2_src_full];rfl
private theorem g2_cof_early:
  affineMoments 1048575 4351 25340 4352 =
   ![9472128,27475485952,0,28810093944375424,94021741587469196224,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_cof_full:
  affineMoments 1048575 4351 25340 25340 =
   ![100801410,1383304347130,0,1450498143390073480,24715056616077958704550,0,0,0]:=by
 apply extendPairReceipt 1048575 4351 25340 4352 10494 0 4351 0 4352 0 0 (by decide) _ _ g2_cof_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_cof_moments:
  moments 1048575 4351 25340 =
   (100801410,1383304347130,1450498143390073480,24715056616077958704550):=by
 rw[moments_eq_affineMoments,g2_cof_full];rfl
theorem gate2_src_linear_eq (W q T:ℕ) (h:1048575*25344≤W) (r:q*25344≤T+1):
  (linearDimension 1048575 W 4352 q T 25344 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*100844161-q*1384167431936) -
    (((T:ℤ)+1)*1451403152401843712-q*24735369824026630067648):=by
 have ss:=dimension_eq_moments 1048575 W 4352 q T 25344 1 (by decide) (by decide) h r
 dsimp only at ss;rw[g2_src_moments] at ss;dsimp only at ss;zify at ss;linear_combination ss
theorem gate2_cof_linear_eq (W WF q T H:ℕ) (hW:WF≤W) (hT:H≤T)
  (h:1048575*25339≤W-WF) (r:q*25339≤T-H+1):
  (linearDimension 1048575 (W-WF) 4351 q (T-H) 25339 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*100801410-q*1383304347130) -
    (((T:ℤ)-H+1)*1450498143390073480-q*24715056616077958704550):=by
 have cs:=dimension_eq_moments 1048575 (W-WF) 4351 q (T-H) 25339 2 (by decide) (by decide) h r
 dsimp only at cs;rw[g2_cof_moments] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1676,9741243078,300,103,428622,17312217827,(if q=1 then 27051363753 else 45447754261),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 8514 42752 45662103512 441803400 q (342776936*q)
   (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl | rfl<;>decide +kernel
theorem local_8514_4352:rankKerD 8514 4352=248633975459∧localMoment 8514 4352=1805826076138242:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8513_4351:rankKerD 8513 4351=248524434335∧localMoment 8513 4351=1804770067675072:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8514_4351:rankKerD 8514 4351=248589063901∧localMoment 8514 4351=1805400867815294:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8512_4351:rankKerD 8512 4351=248459813472∧localMoment 8512 4351=1804139415712128:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_10592_4352:rankKerD 10592 4352=401764059440∧localMoment 10592 4352=3463152673784736:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_10590_4351:rankKerD 10590 4351=401523066895∧localMoment 10590 4351=3460394247716450:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8888_4352:rankKerD 8888 4352=273420612092∧localMoment 8888 4352=2052345881017304:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8886_4351:rankKerD 8886 4351=273235059187∧localMoment 8886 4351=2050489309823306:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_10510_4352:rankKerD 10510 4352=395009007721∧localMoment 10510 4352=3383687597706830:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_10507_4351:rankKerD 10507 4351=394688832702∧localMoment 10507 4351=3380016658591368:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B64PlainThin69
