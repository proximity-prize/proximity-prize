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
  affineMoments 1048575 4352 25359 4353 =
   ![9476481,27494430208,0,28829958408138496,94108191733766085568,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_src_full:
  affineMoments 1048575 4352 25359 25359 =
   ![100905096,1385712225592,0,1453022984277104584,24776434992943638782224,0,0,0]:=by
 apply extendPairReceipt 1048575 4352 25359 4353 10503 0 4352 0 4353 0 0 (by decide) _ _ g2_src_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_src_moments:
  moments 1048575 4352 25359 =
   (100905096,1385712225592,1453022984277104584,24776434992943638782224):=by
 rw[moments_eq_affineMoments,g2_src_full];rfl
private theorem g2_cof_early:
  affineMoments 1048575 4351 25354 4352 =
   ![9472128,27475485952,0,28810093944375424,94021741587469196224,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem g2_cof_full:
  affineMoments 1048575 4351 25354 25354 =
   ![100862331,1384848481260,0,1452117283702919823,24756096157148594354596,0,0,0]:=by
 apply extendPairReceipt 1048575 4351 25354 4352 10501 0 4351 0 4352 0 0 (by decide) _ _ g2_cof_early
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem g2_cof_moments:
  moments 1048575 4351 25354 =
   (100862331,1384848481260,1452117283702919823,24756096157148594354596):=by
 rw[moments_eq_affineMoments,g2_cof_full];rfl
theorem gate2_src_linear_eq (W q T:ℕ) (h:1048575*25358≤W) (r:q*25358≤T+1):
  (linearDimension 1048575 W 4352 q T 25358 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*100905096-q*1385712225592) -
    (((T:ℤ)+1)*1453022984277104584-q*24776434992943638782224):=by
 have ss:=dimension_eq_moments 1048575 W 4352 q T 25358 1 (by decide) (by decide) h r
 dsimp only at ss;rw[g2_src_moments] at ss;dsimp only at ss;zify at ss;linear_combination ss
theorem gate2_cof_linear_eq (W WF q T H:ℕ) (hW:WF≤W) (hT:H≤T)
  (h:1048575*25353≤W-WF) (r:q*25353≤T-H+1):
  (linearDimension 1048575 (W-WF) 4351 q (T-H) 25353 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*100862331-q*1384848481260) -
    (((T:ℤ)-H+1)*1452117283702919823-q*24756096157148594354596):=by
 have cs:=dimension_eq_moments 1048575 (W-WF) 4351 q (T-H) 25353 2 (by decide) (by decide) h r
 dsimp only at cs;rw[g2_cof_moments] at cs;dsimp only at cs;zify [hW,hT] at cs;linear_combination cs
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1603,9735091433,300,106,428699,16545138092,(if q=1 then 26278132373 else 44284831314),0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
  Binary6407NativeCaps.allowance 8514 42766 45633264672 422282000 q (358672789*q)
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
