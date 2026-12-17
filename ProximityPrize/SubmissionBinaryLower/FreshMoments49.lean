import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleLabels6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6449Fresh
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402LocalMoments
open B6407NativeLabelAssembly B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407MixedGradedShear B6407Table4Common B6407IntFarkas
open B6407TotalDegree (seeds_exact feeRows diagonalTop)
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
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 11898
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem sourcePrefix2301:affineMoments 1048575 1924 17087 1925 = ![1853775,2377775400,0,2493274651167300,3598418640297205725,0,0,0]:=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem sourcePrefix15449:affineMoments 1048575 1924 17087 17087 = ![31033044,279741320670,0,293329726069493694,3354290126606694905595,0,0,0]:=by
  apply extendPairReceipt 1048575 1924 17087 1925 7581 0 1924 0 1925 0 0 (by decide) _ _ sourcePrefix2301
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem sourcePrefix15450:affineMoments 1048575 1924 17087 17088 = ![31034968,279774196058,0,293364198377615868,3354879154935578492733,0,0,0]:=by
  rw [show (17088:ℕ)=17087+1 by decide,momentsNext,sourcePrefix15449]
  decide +kernel
theorem source_moments:affineMoments 1048575 1924 17087 19012 = ![32885856,312588280608,1187961294,327772224710559456,3965292445254870580608,22483344368284999719,21441810154128,1143115523550]:=by
  apply extendPairReceipt 1048575 1924 17087 17088 962 1 1924 2 1922 2 (-2) (by decide) _ _ sourcePrefix15450
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofactorPrefix2300:affineMoments 1048575 1923 17083 1924 = ![1851850,2374071700,0,2489391045791650,3590946583554455125,0,0,0]:=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofactorPrefix15446:affineMoments 1048575 1923 17083 17084 = ![31012110,279498606400,0,293075221988542330,3350782837407905107585,0,0,0]:=by
  apply extendPairReceipt 1048575 1923 17083 1924 7580 0 1923 0 1924 0 0 (by decide) _ _ cofactorPrefix2300
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel
private theorem cofactorPrefix17744:affineMoments 1048575 1923 17083 19006 = ![32861074,312270568818,1186110406,327439080110624832,3960263343421983798538,22442717714543309287,21403065517548,1140741451850]:=by
  apply extendPairReceipt 1048575 1923 17083 17084 961 1 1922 2 1922 2 (-2) (by decide) _ _ cofactorPrefix15446
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · intro j hj;constructor <;> simp only [diagonalWidth,diagonalTop,cut] <;> (try split_ifs) <;> omega
  · decide +kernel
theorem cofactor_moments:affineMoments 1048575 1923 17083 19007 = ![32861074,312270568818,1186110406,327439080110624832,3960263343421983798538,22442717714543309287,21403065517548,1140741451850]:=by
  rw [show (19007:ℕ)=19006+1 by decide,momentsNext,cofactorPrefix17744]
  decide +kernel
def priceWitness (q:ℕ):CapWitness:=
  ⟨true,1549,17212752528,100,85,430161,15829021324,17212855124*q,0,0⟩
theorem priced (q:ℕ) (hq:q=1∨q=2):
    Binary6407NativeCaps.allowance 5949 24787 26894908141 332814768 q (356196018*q)
      (5639098762556984586*q) (priceWitness q)=true:=by
  rcases hq with rfl | rfl <;> decide +kernel
theorem local_5242_2300:rankKerD 5949 1924=58291040675∧localMoment 5949 1924=270702513051775:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5242_2299:rankKerD 5949 1923=58265240075∧localMoment 5949 1923=270560957300375:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5243_2300:rankKerD 5950 1924=58312090375∧localMoment 5950 1924=270838756224575:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5241_2299:rankKerD 5948 1923=58244204198∧localMoment 5948 1923=270424830694205:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6211_2300:rankKerD 6663 1924=74300254784∧localMoment 6663 1924=380103949678747:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6209_2299:rankKerD 6661 1923=74219260815∧localMoment 6661 1923=379564065874967:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6418_2300:rankKerD 8358 1924=120163546139∧localMoment 8358 1924=749675419172407:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6415_2299:rankKerD 8355 1923=120017014124∧localMoment 8355 1923=748479053175211:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5504_2300:rankKerD 6485 1924=70125549495∧localMoment 6485 1924=350492567735295:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5502_2299:rankKerD 6483 1923=70047923108∧localMoment 6483 1923=349986074502955:=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B6449Fresh
