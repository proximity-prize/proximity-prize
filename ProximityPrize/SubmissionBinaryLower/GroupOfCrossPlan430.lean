import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleLabels6407

-- Source unit CrossDirectMoments6430.lean
section UnitOfCrossDirectMoments6430
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430CrossDirectShear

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
set_option maxRecDepth 14636

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2415 : affineMoments 1048575 2414 21473 2415 = ![2917320, 4694940320, 0, 4922994698573840, 8914312650442580780, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix21473 : affineMoments 1048575 2414 21473 21473 = ![48932861, 554281559018, 0, 581205727870572706, 8352166044509333866673, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2414 21473 2415 9529 0 2414 0 2415 0 0 (by decide) _ _ sourcePrefix2415
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix21474 : affineMoments 1048575 2414 21473 21474 = ![48935275, 554333394840, 0, 581260081614713865, 8353333182457276973880, 0, 0, 0] := by
  rw [show (21474 : ℕ) = 21473 + 1 by decide, momentsNext, sourcePrefix21473]
  decide +kernel

theorem source_moments : affineMoments 1048575 2414 21473 23888 = ![51848973, 619245244098, 2346012104, 649325019261309498, 9870684310385120200653, 55792721842495199364, 53208140657232, 2832222748040] := by
  apply extendPairReceipt 1048575 2414 21473 21474 1207 1 2414 2 2412 2 (-2) (by decide) _ _ sourcePrefix21474
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2414 : affineMoments 1048575 2413 21469 2414 = ![2914905, 4689110510, 0, 4916881708467995, 8899555892327070950, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix21470 : affineMoments 1048575 2413 21469 21470 = ![48906561, 553898475398, 0, 580804036018465163, 8345210521054734910790, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2413 21469 2414 9528 0 2413 0 2414 0 0 (by decide) _ _ cofactorPrefix2414
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix23882 : affineMoments 1048575 2413 21469 23882 = ![51817845, 618743930000, 2343098406, 648799353894471785, 9860714372869857423395, 55712372335136344887, 53131513315944, 2827533637530] := by
  apply extendPairReceipt 1048575 2413 21469 21470 1206 1 2412 2 2412 2 (-2) (by decide) _ _ cofactorPrefix21470
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2413 21469 23883 = ![51817845, 618743930000, 2343098406, 648799353894471785, 9860714372869857423395, 55712372335136344887, 53131513315944, 2827533637530] := by
  rw [show (23883 : ℕ) = 23882 + 1 by decide, momentsNext, cofactorPrefix23882]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 687, 21062116967, 100, 173, 430474, 7010981344, 21062242507 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 7318 31129 32909631677 147606534 q (804180974 * q)
      (5639097693209152716 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_7318_2414 : rankKerD 7318 2414 = 110334967674 ∧ localMoment 7318 2414 = 632266288299057 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7318_2413 : rankKerD 7318 2413 = 110296160393 ∧ localMoment 7318 2413 = 632002661154565 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7319_2414 : rankKerD 7319 2414 = 110367396220 ∧ localMoment 7319 2414 = 632524934588380 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7317_2413 : rankKerD 7317 2413 = 110263748898 ∧ localMoment 7317 2413 = 631744192636512 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8428_2414 : rankKerD 8428 2414 = 149302879089 ∧ localMoment 8428 2414 = 965066587989637 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8426_2413 : rankKerD 8426 2413 = 149173738075 ∧ localMoment 8426 2413 = 963979547304317 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_9532_2414 : rankKerD 9532 2414 = 193961809257 ∧ localMoment 9532 2414 = 1395522675940773 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_9529_2413 : rankKerD 9529 2413 = 193761757520 ∧ localMoment 9529 2413 = 1393627608278980 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6430CrossDirectShear


namespace ProximityPrize.SubmissionBinaryLower.B6438LowerCrossShear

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
set_option maxRecDepth 10094

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2683 : affineMoments 1048575 2682 14793 2683 = ![3600586, 6437847768, 0, 6750563004406716, 13580445124115210913, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix14793 : affineMoments 1048575 2682 14793 14793 = ![36085661, 290276193608, 0, 304376312939218896, 3030370125446318762658, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2682 14793 2683 6055 0 2682 0 2683 0 0 (by decide) _ _ sourcePrefix2683
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix14794 : affineMoments 1048575 2682 14793 14794 = ![36088343, 290315868434, 0, 304417914966296625, 3030985544232879607755, 0, 0, 0] := by
  rw [show (14794 : ℕ) = 14793 + 1 by decide, momentsNext, sourcePrefix14793]
  decide +kernel

theorem source_moments : affineMoments 1048575 2682 14793 17476 = ![39684905, 346736934362, 3217124262, 363579627741095922, 3960591969959112638943, 54427208648627030667, 51905886674268, 4314967466502] := by
  apply extendPairReceipt 1048575 2682 14793 14794 1341 1 2682 2 2680 2 (-2) (by decide) _ _ sourcePrefix14794
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2682 : affineMoments 1048575 2681 14789 2682 = ![3597903, 6430651962, 0, 6743017665728169, 13560208525779347859, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix14790 : affineMoments 1048575 2681 14789 14790 = ![36065505, 290051392260, 0, 304140591908998425, 3027400082492825040435, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2681 14789 2682 6054 0 2681 0 2682 0 0 (by decide) _ _ cofactorPrefix2682
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix17470 : affineMoments 1048575 2681 14789 17470 = ![39659385, 346414811280, 3213527700, 363241857584433405, 3955799899381858581225, 54351198815025621570, 51833397969840, 4308536814540] := by
  apply extendPairReceipt 1048575 2681 14789 14790 1340 1 2680 2 2680 2 (-2) (by decide) _ _ cofactorPrefix14790
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2681 14789 17471 = ![39659385, 346414811280, 3213527700, 363241857584433405, 3955799899381858581225, 54351198815025621570, 51833397969840, 4308536814540] := by
  rw [show (17471 : ℕ) = 17470 + 1 by decide, momentsNext, cofactorPrefix17470]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 763, 17485046744, 100, 157, 430490, 7787142424, 17485150963 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 5047 25521 27320468165 163954534 q (724059962 * q)
      (5639096965384181897 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_5047_2682 : rankKerD 5047 2682 = 53399448760 ∧ localMoment 5047 2682 = 232077401759791 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5047_2681 : rankKerD 5047 2681 = 53383912337 ∧ localMoment 5047 2681 = 231988471003793 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5048_2682 : rankKerD 5048 2682 = 53422933377 ∧ localMoment 5048 2682 = 232214090836134 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5046_2681 : rankKerD 5046 2681 = 53360440497 ∧ localMoment 5046 2681 = 231851887018766 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6144_2682 : rankKerD 6144 2682 = 82387275549 ∧ localMoment 6144 2682 = 416941354710502 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6142_2681 : rankKerD 6142 2681 = 82303698917 ∧ localMoment 6142 2681 = 416378739340558 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6481_2682 : rankKerD 6481 2682 = 92588717803 ∧ localMoment 6481 2682 = 489004439449413 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6478_2681 : rankKerD 6478 2681 = 92467023725 ∧ localMoment 6478 2681 = 488144237733902 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6438LowerCrossShear


namespace ProximityPrize.SubmissionBinaryLower.B6440Quotient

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
set_option maxRecDepth 11280

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2683 : affineMoments 1048575 2682 16437 2683 = ![3600586, 6437847768, 0, 6750563004406716, 13580445124115210913, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix16437 : affineMoments 1048575 2682 16437 16437 = ![40495691, 359136607454, 0, 376581615475040418, 4158861338185835837400, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2682 16437 2683 6877 0 2682 0 2683 0 0 (by decide) _ _ sourcePrefix2683
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix16438 : affineMoments 1048575 2682 16437 16438 = ![40498373, 359180691488, 0, 376627840887396747, 4159621145288736817173, 0, 0, 0] := by
  rw [show (16438 : ℕ) = 16437 + 1 by decide, momentsNext, sourcePrefix16437]
  decide +kernel

theorem source_moments : affineMoments 1048575 2682 16437 19120 = ![44094935, 421514505344, 3217124262, 441989513320798644, 5293944026869246641429, 59973071792682843267, 57194838960996, 4314967466502] := by
  apply extendPairReceipt 1048575 2682 16437 16438 1341 1 2682 2 2680 2 (-2) (by decide) _ _ sourcePrefix16438
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2682 : affineMoments 1048575 2681 16433 2682 = ![3597903, 6430651962, 0, 6743017665728169, 13560208525779347859, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix16434 : affineMoments 1048575 2681 16433 16434 = ![40473891, 358872910710, 0, 376305109709367633, 4155037580165139648411, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2681 16433 2682 6876 0 2681 0 2682 0 0 (by decide) _ _ cofactorPrefix2682
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix19114 : affineMoments 1048575 2681 16433 19114 = ![44067771, 421144668450, 3213527700, 441601711658126613, 5287947501988518798321, 59890861999422831570, 57116437508640, 4308536814540] := by
  apply extendPairReceipt 1048575 2681 16433 16434 1340 1 2680 2 2680 2 (-2) (by decide) _ _ cofactorPrefix16434
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2681 16433 19115 = ![44067771, 421144668450, 3213527700, 441601711658126613, 5287947501988518798321, 59890861999422831570, 57116437508640, 4308536814540] := by
  rw [show (19115 : ℕ) = 19114 + 1 by decide, momentsNext, cofactorPrefix19114]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 763, 18626568520, 100, 157, 430490, 7787142424, 18626679543 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 5640 27165 29104086077 163954534 q (724049962 * q)
      (5639097767153597281 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_5640_2682 : rankKerD 5640 2682 = 68267534361 ∧ localMoment 5640 2682 = 323012538013990 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5640_2681 : rankKerD 5640 2681 = 68247250380 ∧ localMoment 5640 2681 = 322889707064510 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5641_2682 : rankKerD 5641 2682 = 68294200423 ∧ localMoment 5641 2682 = 323183230374493 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5639_2681 : rankKerD 5639 2681 = 68220598281 ∧ localMoment 5639 2681 = 322719138831809 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6729_2682 : rankKerD 6729 2682 = 100485187719 ∧ localMoment 6729 2682 = 547057449427357 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6727_2681 : rankKerD 6727 2681 = 100389374057 ∧ localMoment 6727 2681 = 546365565946753 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7323_2682 : rankKerD 7323 2682 = 120740153802 ∧ localMoment 7323 2682 = 704469130417459 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7320_2681 : rankKerD 7320 2681 = 120595547220 ∧ localMoment 7320 2681 = 703341643936510 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6440Quotient


namespace ProximityPrize.SubmissionBinaryLower.B6439Fourth3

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
set_option maxRecDepth 15126

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2615 : affineMoments 1048575 2614 21767 2615 = ![3420420, 5960651920, 0, 6250187606688040, 12255055349813574430, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix21767 : affineMoments 1048575 2614 21767 21767 = ![53493324, 616374392920, 0, 646314710642993344, 9419866563227896447510, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2614 21767 2615 9576 0 2614 0 2615 0 0 (by decide) _ _ sourcePrefix2615
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix21768 : affineMoments 1048575 2614 21767 21768 = ![53495938, 616431291858, 0, 646374373443491503, 9421165243406339874463, 0, 0, 0] := by
  rw [show (21768 : ℕ) = 21767 + 1 by decide, momentsNext, sourcePrefix21767]
  decide +kernel

theorem source_moments : affineMoments 1048575 2614 21767 24382 = ![56912436, 693776820228, 2978616404, 727476954900246636, 11258592994917297941388, 72067860941769086914, 68729339132608, 3893795866740] := by
  apply extendPairReceipt 1048575 2614 21767 21768 1307 1 2614 2 2612 2 (-2) (by decide) _ _ sourcePrefix21768
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2614 : affineMoments 1048575 2613 21763 2614 = ![3417805, 5953816310, 0, 6243019960350095, 12236319122286186200, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix21764 : affineMoments 1048575 2613 21763 21764 = ![53466330, 615970268060, 0, 645890955478218170, 9412373728285407629225, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2613 21763 2614 9575 0 2613 0 2614 0 0 (by decide) _ _ cofactorPrefix2614
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix24376 : affineMoments 1048575 2613 21763 24376 = ![56880214, 693241825458, 2975199906, 726915972829840092, 11247692340670835879648, 71971159762080361937, 68637117604708, 3887842050430] := by
  apply extendPairReceipt 1048575 2613 21763 21764 1306 1 2612 2 2612 2 (-2) (by decide) _ _ cofactorPrefix21764
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2613 21763 24377 = ![56880214, 693241825458, 2975199906, 726915972829840092, 11247692340670835879648, 71971159762080361937, 68637117604708, 3887842050430] := by
  rw [show (24377 : ℕ) = 24376 + 1 by decide, momentsNext, cofactorPrefix24376]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 744, 22107337524, 100, 161, 430486, 7593102154, 22107469294 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 7563 32223 34542915953 159806534 q (742518174 * q)
      (5639095161707089095 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_7563_2614 : rankKerD 7563 2614 = 126694526854 ∧ localMoment 7563 2614 = 755984240541542 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7563_2613 : rankKerD 7563 2613 = 126653674813 ∧ localMoment 7563 2613 = 755692850082240 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7564_2614 : rankKerD 7564 2614 = 126730661205 ∧ localMoment 7564 2614 = 756283376915175 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7562_2613 : rankKerD 7562 2613 = 126617558203 ∧ localMoment 7562 2613 = 755393907187887 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8602_2614 : rankKerD 8602 2614 = 167057808732 ∧ localMoment 8602 2614 = 1111392567562083 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8600_2613 : rankKerD 8600 2613 = 166919786464 ∧ localMoment 8600 2613 = 1110191873857451 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_9753_2614 : rankKerD 9753 2614 = 218362433239 ∧ localMoment 9753 2614 = 1618984832832212 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_9750_2613 : rankKerD 9750 2613 = 218146706089 ∧ localMoment 9750 2613 = 1616872213031751 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6439Fourth3


namespace ProximityPrize.SubmissionBinaryLower.B6439Fourth4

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
set_option maxRecDepth 12738

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2633 : affineMoments 1048575 2632 18507 2633 = ![3467661, 6084589168, 0, 6380145044541016, 12596001354185100838, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix18507 : affineMoments 1048575 2632 18507 18507 = ![45255966, 447766082834, 0, 469516262282402678, 5827835966036659283030, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2632 18507 2633 7937 0 2632 0 2633 0 0 (by decide) _ _ sourcePrefix2633
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix18508 : affineMoments 1048575 2632 18507 18508 = ![45258598, 447814793258, 0, 469567338811786082, 5828781239365957940858, 0, 0, 0] := by
  rw [show (18508 : ℕ) = 18507 + 1 by decide, momentsNext, sourcePrefix18507]
  decide +kernel

theorem source_moments : affineMoments 1048575 2632 18507 21140 = ![48722310, 514958272654, 3040561412, 539972306641786354, 7194967581822854982204, 63201602827082007442, 60273808577136, 4002138525252] := by
  apply extendPairReceipt 1048575 2632 18507 18508 1316 1 2632 2 2630 2 (-2) (by decide) _ _ sourcePrefix18508
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2632 : affineMoments 1048575 2631 18503 2632 = ![3465028, 6077659112, 0, 6372878364535844, 12576875452411488134, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix18504 : affineMoments 1048575 2631 18503 18504 = ![45232196, 447452210920, 0, 469187144092339748, 5822792268831938522246, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2631 18503 2632 7936 0 2631 0 2632 0 0 (by decide) _ _ cofactorPrefix2632
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix21134 : affineMoments 1048575 2631 18503 21134 = ![48693276, 514529671860, 3037097700, 539522886626765928, 7187329787685111348156, 63115274738685217370, 60191479609240, 3996060866140] := by
  apply extendPairReceipt 1048575 2631 18503 18504 1315 1 2630 2 2630 2 (-2) (by decide) _ _ cofactorPrefix18504
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2631 18503 21135 = ![48693276, 514529671860, 3037097700, 539522886626765928, 7187329787685111348156, 63115274738685217370, 60191479609240, 3996060866140] := by
  rw [show (21135 : ℕ) = 21134 + 1 by decide, momentsNext, cofactorPrefix21134]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 749, 19871941264, 100, 160, 430487, 7644165383, 19872059710 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 6369 29035 31050127507 160904534 q (737580912 * q)
      (5639098192457718970 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_6369_2632 : rankKerD 6369 2632 = 87771986449 ∧ localMoment 6369 2632 = 455429851191602 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6369_2631 : rankKerD 6369 2631 = 87744716731 ∧ localMoment 6369 2631 = 455254563637874 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6370_2632 : rankKerD 6370 2632 = 87802059471 ∧ localMoment 6370 2632 = 455643458497080 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6368_2631 : rankKerD 6368 2631 = 87714659080 ∧ localMoment 6368 2631 = 455041104516182 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7444_2632 : rankKerD 7444 2632 = 123139837974 ∧ localMoment 7444 2632 = 725953210631202 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7442_2631 : rankKerD 7442 2631 = 123029122117 ∧ localMoment 7442 2631 = 725092029859708 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8198_2632 : rankKerD 8198 2632 = 151577075777 ∧ localMoment 8198 2632 = 968969397823084 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8195_2631 : rankKerD 8195 2631 = 151408939870 ∧ localMoment 8195 2631 = 967538274453410 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6439Fourth4


namespace ProximityPrize.SubmissionBinaryLower.B6440Product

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
set_option maxRecDepth 14454

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2411 : affineMoments 1048575 2410 20799 2411 = ![2907666, 4671650040, 0, 4898573104867980, 8855395530325090845, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix20799 : affineMoments 1048575 2410 20799 20799 = ![47231940, 519032692270, 0, 544244649561518830, 7577267463845151144775, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2410 20799 2411 9194 0 2410 0 2411 0 0 (by decide) _ _ sourcePrefix2411
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix20800 : affineMoments 1048575 2410 20799 20800 = ![47234350, 519082817860, 0, 544297209999150235, 7578360668387446737370, 0, 0, 0] := by
  rw [show (20800 : ℕ) = 20799 + 1 by decide, momentsNext, sourcePrefix20799]
  decide +kernel

theorem source_moments : affineMoments 1048575 2410 20799 23210 = ![50138400, 581818525600, 2334371790, 610080300076780000, 9000444363101984884000, 53861204189916664395, 51366100096800, 2813501236590] := by
  apply extendPairReceipt 1048575 2410 20799 20800 1205 1 2410 2 2408 2 (-2) (by decide) _ _ sourcePrefix20800
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2410 : affineMoments 1048575 2409 20795 2410 = ![2905255, 4665839530, 0, 4892480352249985, 8840711996515722895, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix20796 : affineMoments 1048575 2409 20795 20796 = ![47206322, 518668973994, 0, 543863263723276552, 7570849383790639850794, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2409 20795 2410 9193 0 2409 0 2410 0 0 (by decide) _ _ cofactorPrefix2410
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix23204 : affineMoments 1048575 2409 20795 23204 = ![50107962, 581340045534, 2331467740, 609578577903298212, 8991182539672433420364, 53783197508243149870, 51291707050360, 2808835397060] := by
  apply extendPairReceipt 1048575 2409 20795 20796 1204 1 2408 2 2408 2 (-2) (by decide) _ _ cofactorPrefix20796
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2409 20795 23205 = ![50107962, 581340045534, 2331467740, 609578577903298212, 8991182539672433420364, 53783197508243149870, 51291707050360, 2808835397060] := by
  rw [show (23205 : ℕ) = 23204 + 1 by decide, momentsNext, cofactorPrefix23204]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 686, 20879580857, 100, 173, 430474, 7000768698, 20879705309 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 7227 30439 32624418927 147362534 q (805357810 * q)
      (5639097148882764122 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_7227_2410 : rankKerD 7227 2410 = 107253342218 ∧ localMoment 7227 2410 = 608008131738007 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7227_2409 : rankKerD 7227 2409 = 107215619687 ∧ localMoment 7227 2409 = 607754142438113 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7228_2410 : rankKerD 7228 2410 = 107285283151 ∧ localMoment 7228 2410 = 608259968043938 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7226_2409 : rankKerD 7226 2409 = 107183695619 ∧ localMoment 7226 2409 = 607502480261930 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8189_2410 : rankKerD 8189 2410 = 140208983625 ∧ localMoment 8189 2410 = 883915548489285 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8187_2409 : rankKerD 8187 2409 = 140085633287 ∧ localMoment 8187 2409 = 882900927816993 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_9460_2410 : rankKerD 9460 2410 = 190591512595 ∧ localMoment 9460 2410 = 1361902877560610 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_9457_2409 : rankKerD 9457 2409 = 190393867062 ∧ localMoment 9457 2409 = 1360042752542103 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6440Product


namespace ProximityPrize.SubmissionBinaryLower.B6443XX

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
set_option maxRecDepth 11408

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2223 : affineMoments 1048575 2222 16471 2223 = ![2471976, 3661820448, 0, 3839691545351376, 6399805883214405948, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix16471 : affineMoments 1048575 2222 16471 16471 = ![34138156, 299629775380, 0, 314184254714962060, 3468757696823993328040, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2222 16471 2223 7124 0 2222 0 2223 0 0 (by decide) _ _ sourcePrefix2223
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix16472 : affineMoments 1048575 2222 16471 16472 = ![34140378, 299666373942, 0, 314222631049643679, 3469389793432534274589, 0, 0, 0] := by
  rw [show (16472 : ℕ) = 16471 + 1 by decide, momentsNext, sourcePrefix16471]
  decide +kernel

theorem source_moments : affineMoments 1048575 2222 16471 18694 = ![36609020, 342157051116, 1829674792, 358777289210488676, 4236982012254804467028, 33732444254992246852, 32169799302784, 2033225803752] := by
  apply extendPairReceipt 1048575 2222 16471 16472 1111 1 2222 2 2220 2 (-2) (by decide) _ _ sourcePrefix16472
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2222 : affineMoments 1048575 2221 16467 2222 = ![2469753, 3656880942, 0, 3834512105317179, 6388297167458420214, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix16468 : affineMoments 1048575 2221 16467 16468 = ![34117242, 299386845464, 0, 313929524517346886, 3465304420157315710659, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2221 16467 2222 7123 0 2221 0 2222 0 0 (by decide) _ _ cofactorPrefix2222
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix18688 : affineMoments 1048575 2221 16467 18688 = ![36583662, 341828589754, 1827206150, 358432872884287756, 4231819367500945943704, 33678309785214926755, 32118172594860, 2029568922810] := by
  apply extendPairReceipt 1048575 2221 16467 16468 1110 1 2220 2 2220 2 (-2) (by decide) _ _ cofactorPrefix16468
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2221 16467 18689 = ![36583662, 341828589754, 1827206150, 358432872884287756, 4231819367500945943704, 33678309785214926755, 32118172594860, 2029568922810] := by
  rw [show (18689 : ℕ) = 18688 + 1 by decide, momentsNext, cofactorPrefix18688]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 1098, 17483536794, 100, 113, 430534, 11208378767, 17483641004 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 5704 25359 27318035719 236014190 q (503043102 * q)
      (5639090406852454434 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_5704_2222 : rankKerD 5704 2222 = 60064053059 ∧ localMoment 5704 2222 = 276001236159917 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5704_2221 : rankKerD 5704 2221 = 60041718496 ∧ localMoment 5704 2221 = 275875675414049 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5705_2222 : rankKerD 5705 2222 = 60086942031 ∧ localMoment 5705 2222 = 276145884797070 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5703_2221 : rankKerD 5703 2221 = 60018843155 ∧ localMoment 5703 2221 = 275731142547502 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6565_2222 : rankKerD 6565 2222 = 81417130301 ∧ localMoment 6565 2222 = 420263255961250 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6563_2221 : rankKerD 6563 2221 = 81332747325 ∧ localMoment 6563 2221 = 419689916479722 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7561_2222 : rankKerD 7561 2222 = 110228924783 ∧ localMoment 7561 2222 = 641487863458638 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7558_2221 : rankKerD 7558 2221 = 110092716865 ∧ localMoment 7558 2221 = 640436145245237 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem local_5989_2222 : rankKerD 5989 2222 = 66767299229 ∧ localMoment 5989 2222 = 319312572036322 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5987_2221 : rankKerD 5987 2221 = 66693986397 ∧ localMoment 5987 2221 = 318848900678058 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6443XX
end UnitOfCrossDirectMoments6430

-- Source unit CrossPlan430.lean
section UnitOfCrossPlan430
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430CrossDirectShear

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
set_option maxRecDepth 14636

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem charge_gap (wf : ℕ) (k : I → ℕ) (Az : Finset I) :
    (wf : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (k i) = G_val wf k Az := by
  classical
  have hsum : (∑ i ∈ Az, B6402ResidualGap.charge (k i)) =
      (((Az.filter fun i => k i = 1).card + 3 * (Az.filter fun i => k i = 2).card +
        5 * (Az.filter fun i => 3 ≤ k i).card : ℕ) : ℤ) -
      ((Az.filter fun i => k i = 0).card : ℤ) := by
    have term (i : I) : B6402ResidualGap.charge (k i) = (if k i = 1 then (1 : ℤ) else 0) +
        (if k i = 2 then 3 else 0) + (if 3 ≤ k i then 5 else 0) -
        (if k i = 0 then 1 else 0) := by
      unfold B6402ResidualGap.charge; split_ifs <;> omega
    simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  unfold G_val
  rw [hsum]
  ring

noncomputable def excTwo {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : Finset I :=
  Finset.univ.filter fun i : I => f.k i = 2 ∧ exceptional f i

private theorem excTwo_eq_exceptions {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) :
    (excTwo f).card = (B6407LabelAlphabet.exceptions f).card := rfl

private theorem excTwo_card_eq {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) :
    (excTwo f).card = exceptionalCount f := by
  classical
  let B := Finset.univ.filter (fun i : I => f.k i = 2)
  have eq := Finset.card_filter_add_card_filter_not (s := B) (exceptional f)
  have s : B.filter (fun i => ¬exceptional f i) = regular f := by unfold B regular; rw [Finset.filter_filter]
  have e : B.filter (exceptional f) = excTwo f := by unfold B excTwo; rw [Finset.filter_filter]
  rw [s, e] at eq
  have hec : exceptionalCount f = B.card - (regular f).card := rfl
  omega

private theorem tail_col_sum : (∑ i ∈ Finset.range 1, ((2414 : ℤ) + 3 * i + 1)) = 2415 := by
  decide +kernel

private theorem tail_spec_sum :
    (∑ i ∈ Finset.range 1, ((2414 : ℤ) + 3 * i + 1) * (2 * (i : ℤ) + 23887 + 5 * i + 1)) = 57689520 := by
  decide +kernel

private theorem tail_debt (n T H : ℕ) (ht : H ≤ T) :
    (Fintype.card (ExceptionalRows (Fin n) 2414 23887 T H (fun _ => 1)) : ℤ) -
      Fintype.card (ExceptionalColumns (Fin n) 2414 23887 T H (fun _ => 1) (fun _ => 2)) ≤
      n * (4830 * ((T : ℤ) + 1) + 57689520 * H) := by
  have single :
      (∑ i : Fin 1, (((testBox 2414 23887 T H i.val).card : ℤ) - (auxBox 2414 23887 T H 2 i.val).card)) ≤
        4830 * ((T : ℤ) + 1) + 57689520 * H := by
    have hsum : (∑ i ∈ Finset.range 1, ((2414 : ℤ) + 3 * i + 1) * (2 * ((T : ℤ) + i * H + 1) + (23887 + 5 * (i : ℤ) + 1) * H)) =
        4830 * ((T : ℤ) + 1) + 57689520 * H := by
      have hsplit : (∑ i ∈ Finset.range 1, ((2414 : ℤ) + 3 * i + 1) * (2 * ((T : ℤ) + i * H + 1) + (23887 + 5 * (i : ℤ) + 1) * H)) =
          (2 * ((T : ℤ) + 1)) * (∑ i ∈ Finset.range 1, ((2414 : ℤ) + 3 * i + 1)) +
          (H : ℤ) * (∑ i ∈ Finset.range 1, ((2414 : ℤ) + 3 * i + 1) * (2 * (i : ℤ) + 23887 + 5 * i + 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsplit, tail_col_sum, tail_spec_sum]; ring
    rw [← hsum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum; intro i _
    unfold testBox auxBox; rw [card_box, card_box]
    have h1 : H ≤ T + i.val * H := ht.trans (Nat.le_add_right ..)
    have h2 : 2 ≤ 23887 + 5 * i.val := by omega
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
    have nn : 0 ≤ ((2414 : ℤ) + 3 * (i : ℕ) + 1) * (2 * (H : ℤ)) := by positivity
    nlinarith only [nn]
  have hr : (Fintype.card (ExceptionalRows (Fin n) 2414 23887 T H (fun _ => 1)) : ℤ) =
      (n : ℤ) * (∑ i : Fin 1, ((testBox 2414 23887 T H i.val).card : ℤ)) := by
    simp only [ExceptionalRows, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  have hc : (Fintype.card (ExceptionalColumns (Fin n) 2414 23887 T H (fun _ => 1) (fun _ => 2)) : ℤ) =
      (n : ℤ) * (∑ i : Fin 1, ((auxBox 2414 23887 T H 2 i.val).card : ℤ)) := by
    simp only [ExceptionalColumns, Fintype.card_sigma, Fintype.card_coe, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_id]
  rw [hr, hc, ← mul_sub, ← Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)

noncomputable def weight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : ℕ :=
  2 * (7318 * A + 1110 * (regular f).card + 2214 * (three f).card + 1 * (excTwo f).card) - 1

noncomputable def primaryDepth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  7318 + (if i ∈ regular f then 1110 else 0) + (if i ∈ three f then 2214 else 0) + (if i ∈ excTwo f then 1 else 0)

noncomputable def missDepth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  (if i ∈ regular f then 1110 else 0) + (if i ∈ excTwo f then 1 else 0)

def affineWeight (n₀ n₁ n₃ E : ℤ) : ℤ :=
  (26305570631 : ℤ) - 2220 * (n₀ + n₁) + 2208 * n₃ - 2218 * E

def localCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 2414 : ℤ) * (T + 1) - q * (localMoment m 2414) -
    ((rankKerD (m - k) 2413 : ℤ) * ((T : ℤ) - H + 1) - q * (localMoment (m - k) 2413))

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 804082000 * q
  (W + 1) * ((T + 1) * 51848973 - q * 619245244098 - h * 2346012104) -
    (T + 1) * 649325019261309498 + q * 9870684310385120200653 + h * 55792721842495199364 -
    tau * ((T + 1) * 2346012104 - q * 53208140657232 - h * 2832222748040)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 804082000 * q
  (W - WF + 2) * ((T - H + 1) * 51817845 - q * 618743930000 - h * 2343098406) -
    (T - H + 1) * 648799353894471785 + q * 9860714372869857423395 + h * 55712372335136344887 -
    tau * ((T - H + 1) * 2343098406 - q * 53131513315944 - h * 2827533637530)

def groupedDebt (q H : ℕ) (n₀ n₁ n₃ nᵣ nₑ : ℤ) : ℤ :=
  let T : ℕ := 804082000 * q
  n₀ * localCost q T H 7318 0 +
  n₁ * localCost q T H 7318 1 +
  nₑ * localCost q T H 7319 2 +
  nᵣ * localCost q T H 8428 2 +
  n₃ * localCost q T H 9532 3 +
  nᵣ * (feeRows 8428 2414 1110 21473) * ((T : ℤ) + 2414 * H + 1) +
  nₑ * (4830 * ((T : ℤ) + 1) + 57689520 * H)

def rawMargin (q H h : ℕ) (t n₀ n₁ n₃ E tau : ℤ) : ℤ :=
  let W := affineWeight n₀ n₁ n₃ E
  sourcePart q h W tau - cofactorPart q H h W (t + 5242874) tau -
    2 * groupedDebt q H n₀ n₁ n₃ (2097152 - n₀ - n₁ - n₃ - E) E

def AffinePassH41 (q : ℕ) (t n₀ n₁ n₃ E tau : ℤ) : Prop :=
  1048575 * (21473 + 2414) + 2414 * tau ≤ affineWeight n₀ n₁ n₃ E ∧
  1048575 * (21473 + 2414 - 5) + 2413 * tau ≤ affineWeight n₀ n₁ n₃ E - (t + 5242874) ∧
  0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau ∧
  0 < rawMargin q (41*q) 0 t n₀ n₁ n₃ E tau ∧
  0 < rawMargin q (41*q) (36*q) t n₀ n₁ n₃ E tau

attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q : ℕ) (hq : q = 1 ∨ q = 2) (t n₀ n₁ n₃ E tau : ℤ)
    (hn0 : 0 ≤ n₀) (hn1 : 0 ≤ n₁) (hv : 0 ≤ n₃) (he : 0 ≤ E) (hz : 0 ≤ tau)
    (plane : t + 2 * (n₀ + n₁) ≤ 464599) (ec : E + 3*n₃ ≤ 176267)
    (middle38 : 1000*t+1360*(n₀+n₁) ≤ 305600000+1051*n₃) (upper : t ≤ 362126) (ht : tau ≤ t)
    (row : 283936 * 1000000 ≤ 1000000*t + 2501795*n₀ + 1250810*n₁ - 1061750*n₃ - 56231*tau) :
    AffinePassH41 q t n₀ n₁ n₃ E tau := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold affineWeight
    linarith only [hn0,hn1,hv,ec,middle38,upper,ht]
  · unfold affineWeight
    linarith only [hn0,hn1,hv,ec,middle38,upper,ht]
  all_goals
    rcases hq with rfl | rfl <;>
      norm_num [rawMargin, affineWeight, sourcePart, cofactorPart, groupedDebt,
        localCost, feeRows, B6402InterpolationPrice.regularCost,
        local_7318_2414.1, local_7318_2414.2,
        local_7318_2413.1, local_7318_2413.2,
        local_7319_2414.1, local_7319_2414.2,
        local_7317_2413.1, local_7317_2413.2,
        local_8428_2414.1, local_8428_2414.2,
        local_8426_2413.1, local_8426_2413.2,
        local_9532_2414.1, local_9532_2414.2,
        local_9529_2413.1, local_9529_2413.2] <;>
      linarith only [row,hn0,hn1,hv,he,hz]

theorem raw_margin_positive_H41 (q H h : ℕ) (hq : q = 1 ∨ q = 2)
    (hlo : 5 * q ≤ H) (hhi : H ≤ 41 * q) (hseed : h + 5 * q ≤ H)
    (t n₀ n₁ n₃ E tau : ℤ) (pass : AffinePassH41 q t n₀ n₁ n₃ E tau) :
    0 < rawMargin q H h t n₀ n₁ n₃ E tau := by
  obtain ⟨_, _, c0, c1, c2⟩ := pass
  have p0 : 0 < rawMargin q (5 * q) 0 t n₀ n₁ n₃ E tau := c0
  have p1 : 0 < rawMargin q (41 * q) 0 t n₀ n₁ n₃ E tau := c1
  have p2 : 0 < rawMargin q (41 * q) (36 * q) t n₀ n₁ n₃ E tau := c2
  have eq : 36 * (q : ℤ) * rawMargin q H h t n₀ n₁ n₃ E tau =
      (41 * (q : ℤ) - H) * rawMargin q (5 * q) 0 t n₀ n₁ n₃ E tau +
      ((H : ℤ) - 5 * q - h) * rawMargin q (41 * q) 0 t n₀ n₁ n₃ E tau +
      (h : ℤ) * rawMargin q (41 * q) (36 * q) t n₀ n₁ n₃ E tau := by
    unfold rawMargin sourcePart cofactorPart groupedDebt localCost; push_cast; ring
  have qp : 0 < q := by rcases hq with rfl | rfl <;> decide
  have a : 0 ≤ 41 * (q : ℤ) - H := by omega
  have b : 0 ≤ (H : ℤ) - 5 * q - h := by omega
  have c : 0 ≤ (h : ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 36 * (q : ℤ)) bad
  rcases (show 0 < 41 * (q : ℤ) - H ∨ 0 < (H : ℤ) - 5 * q - h ∨ 0 < (h : ℤ) by omega) with e | e | e
  · have ap := mul_pos e p0; have bp := mul_nonneg b p1.le; have cp := mul_nonneg c p2.le; omega
  · have ap := mul_nonneg a p0.le; have bp := mul_pos e p1; have cp := mul_nonneg c p2.le; omega
  · have ap := mul_nonneg a p0.le; have bp := mul_nonneg b p1.le; have cp := mul_pos e p2; omega

private theorem weight_affine (nr n₀ n₁ n₃ E : ℕ) (part : n₀ + n₁ + n₃ + nr + E = 2097152) :
    ((2 * (7318 * 1479222 + 1110 * nr + 2214 * n₃ + 1 * E) - 1 : ℕ) : ℤ) =
      affineWeight n₀ n₁ n₃ E := by
  have pos : 1 ≤ 2 * (7318 * 1479222 + 1110 * nr + 2214 * n₃ + 1 * E) := by omega
  zify [pos]; unfold affineWeight; omega

private theorem uniform_load {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (Az : Finset I) (many : A ≤ Az.card) (forced : three f ⊆ Az) :
    weight f < ∑ i : I, if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i := by
  classical
  have split (i : I) :
      (if i ∈ Az then 2 * primaryDepth f i else 2 * missDepth f i) =
        (if i ∈ Az then 2 * 7318 else 0) +
        (if i ∈ regular f then 2 * 1110 else 0) +
        (if i ∈ three f then 2 * 2214 else 0) +
        (if i ∈ excTwo f then 2 * 1 else 0) := by
    by_cases hA : i ∈ Az
    · by_cases hR : i ∈ regular f <;> by_cases hT : i ∈ three f <;> by_cases hE : i ∈ excTwo f <;>
        simp only [hA, hR, hT, hE, ite_true, ite_false, primaryDepth]
    · have nt : i ∉ three f := fun ht => hA (forced ht)
      by_cases hR : i ∈ regular f <;> by_cases hE : i ∈ excTwo f <;>
        simp only [hA, hR, nt, hE, ite_true, ite_false, missDepth]
  have hsum (S : Finset I) (c : ℕ) : (∑ i : I, if i ∈ S then c else 0) = S.card * c := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  simp only [split, Finset.sum_add_distrib, hsum]
  unfold weight; have hA : A = 1479222 := rfl; rw [hA] at many ⊢
  exact (fun a r t e (ha : 1479222 ≤ a) =>
    (by omega : 2 * (7318 * 1479222 + 1110 * r + 2214 * t + 1 * e) - 1 <
      a * (2 * 7318) + r * (2 * 1110) + t * (2 * 2214) + e * (2 * 1)))
    Az.card (regular f).card (three f).card (excTwo f).card many

private theorem order_at (k r t e l : ℕ) (hk : k ≤ 3)
    (eq : resultantOrder (7318 + r + t + e) k 2414 ≤ l + 2 * r) :
    (2 * 7318 : ℤ) + 2 * (t : ℤ) + 2 * (e : ℤ) + 2414 * (2 * (k : ℤ) - 1) ≤ (l : ℤ) := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem cleaned_weight_numeric (w wf nr nt ne : ℕ) (h1 : wf ≤ 5605000) (h2 : ne + 3 * nt ≤ 176267)
    (h3 : w + 2 * 1110 * nr ≤ 2 * (7318 * 1479222 + 1110 * nr + 2214 * nt + 1 * ne) - 1 + 2414 * (wf - 1048574)) :
    w ≤ 32909631677 := by
  have h4 := Nat.sub_le_sub_right h1 1048574
  have h5 := h3.trans (Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_left _ h4))
  norm_num at h5
  linarith only [h2,h5,Nat.zero_le ne]

private theorem cleaned_weight {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    (hi : f.WF ≤ 5605000) (charge : (excTwo f).card + 3 * (three f).card ≤ 176267)
    (wt : weightedSupportDegree Q wY + 2 * 1110 * (regular f).card ≤ weight f + 2414 * (f.WF - (wY - 1))) :
    weightedSupportDegree Q wY ≤ 32909631677 := by
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at wt
  unfold weight at wt
  have hA : A = 1479222 := rfl
  rw [hA] at wt
  exact cleaned_weight_numeric _ _ _ _ _ hi charge wt

private theorem cleaned_deficit {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} (kcap : ∀ i, f.k i ≤ 3) (forced : three f ⊆ Az) (hexc : (excTwo f).card ≤ 176267)
    (wt : weightedSupportDegree Q wY + 2 * 1110 * (regular f).card ≤ weight f + 2414 * (f.WF - (wY - 1)))
    (ordQ : ∀ i, resultantOrder (primaryDepth f i) (f.k i) 2414 ≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 2220 else 0))
    (gapHi : G_val f.WF f.k Az < 61001) :
    (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (7318 : ℤ) * ((Az.card : ℤ) - (A : ℤ)) ≤ 147606534 := by
  classical
  have site (i : I) :
      (14636 : ℤ) + (if i ∈ three f then (4428 : ℤ) else 0) + (if i ∈ excTwo f then (2 : ℤ) else 0) + 2414 * (2 * (f.k i : ℤ) - 1) ≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have h := order_at (f.k i) (if i ∈ regular f then 1110 else 0) (if i ∈ three f then 2214 else 0)
      (if i ∈ excTwo f then 1 else 0)
      (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
      (by simpa only [primaryDepth, mul_ite, mul_zero] using ordQ i)
    push_cast at h; norm_num [mul_ite, mul_zero] at h ⊢; exact h
  have sumL := Finset.sum_le_sum (s := Az) (fun i _ => site i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr forced,
    Finset.sum_const, Finset.sum_const, Finset.sum_const, ← Finset.mul_sum] at sumL
  simp only [nsmul_eq_mul] at sumL
  have cg : G_val f.WF f.k Az = (f.WF : ℤ) - (wY - 1 : ℕ) - ∑ i ∈ Az, B6402ResidualGap.charge (f.k i) :=
    (charge_gap f.WF f.k Az).symm
  have chEq : (∑ i ∈ Az, B6402ResidualGap.charge (f.k i)) = ∑ i ∈ Az, (2 * (f.k i : ℤ) - 1) := by
    apply Finset.sum_congr rfl; intro i _; unfold B6402ResidualGap.charge; rw [min_eq_left (kcap i)]
  rw [chEq] at cg
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at cg
  have wI : (weightedSupportDegree Q wY : ℤ) + 2220 * ((regular f).card : ℤ) ≤
      2 * (7318 * 1479222 + 1110 * ((regular f).card : ℤ) + 2214 * ((three f).card : ℤ) + 1 * ((excTwo f).card : ℤ)) - 1 + 2414 * ((f.WF : ℤ) - 1048574) := by
    have h := Int.ofNat_le.mpr wt; have hwf := f.lower; rw [hw] at h hwf
    have hpos : 1 ≤ 2 * (7318 * 1479222 + 1110 * (regular f).card + 2214 * (three f).card + 1 * (excTwo f).card) :=
      (fun r t e => (by omega : 1 ≤ 2 * (7318 * 1479222 + 1110 * r + 2214 * t + 1 * e))) _ _ _
    have hW : (weight f : ℤ) = 2 * (7318 * 1479222 + 1110 * ((regular f).card : ℤ) + 2214 * ((three f).card : ℤ) + 1 * ((excTwo f).card : ℤ)) - 1 := by
      unfold weight; have hA : A = 1479222 := rfl; rw [hA]; zify [hpos]
    push_cast [Nat.cast_sub hwf] at h; linarith only [h, hW]
  have hG : (f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1)) ≤ 61000 := by omega
  have hEC : ((excTwo f).card : ℤ) ≤ 176267 := by exact_mod_cast hexc
  have hFitExc : (0 : ℤ) ≤ ((Az ∩ excTwo f).card : ℤ) := by positivity
  change _ - _ + 2 * (7318 : ℤ) * ((Az.card : ℤ) - (1479222 : ℕ)) ≤ (147606534 : ℕ)
  push_cast at sumL hG ⊢; linarith only [wI, sumL, hG, hEC, hFitExc]

private theorem local_cost_grouped {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    (∑ i : I, localCost q T H (primaryDepth f i) (f.k i)) =
      (count f.k 0 : ℤ) * localCost q T H 7318 0 +
      (count f.k 1 : ℤ) * localCost q T H 7318 1 +
      (exceptionalCount f : ℤ) * localCost q T H 7319 2 +
      ((regular f).card : ℤ) * localCost q T H 8428 2 +
      (count f.k 3 : ℤ) * localCost q T H 9532 3 := by
  classical
  let s0 := Finset.univ.filter fun i : I => f.k i = 0
  let s1 := Finset.univ.filter fun i : I => f.k i = 1
  let s2e := excTwo f
  let s2r := regular f
  let s3 := Finset.univ.filter fun i : I => f.k i = 3
  have hpart : ∀ i : I,
      localCost q T H (primaryDepth f i) (f.k i) =
      (if i ∈ s0 then localCost q T H 7318 0 else 0) +
      (if i ∈ s1 then localCost q T H 7318 1 else 0) +
      (if i ∈ s2e then localCost q T H 7319 2 else 0) +
      (if i ∈ s2r then localCost q T H 8428 2 else 0) +
      (if i ∈ s3 then localCost q T H 9532 3 else 0) := by
    intro i; have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    have notexc (h : f.k i ≠ 2) : i ∉ excTwo f := fun he => h (Finset.mem_filter.mp he).2.1
    have notthree (h : f.k i ≠ 3) : i ∉ three f := fun ht => h (Finset.mem_filter.mp ht).2
    interval_cases hki : f.k i
    · have nr := notreg (by decide); have ne := notexc (by decide); have nt := notthree (by decide)
      simp [s0, s1, s2e, s2r, s3, hki, nr, ne, nt, primaryDepth]
    · have nr := notreg (by decide); have ne := notexc (by decide); have nt := notthree (by decide)
      simp [s0, s1, s2e, s2r, s3, hki, nr, ne, nt, primaryDepth]
    · have nt := notthree (by decide)
      by_cases hex : exceptional f i
      · have nr : i ∉ regular f := fun hr => (Finset.mem_filter.mp hr).2.2 hex
        have he : i ∈ excTwo f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki, hex⟩
        simp [s0, s1, s2e, s2r, s3, hki, nr, he, nt, primaryDepth]
      · have hr : i ∈ regular f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki, hex⟩
        have he : i ∉ excTwo f := fun h => hex (Finset.mem_filter.mp h).2.2
        simp [s0, s1, s2e, s2r, s3, hki, hr, he, nt, primaryDepth]
    · have nr := notreg (by decide); have ne := notexc (by decide)
      have ht : i ∈ three f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki⟩
      simp [s0, s1, s2e, s2r, s3, hki, nr, ne, ht, primaryDepth]
  simp only [hpart, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  dsimp only [s0, s1, s2e, s2r, s3]
  rw [excTwo_card_eq]; rfl

private theorem sum_int_sub {α : Type*} (s : Finset α) (f g : α → ℕ) :
    (∑ i ∈ s, ((f i : ℤ) - (g i : ℤ))) = ((∑ i ∈ s, f i : ℕ) : ℤ) - ((∑ i ∈ s, g i : ℕ) : ℤ) := by
  rw [Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_sum]

private theorem enum_finset (S : Finset I) :
    ∃ r : Fin S.card → I, (∀ j, r j ∈ S) ∧ (∀ i ∈ S, ∃ j, r j = i) := by
  classical
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun r => (e r).val, fun r => (e r).property, ?_⟩
  intro i hi; exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩

private theorem regular_site {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i ∈ regular f) : f.k i = 2 ∧
    evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i) ≠ 0 ∧ primaryDepth f i = 8428 ∧ missDepth f i = 1110 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nt : i ∉ three f := fun ht => (by decide : (2 : ℕ) ≠ 3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
  have ne : i ∉ excTwo f := fun he => fibre.2 (Finset.mem_filter.mp he).2.2
  refine ⟨fibre.1, fibre.2, ?_, ?_⟩
  · simp [primaryDepth, h, nt, ne]
  · simp [missDepth, h, ne]

private theorem exc_site {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (h : i ∈ excTwo f) : f.k i = 2 ∧ exceptional f i ∧ missDepth f i = 1 := by
  have fibre := (Finset.mem_filter.mp h).2
  have nr : i ∉ regular f := fun hr => (Finset.mem_filter.mp hr).2.2 fibre.2
  exact ⟨fibre.1, fibre.2, by simp [missDepth, nr, h]⟩

private theorem exc_tail {u₀ u₁ : I → K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F ≤ H) (i : I) (hi : i ∈ excTwo f) :
    ∃ L : Fibre K, L ≠ 0 ∧ Bounds L 0 2 H ∧
      (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0 = (Polynomial.X : Fibre K) ^ (2 + 1) * L := by
  obtain ⟨k, ex, _⟩ := exc_site f i hi
  obtain ⟨L, n, b, e⟩ := exceptional_fibre f height i ex
  rw [k] at b e; exact ⟨L, n, b, e⟩

private theorem depth_le {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) :
    primaryDepth f i ≤ 10643 := by
  unfold primaryDepth; split_ifs <;> omega

private theorem partition_counts {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (kcap : ∀ i, f.k i ≤ 3) :
    count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exceptionalCount f = 2097152 ∧
    (three f).card = count f.k 3 := by
  classical
  have sumk := B6407GateOrdinary.sum_by_k (Finset.univ : Finset I) f.k kcap (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, BinaryLargeGap.index_card, mul_one] at sumk
  change 2097152 = count f.k 0 + count f.k 1 + count f.k 2 + count f.k 3 at sumk
  have regs : (regular f).card ≤ count f.k 2 := by
    unfold regular count; apply Finset.card_le_card; intro i hi'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi').2.1⟩
  have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
  refine ⟨?_, h3⟩
  have hec : exceptionalCount f = count f.k 2 - (regular f).card := rfl
  exact (fun a b c d r e (h1 : 2097152 = a + b + c + d) (h2 : r ≤ c) (h3 : e = c - r) =>
    (by omega : a + b + d + r + e = 2097152)) _ _ _ _ _ _ sumk regs hec

private theorem three_mem {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) {i : I} (hi : i ∈ three f) :
    f.k i = 3 := (Finset.mem_filter.mp hi).2

attribute [local irreducible] excTwo regular three count exceptionalCount

private theorem hT_aux {q H : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 41 * q) : H ≤ 804082000 * q := by
  rcases hq with rfl | rfl <;> omega

private theorem wf_le_weight_aux {wf r t e : ℕ} (h : wf ≤ 5605000) :
    wf ≤ 2 * (7318 * 1479222 + 1110 * r + 2214 * t + 1 * e) - 1 := by omega

private theorem sr_bound_aux {q H h : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 41 * q) (hseed : h + 5 * q ≤ H) :
    q * (21473 + 2414) + h * 2414 ≤ 804082000 * q + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem cr_bound_aux {q H h : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 41 * q) (hseed : h + 5 * q ≤ H) :
    q * (21473 + 2414 - 5) + h * 2413 ≤ 804082000 * q - H + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem nr_eq_aux {a b d r e : ℕ} (h : a + b + d + r + e = 2097152) :
    (r : ℤ) = 2097152 - (a : ℤ) - (b : ℤ) - (d : ℤ) - (e : ℤ) := by omega

private theorem r1_bound_aux {q pd : ℕ} (hq : q = 1 ∨ q = 2) (hd : pd ≤ 10643) :
    q * (2414 + 2 * pd) ≤ 804082000 * q + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem r2_bound_aux {q H pd k : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 41 * q) (hd : pd ≤ 10643) :
    q * (2413 + 2 * (pd - k)) ≤ 804082000 * q - H + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem upper_bound_aux {q H d : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 41 * q)
    (h1 : d ≤ 804082000 * q + 2414 * H) : d ≤ 804180974 * q := by
  rcases hq with rfl | rfl <;> omega

private theorem card_tests_congr {a b : ℕ} (h : a = b) (s v J T : ℕ) :
    Fintype.card (B6402RegularSystem.Tests a s v J T) =
    Fintype.card (B6402RegularSystem.Tests b s v J T) := by cases h; rfl

private theorem card_graded_congr {W₁ W₂ : ℕ} (h : W₁ = W₂) (w s q T J d h₀ : ℕ) :
    Fintype.card (GradedSlots w W₁ s q T J d h₀) =
    Fintype.card (GradedSlots w W₂ s q T J d h₀) := by cases h; rfl

theorem payment_of_affine_H41 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5605000) (n3 : (three f).card ≤ 58755)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 61001)
    (pass : AffinePassH41 q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (5639097693209152716 * q + 2097152 * (41 * q)) := by
  classical
  let H := mixed q f.F
  let h := seedDegree d
  let T := 804082000 * q
  have height : H ≤ 41 * q := window.height
  have hT : H ≤ T := hT_aux hq height
  have hseed : h + 5 * q ≤ H :=
    (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have hlo : 5 * q ≤ H := Nat.le_trans (Nat.le_add_left _ _) hseed
  have hexc : (excTwo f).card ≤ 176267 := by
    have hc := window.charge
    unfold B6407LabelAlphabet.charge at hc
    rw [excTwo_eq_exceptions]
    exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
  obtain ⟨part, h3⟩ := partition_counts f kcap
  have hW_eq : (weight f : ℤ) = affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) := by
    unfold weight; have hA : A = 1479222 := rfl
    rw [hA, h3, excTwo_card_eq]; exact weight_affine (regular f).card _ _ _ _ part
  have roomS : 1048575 * (21473 + 2414) + 2414 * d.natDegree ≤ weight f := by
    have := pass.1; rw [← hW_eq] at this; exact_mod_cast this
  have hWF_le : f.WF ≤ weight f := by
    unfold weight; have hA : A = 1479222 := rfl; rw [hA]
    exact wf_le_weight_aux hi
  have roomC : 1048575 * (21473 + 2414 - 5) + 2413 * d.natDegree ≤ weight f - f.WF := by
    have := pass.2.1; rw [← hW_eq] at this
    apply Int.ofNat_le.mp; push_cast [Nat.cast_sub hWF_le]; linarith only [this]
  have sr : q * (21473 + 2414) + h * 2414 ≤ T + 1 := sr_bound_aux hq height hseed
  have cr : q * (21473 + 2414 - 5) + h * 2413 ≤ T - H + 1 := cr_bound_aux hq height hseed
  have lowG : rectangleDimension 1048575 (weight f) 2414 q T 21473 d.natDegree h 1 ≤
      2 * (Fintype.card (GradedSlots wY (weight f) 2414 q T 21473 d.natDegree h) : ℤ) := by
    rw [gradedCount_card _ _ _ _ _ _ _ _ (by decide : 1 < wY)]
    exact (rectangle_bounds 1048575 (weight f) 2414 q T 21473 d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
  have highG : 2 * (Fintype.card (GradedSlots wY (weight f - f.WF) 2413 q (T - H) 21469 d.natDegree h) : ℤ) ≤
      rectangleDimension 1048575 (weight f - f.WF) 2413 q (T - H) 21469 d.natDegree h 2 := by
    rw [gradedCount_card _ _ _ _ _ _ _ _ (by decide : 1 < wY)]
    exact (rectangle_bounds 1048575 (weight f - f.WF) 2413 q (T - H) 21469 d.natDegree h (by decide)
      (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
  have se : rectangleDimension 1048575 (weight f) 2414 q T 21473 d.natDegree h 1 = sourcePart q h (weight f) d.natDegree := by
    rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide), source_moments]
    dsimp only [sourcePart, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  have ce : rectangleDimension 1048575 (weight f - f.WF) 2413 q (T - H) 21469 d.natDegree h 2 = cofactorPart q H h (weight f) f.WF d.natDegree := by
    rw [rectangle_moment_formula _ _ _ _ _ _ _ _ _ (by decide) (by decide), cofactor_moments,
      Nat.cast_sub hWF_le, Nat.cast_sub hT]
    dsimp only [cofactorPart, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  have pos := raw_margin_positive_H41 q H h hq hlo height hseed _ _ _ _ _ _ pass
  have hnr : ((regular f).card : ℤ) = 2097152 - (count f.k 0 : ℤ) - (count f.k 1 : ℤ) - (count f.k 3 : ℤ) - (exceptionalCount f : ℤ) :=
    nr_eq_aux part
  have local_eq (i : I) : localCost q T H (primaryDepth f i) (f.k i) =
      (Fintype.card (Seeds (primaryDepth f i) 2414 q T) : ℤ) -
        Fintype.card (Seeds (primaryDepth f i - f.k i) 2413 q (T - H)) := by
    have hd := depth_le f i
    have r1 : q * (2414 + 2 * primaryDepth f i) ≤ T + 1 := r1_bound_aux hq hd
    have r2 : q * (2413 + 2 * (primaryDepth f i - f.k i)) ≤ T - H + 1 := r2_bound_aux hq height hd
    have a := seeds_exact (primaryDepth f i) 2414 q T r1
    have b := seeds_exact (primaryDepth f i - f.k i) 2413 q (T - H) r2
    unfold localCost; zify [hT] at a b; linarith only [a, b]
  have budget : rectangleDimension 1048575 (weight f - f.WF) 2413 q (T - H) 21469 d.natDegree h 2 +
      2 * ((∑ i, localCost q T H (primaryDepth f i) (f.k i)) +
        ((regular f).card : ℤ) * (feeRows 8428 2414 1110 21473) * ((T : ℤ) + 2414 * H + 1) +
        (exceptionalCount f : ℤ) * (4830 * ((T : ℤ) + 1) + 57689520 * H)) <
      rectangleDimension 1048575 (weight f) 2414 q T 21473 d.natDegree h 1 := by
    rw [se, ce, local_cost_grouped f T H kcap]
    unfold rawMargin groupedDebt at pos; rw [← hW_eq, ← hnr] at pos
    have hwf_sub : ((f.WF : ℤ) - 5242874) + 5242874 = (f.WF : ℤ) := by ring
    rw [hwf_sub] at pos; dsimp only [T] at pos ⊢; linarith only [pos]
  simp only [local_eq] at budget; rw [sum_int_sub] at budget
  have rr : (Fintype.card (B6402RegularSystem.Tests 8428 2414 1110 21473 (T + 2414 * H)) : ℤ) =
      (feeRows 8428 2414 1110 21473 : ℤ) * ((T : ℤ) + 2414 * H + 1) := by
    rw [B6402RegularSystem.card_tests 8428 2414 1110 21473 _ (by decide) (by decide)]
    norm_num [B6402InterpolationPrice.regularCost, feeRows]
  have td := (tail_debt (excTwo f).card T H hT).trans_eq (by rw [excTwo_card_eq])
  have num_surp :
      (∑ i, Fintype.card (Seeds (primaryDepth f i) 2414 q T)) +
        (regular f).card * Fintype.card (B6402RegularSystem.Tests 8428 2414 1110 21473 (T + 2414 * H)) +
        Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2414 23887 T H (fun _ => 1)) +
        Fintype.card (GradedSlots wY (weight f - f.WF) 2413 q (T - H) 21469 d.natDegree h) <
      Fintype.card (GradedSlots wY (weight f) 2414 q T 21473 d.natDegree h) +
        (∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 2413 q (T - H))) +
        Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2414 23887 T H (fun _ => 1) (fun _ => 2)) := by
    apply Int.ofNat_lt.mp; push_cast; rw [rr]; push_cast at budget td ⊢; linarith only [lowG, highG, budget, td]
  obtain ⟨r, rmem, ronto⟩ := enum_finset (regular f)
  obtain ⟨e, emem, eonto⟩ := enum_finset (excTwo f)
  choose L Ln Lb Lf using fun i => exc_tail f le_rfl (e i) (emem i)
  have facts (j : Fin (regular f).card) := regular_site f (r j) (rmem j)
  have num_full :
      (∑ i, Fintype.card (Seeds (primaryDepth f i) 2414 q T)) +
        (∑ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2414 1110 21473 (T + 2414 * H))) +
        Fintype.card (ExceptionalRows (Fin (excTwo f).card) 2414 23887 T H (fun _ => 1)) +
        Fintype.card (GradedSlots wY (weight f - wdeg wY f.F) 2413 q (T - mixed q f.F) 21469 d.natDegree h) <
      Fintype.card (GradedSlots wY (weight f) 2414 q T 21473 d.natDegree h) +
        (∑ i, Fintype.card (Seeds (primaryDepth f i - f.k i) 2413 q (T - H))) +
        Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 2414 23887 T H (fun _ => 1) (fun _ => 2)) := by
    have tc : (∑ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2414 1110 21473 (T + 2414 * H))) =
        (regular f).card * Fintype.card (B6402RegularSystem.Tests 8428 2414 1110 21473 (T + 2414 * H)) := by
      have eq : ∀ j, Fintype.card (B6402RegularSystem.Tests (primaryDepth f (r j)) 2414 1110 21473 (T + 2414 * H)) =
          Fintype.card (B6402RegularSystem.Tests 8428 2414 1110 21473 (T + 2414 * H)) :=
        fun j => card_tests_congr (facts j).2.2.1 _ _ _ _
      simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Fintype.card_fin]
    have gc : Fintype.card (GradedSlots wY (weight f - wdeg wY f.F) 2413 q (T - mixed q f.F) 21469 d.natDegree h) =
        Fintype.card (GradedSlots wY (weight f - f.WF) 2413 q (T - H) 21469 d.natDegree h) :=
      card_graded_congr (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
    rw [tc, gc]; exact num_surp
  have cover (i : I) (hi' : i ∈ regular f) : ∃ j, r j = i ∧ (1110 : ℕ) = 1110 := by
    obtain ⟨j, hj⟩ := ronto i hi'; exact ⟨j, hj, rfl⟩
  have mark (i : I) (non : missDepth f i ≠ 0) :
      (∃ j, r j = i ∧ 1110 = missDepth f i) ∨ (∃ j, e j = i ∧ 1 = missDepth f i) := by
    by_cases hr : i ∈ regular f
    · obtain ⟨j, hj⟩ := ronto i hr; exact Or.inl ⟨j, hj, (regular_site f i hr).2.2.2.symm⟩
    by_cases he : i ∈ excTwo f
    · obtain ⟨j, hj⟩ := eonto i he; exact Or.inr ⟨j, hj, (exc_site f i he).2.2.symm⟩
    · simp [missDepth, hr, he] at non
  have cd := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
  obtain ⟨Q, E, proper, qcap, ec, sc, wt, ordQ, capQ⟩ := interpolate_cleared
    (J := 21473) (JB := 23887) (by decide : 1 < wY) (by decide) hT (Or.inr (by decide))
    BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1110 f.k (primaryDepth f) (missDepth f)
    (fun _ => 1110) (fun _ => 1) (fun _ => 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
    f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
    d red.1 red.2.1 cd (fun j => (facts j).1) (fun j => (facts j).2.1)
    L (fun _ => 2) (fun _ => by decide) Ln (fun _ => by decide) Lb Lf num_full
  have rcard : (regular f).card ≤ 2097152 := by
    have := Finset.card_le_univ (regular f); rw [BinaryLargeGap.index_card] at this; exact this
  rw [Fintype.card_fin] at ec
  have exc : E.card ≤ 2097152 * (41 * q) := ec.trans (Nat.mul_le_mul rcard height)
  have upper : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 804180974 * q := fun j a =>
    upper_bound_aux hq height (sc j a)
  have hcharge : (excTwo f).card + 3 * (three f).card ≤ 176267 := by
    rw [excTwo_eq_exceptions,h3]
    have he : count f.k 3 = (B6407LabelAlphabet.forced f).card := by unfold count B6407LabelAlphabet.forced; rfl
    rw [he]
    have ch := window.charge
    unfold B6407LabelAlphabet.charge at ch
    omega
  have qw : weightedSupportDegree Q wY ≤ 32909631677 := cleaned_weight hi hcharge wt
  have forced (z : K) (hz : z ∈ S) : three f ⊆ Az z := by
    obtain ⟨dz⟩ := native z hz; intro i hi'; rw [← dz.fitSet]; apply dz.forcedFits i; rw [dz.orders]; exact three_mem f hi'
  have roots : ∀ z ∈ S \ E, BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
    intro z hz; have hzS := (Finset.mem_sdiff.mp hz).1; obtain ⟨dz⟩ := native z hzS
    have pd : (P z).natDegree ≤ wY := dz.message ▸ dz.D.hPdeg
    have root : evalContact (evalZContact f.F z) (P z) = 0 := by
      rw [← dz.message, ← dz.contact]; unfold B6407Table4Common.KerD45Data.F; exact dz.D.hFvan
    have fit (i : I) : i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z := by
      rw [B6407HybridP64.eval_linePow, ← dz.fitSet, dz.fullFits, dz.message, dz.received]
    have many : A ≤ (Az z).card := dz.fitSet ▸ dz.D.hAz_card
    exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
      (uniform_load f (Az z) many (forced z hzS))
  have deficit (z : K) (hz : z ∈ S \ E) :
      (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (7318 : ℤ) * ((Az z).card - (A : ℤ)) ≤ 147606534 := by
    have hzS := (Finset.mem_sdiff.mp hz).1
    exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
  let cost := 5639097693209152716 * q
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q 7318 31129 (804180974 * q) 32909631677 147606534
      (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
  refine ⟨E, 1, fun _ => S \ E, fun _ => cost, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    by_cases zz : z ∈ E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  · rw [Fin.sum_univ_one, Nat.add_comm]; exact Nat.add_le_add_left exc cost


end ProximityPrize.SubmissionBinaryLower.B6430CrossDirectShear
end UnitOfCrossPlan430
