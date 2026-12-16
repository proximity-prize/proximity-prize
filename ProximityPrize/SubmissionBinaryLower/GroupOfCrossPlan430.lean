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
  ⟨true, 715, 21082585170, 100, 167, 430239, 7301021245, 21082710832 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 7318 31129 32941662621 153422112 q (772232979 * q)
      (5639094031198729384 * q) (priceWitness q) = true := by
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
set_option maxRecDepth 6880

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2699 : affineMoments 1048575 2698 10257 2699 = ![3643650, 6553711800, 0, 6872055073829100, 13907321455661641125, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix10259 : affineMoments 1048575 2698 10257 10257 = ![24038913, 138664029772, 0, 145399604233207084, 1013022710790458373514, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2698 10257 2699 3779 0 2698 0 2699 0 0 (by decide) _ _ sourcePrefix2699
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix10260 : affineMoments 1048575 2698 10257 10258 = ![24041611, 138691703158, 0, 145428621850293781, 1013320344488916624643, 0, 0, 0] := by
  rw [show (10258 : ℕ) = 10257 + 1 by decide, momentsNext, sourcePrefix10259]
  decide +kernel

theorem source_moments : affineMoments 1048575 2698 10257 12956 = ![27681213, 179298135622, 3275034750, 188007505224801334, 1489909194335064973339, 39857243073824377575, 38010871611900, 4418840181150] := by
  apply extendPairReceipt 1048575 2698 10257 10258 1349 1 2698 2 2696 2 (-2) (by decide) _ _ sourcePrefix10260
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2698 : affineMoments 1048575 2697 10253 2698 = ![3640951, 6546429898, 0, 6864419457080401, 13886720561673651223, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix10256 : affineMoments 1048575 2697 10253 10254 = ![24023261, 138532080192, 0, 145261245233661049, 1011760063458275510239, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2697 10253 2698 3778 0 2697 0 2698 0 0 (by decide) _ _ cofactorPrefix2698
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix12952 : affineMoments 1048575 2697 10253 12950 = ![27660165, 179092652052, 3271395148, 187792040332607157, 1487625818285654650233, 39797512677884694670, 37953908203696, 4412293751252] := by
  apply extendPairReceipt 1048575 2697 10253 10254 1348 1 2696 2 2696 2 (-2) (by decide) _ _ cofactorPrefix10256
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2697 10253 12951 = ![27660165, 179092652052, 3271395148, 187792040332607157, 1487625818285654650233, 39797512677884694670, 37953908203696, 4412293751252] := by
  rw [show (12951 : ℕ) = 12950 + 1 by decide, momentsNext, cofactorPrefix12952]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 798, 14438136546, 100, 151, 430255, 8149145476, 14438222604 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 3440 21049 22559748879 171427712 q (691918563 * q)
      (5639094587916760230 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_3440_2698 : rankKerD 3440 2698 = 22690595949 ∧ localMoment 3440 2698 = 75451609174506 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3440_2697 : rankKerD 3440 2697 = 22684401776 ∧ localMoment 3440 2697 = 75421191929650 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3441_2698 : rankKerD 3441 2698 = 22705526075 ∧ localMoment 3441 2698 = 75515497320337 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3439_2697 : rankKerD 3439 2697 = 22669481229 ∧ localMoment 3439 2697 = 75357364578197 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4546_2698 : rankKerD 4546 2698 = 42501233110 ∧ localMoment 4546 2698 = 171235436302082 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4544_2697 : rankKerD 4544 2697 = 42447419864 ∧ localMoment 4544 2697 = 170946625778162 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3994_2698 : rankKerD 3994 2698 = 31788603610 ∧ localMoment 3994 2698 = 116839346428130 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_3991_2697 : rankKerD 3991 2697 = 31726073193 ∧ localMoment 3991 2697 = 116535590391853 :=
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

private theorem sourcePrefix2683 : affineMoments 1048575 2682 16431 2683 = ![3600586, 6437847768, 0, 6750563004406716, 13580445124115210913, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix16437 : affineMoments 1048575 2682 16431 16431 = ![40479596, 358872110270, 0, 376304270361906990, 4154303587194085973835, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2682 16431 2683 6874 0 2682 0 2683 0 0 (by decide) _ _ sourcePrefix2683
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix16438 : affineMoments 1048575 2682 16431 16432 = ![40482278, 358916178212, 0, 376350478900594419, 4155062839693259119734, 0, 0, 0] := by
  rw [show (16432 : ℕ) = 16431 + 1 by decide, momentsNext, sourcePrefix16437]
  decide +kernel

theorem source_moments : affineMoments 1048575 2682 16431 19114 = ![44078840, 421228412696, 3217124262, 441689523744001416, 5288601516931524170808, 59952831416244683367, 57175536215424, 4314967466502] := by
  apply extendPairReceipt 1048575 2682 16431 16432 1341 1 2682 2 2680 2 (-2) (by decide) _ _ sourcePrefix16438
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2682 : affineMoments 1048575 2681 16427 2682 = ![3597903, 6430651962, 0, 6743017665728169, 13560208525779347859, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix16434 : affineMoments 1048575 2681 16427 16428 = ![40457802, 358608560394, 0, 376027918598331216, 4150483191540207193014, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2681 16427 2682 6873 0 2681 0 2682 0 0 (by decide) _ _ cofactorPrefix2682
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix19114 : affineMoments 1048575 2681 16427 19108 = ![44051682, 420858754854, 3213527700, 441301909830764196, 5282609689765958422044, 59870644250574666570, 57097156342440, 4308536814540] := by
  apply extendPairReceipt 1048575 2681 16427 16428 1340 1 2680 2 2680 2 (-2) (by decide) _ _ cofactorPrefix16434
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2681 16427 19109 = ![44051682, 420858754854, 3213527700, 441301909830764196, 5282609689765958422044, 59870644250574666570, 57097156342440, 4308536814540] := by
  rw [show (19109 : ℕ) = 19108 + 1 by decide, momentsNext, cofactorPrefix19114]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 794, 18646365635, 100, 152, 430254, 8108272019, 18646476776 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 5640 27159 29135176889 170413312 q (695372889 * q)
      (5639095349504952430 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_5640_2682 : rankKerD 5640 2682 = 68267534361 ∧ localMoment 5640 2682 = 323012538013990 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5640_2681 : rankKerD 5640 2681 = 68247250380 ∧ localMoment 5640 2681 = 322889707064510 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5641_2682 : rankKerD 5641 2682 = 68294200423 ∧ localMoment 5641 2682 = 323183230374493 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5639_2681 : rankKerD 5639 2681 = 68220598281 ∧ localMoment 5639 2681 = 322719138831809 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6732_2682 : rankKerD 6732 2682 = 100582729455 ∧ localMoment 6732 2682 = 547786557776646 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6730_2681 : rankKerD 6730 2681 = 100486851275 ∧ localMoment 6730 2681 = 547093969406510 :=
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
set_option maxRecDepth 16072

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2729 : affineMoments 1048575 2728 22997 2729 = ![3725085, 6774687920, 0, 7103764998370040, 14536079127914694350, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix23003 : affineMoments 1048575 2728 22997 22997 = ![59026323, 718086866762, 0, 752967857510554334, 11593278791027280339674, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2728 22997 2729 10134 0 2728 0 2729 0 0 (by decide) _ _ sourcePrefix2729
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix23004 : affineMoments 1048575 2728 22997 22998 = ![59029051, 718149602578, 0, 753033640715096906, 11594791607382145867958, 0, 0, 0] := by
  rw [show (22998 : ℕ) = 22997 + 1 by decide, momentsNext, sourcePrefix23003]
  decide +kernel

theorem source_moments : affineMoments 1048575 2728 22997 25726 = ![62750043, 807106737702, 3385482100, 846311861910500634, 13826391631127025973704, 86480770914180572930, 82474575343160, 4618643489460] := by
  apply extendPairReceipt 1048575 2728 22997 22998 1364 1 2728 2 2726 2 (-2) (by decide) _ _ sourcePrefix23004
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2728 : affineMoments 1048575 2727 22993 2728 = ![3722356, 6767243208, 0, 7095958663206996, 14514783445589910318, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix23000 : affineMoments 1048575 2727 22993 22994 = ![58997871, 717638008932, 0, 752497196477901939, 11584498322308088423574, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2727 22993 2728 10133 0 2727 0 2728 0 0 (by decide) _ _ cofactorPrefix2728
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix25726 : affineMoments 1048575 2727 22993 25720 = ![62716135, 806513814192, 3381761108, 845690137218602487, 13813653371304613948548, 86369762545597824810, 82368709402496, 4611876246252] := by
  apply extendPairReceipt 1048575 2727 22993 22994 1363 1 2726 2 2726 2 (-2) (by decide) _ _ cofactorPrefix23000
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2727 22993 25721 = ![62716135, 806513814192, 3381761108, 845690137218602487, 13813653371304613948548, 86369762545597824810, 82368709402496, 4611876246252] := by
  rw [show (25721 : ℕ) = 25720 + 1 by decide, momentsNext, cofactorPrefix25726]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 807, 23304559657, 100, 149, 430257, 8241110754, 23304698563 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 8036 33909 36413567847 173329712 q (684120041 * q)
      (5639096950560034620 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_8036_2728 : rankKerD 8036 2728 = 149691847150 ∧ localMoment 8036 2728 = 946293427401722 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8036_2727 : rankKerD 8036 2727 = 149645464398 ∧ localMoment 8036 2727 = 945944063482458 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8037_2728 : rankKerD 8037 2728 = 149731982703 ∧ localMoment 8037 2728 = 946645873280802 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8035_2727 : rankKerD 8035 2727 = 149605347646 ∧ localMoment 8035 2727 = 945591834449530 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_9091_2728 : rankKerD 9091 2728 = 195068865710 ∧ localMoment 9091 2728 = 1369022384023642 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_9089_2727 : rankKerD 9089 2727 = 194915552859 ∧ localMoment 9089 2727 = 1367616607756842 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_9568_2728 : rankKerD 9568 2728 = 217579189268 ∧ localMoment 9568 2728 = 1595636557268950 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_9565_2727 : rankKerD 9565 2727 = 217364609881 ∧ localMoment 9565 2727 = 1593551503909570 :=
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

private theorem sourcePrefix2633 : affineMoments 1048575 2632 18501 2633 = ![3467661, 6084589168, 0, 6380145044541016, 12596001354185100838, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix18507 : affineMoments 1048575 2632 18501 18501 = ![45240171, 447473820050, 0, 469209802854452150, 5822165393934166691330, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2632 18501 2633 7934 0 2632 0 2633 0 0 (by decide) _ _ sourcePrefix2633
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix18508 : affineMoments 1048575 2632 18501 18502 = ![45242803, 447522514682, 0, 469260862824739154, 5823110054444446552334, 0, 0, 0] := by
  rw [show (18502 : ℕ) = 18501 + 1 by decide, momentsNext, sourcePrefix18507]
  decide +kernel

theorem source_moments : affineMoments 1048575 2632 18501 21134 = ![48706515, 514645211806, 3040561412, 539644038883877026, 7188451668001542802248, 63182473286986480042, 60255565208664, 4002138525252] := by
  apply extendPairReceipt 1048575 2632 18501 18502 1316 1 2632 2 2630 2 (-2) (by decide) _ _ sourcePrefix18508
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2632 : affineMoments 1048575 2631 18497 2632 = ![3465028, 6077659112, 0, 6372878364535844, 12576875452411488134, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix18504 : affineMoments 1048575 2631 18497 18498 = ![45216407, 447160106524, 0, 468880850746070531, 5817125688701897944934, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2631 18497 2632 7933 0 2631 0 2632 0 0 (by decide) _ _ cofactorPrefix2632
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix21134 : affineMoments 1048575 2631 18497 21128 = ![48677487, 514216800984, 3037097700, 539194818068730711, 7180819309259503846764, 63096166990360552370, 60173257023040, 3996060866140] := by
  apply extendPairReceipt 1048575 2631 18497 18498 1315 1 2630 2 2630 2 (-2) (by decide) _ _ cofactorPrefix18504
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2631 18497 21129 = ![48677487, 514216800984, 3037097700, 539194818068730711, 7180819309259503846764, 63096166990360552370, 60173257023040, 3996060866140] := by
  rw [show (21129 : ℕ) = 21128 + 1 by decide, momentsNext, cofactorPrefix21134]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 779, 19892073923, 100, 154, 430252, 7954996556, 19892192489 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 6369 29029 31081536849 167243312 q (708760391 * q)
      (5639099465714288686 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_6369_2632 : rankKerD 6369 2632 = 87771986449 ∧ localMoment 6369 2632 = 455429851191602 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6369_2631 : rankKerD 6369 2631 = 87744716731 ∧ localMoment 6369 2631 = 455254563637874 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6370_2632 : rankKerD 6370 2632 = 87802059471 ∧ localMoment 6370 2632 = 455643458497080 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6368_2631 : rankKerD 6368 2631 = 87714659080 ∧ localMoment 6368 2631 = 455041104516182 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7447_2632 : rankKerD 7447 2632 = 123247052460 ∧ localMoment 7447 2632 = 726828824285466 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7445_2631 : rankKerD 7445 2631 = 123136268245 ∧ localMoment 7445 2631 = 725966840728410 :=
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

private theorem sourcePrefix2411 : affineMoments 1048575 2410 20793 2411 = ![2907666, 4671650040, 0, 4898573104867980, 8855395530325090845, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix20799 : affineMoments 1048575 2410 20793 20793 = ![47217477, 518731926952, 0, 543929274585621280, 7570709083456932359590, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2410 20793 2411 9191 0 2410 0 2411 0 0 (by decide) _ _ sourcePrefix2411
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix20800 : affineMoments 1048575 2410 20793 20794 = ![47219887, 518782038082, 0, 543981819860858185, 7571801657364933325255, 0, 0, 0] := by
  rw [show (20794 : ℕ) = 20793 + 1 by decide, momentsNext, sourcePrefix20799]
  decide +kernel

theorem source_moments : affineMoments 1048575 2410 20793 23204 = ![50123937, 581500321522, 2334371790, 609746639253115450, 8993096064594657105295, 53846517606518468895, 51352093866060, 2813501236590] := by
  apply extendPairReceipt 1048575 2410 20793 20794 1205 1 2410 2 2408 2 (-2) (by decide) _ _ sourcePrefix20800
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2410 : affineMoments 1048575 2409 20789 2410 = ![2905255, 4665839530, 0, 4892480352249985, 8840711996515722895, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix20796 : affineMoments 1048575 2409 20789 20790 = ![47191865, 518368376820, 0, 543548065058959345, 7564295615485906108735, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2409 20789 2410 9190 0 2409 0 2410 0 0 (by decide) _ _ cofactorPrefix2410
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix23204 : affineMoments 1048575 2409 20789 23198 = ![50093505, 581022038520, 2331467740, 609245123716003005, 8983840297102717083345, 53768529195530326870, 51277718243920, 2808835397060] := by
  apply extendPairReceipt 1048575 2409 20789 20790 1204 1 2408 2 2408 2 (-2) (by decide) _ _ cofactorPrefix20796
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2409 20789 23199 = ![50093505, 581022038520, 2331467740, 609245123716003005, 8983840297102717083345, 53768529195530326870, 51277718243920, 2808835397060] := by
  rw [show (23199 : ℕ) = 23198 + 1 by decide, momentsNext, cofactorPrefix23204]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 714, 20900216832, 100, 167, 430239, 7290802881, 20900341407 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 7227 30433 32656601103 153168512 q (773319153 * q)
      (5639095331478985357 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_7227_2410 : rankKerD 7227 2410 = 107253342218 ∧ localMoment 7227 2410 = 608008131738007 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7227_2409 : rankKerD 7227 2409 = 107215619687 ∧ localMoment 7227 2409 = 607754142438113 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7228_2410 : rankKerD 7228 2410 = 107285283151 ∧ localMoment 7228 2410 = 608259968043938 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7226_2409 : rankKerD 7226 2409 = 107183695619 ∧ localMoment 7226 2409 = 607502480261930 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8191_2410 : rankKerD 8191 2410 = 140282145916 ∧ localMoment 8191 2410 = 884562302055995 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8189_2409 : rankKerD 8189 2409 = 140158748360 ∧ localMoment 8189 2409 = 883547097372155 :=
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
set_option maxRecDepth 13162

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2201 : affineMoments 1048575 2200 18867 2201 = ![2423301, 3554174800, 0, 3726817063822600, 6150179859573245650, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix18867 : affineMoments 1048575 2200 18867 18867 = ![39096834, 389854838822, 0, 408791995508971250, 5162993944896398364050, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2200 18867 2201 8333 0 2200 0 2201 0 0 (by decide) _ _ sourcePrefix2201
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix18868 : affineMoments 1048575 2200 18867 18868 = ![39099034, 389896346222, 0, 408835519128507350, 5163815105026185962750, 0, 0, 0] := by
  rw [show (18868 : ℕ) = 18867 + 1 by decide, momentsNext, sourcePrefix18867]
  decide +kernel

theorem source_moments : affineMoments 1048575 2200 18867 21068 = ![41519034, 437330362522, 1775876300, 458573639220946150, 6139406018319883270500, 37181801509654468150, 35459365748400, 1953907596300] := by
  apply extendPairReceipt 1048575 2200 18867 18868 1100 1 2200 2 2198 2 (-2) (by decide) _ _ sourcePrefix18868
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2200 : affineMoments 1048575 2199 18863 2200 = ![2421100, 3549332600, 0, 3721739656378700, 6139009563196665650, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix18864 : affineMoments 1048575 2199 18863 18864 = ![39073568, 389554803508, 0, 408477386023507268, 5158188051832641227558, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2199 18863 2200 8332 0 2199 0 2200 0 0 (by decide) _ _ cofactorPrefix2200
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix21062 : affineMoments 1048575 2199 18863 21062 = ![41491368, 436935221208, 1773456300, 458159303968789968, 6132460835416145420808, 37122765381636623150, 35403064450600, 1950358263700] := by
  apply extendPairReceipt 1048575 2199 18863 18864 1099 1 2198 2 2198 2 (-2) (by decide) _ _ cofactorPrefix18864
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2199 18863 21063 = ![41491368, 436935221208, 1773456300, 458159303968789968, 6132460835416145420808, 37122765381636623150, 35403064450600, 1950358263700] := by
  rw [show (21063 : ℕ) = 21062 + 1 by decide, momentsNext, cofactorPrefix21062]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 1222, 19116127683, 100, 103, 430303, 12481731910, 19116241624 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 6581 27667 29869120521 262694448 q (451712237 * q)
      (5639089238626111461 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_6581_2200 : rankKerD 6581 2200 = 81158577671 ∧ localMoment 6581 2200 = 419115766857070 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6581_2199 : rankKerD 6581 2199 = 81127320829 ∧ localMoment 6581 2199 = 418923966655230 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6582_2200 : rankKerD 6582 2200 = 81185123953 ∧ localMoment 6582 2200 = 419306403619112 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6580_2199 : rankKerD 6580 2199 = 81100789910 ∧ localMoment 6580 2199 = 418733474427310 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7410_2200 : rankKerD 7410 2200 = 104675895055 ∧ localMoment 7410 2200 = 597869962419380 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7408_2199 : rankKerD 7408 2199 = 104574511664 ∧ localMoment 7408 2199 = 597113971936882 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8486_2200 : rankKerD 8486 2200 = 139710722441 ∧ localMoment 8486 2200 = 897472803678040 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8483_2199 : rankKerD 8483 2199 = 139550232214 ∧ localMoment 8483 2199 = 896113599496982 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem local_6910_2200 : rankKerD 6910 2200 = 90129764805 ∧ localMoment 6910 2200 = 485012956052880 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6908_2199 : rankKerD 6908 2199 = 90038840914 ∧ localMoment 6908 2199 = 484371237985382 :=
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
  (26302043355 : ℤ) - 2220 * (n₀ + n₁) + 2208 * n₃ - 2218 * E

def localCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 2414 : ℤ) * (T + 1) - q * (localMoment m 2414) -
    ((rankKerD (m - k) 2413 : ℤ) * ((T : ℤ) - H + 1) - q * (localMoment (m - k) 2413))

def sourcePart (q h : ℕ) (W tau : ℤ) : ℤ :=
  let T : ℤ := 772131591 * q
  (W + 1) * ((T + 1) * 51848973 - q * 619245244098 - h * 2346012104) -
    (T + 1) * 649325019261309498 + q * 9870684310385120200653 + h * 55792721842495199364 -
    tau * ((T + 1) * 2346012104 - q * 53208140657232 - h * 2832222748040)

def cofactorPart (q H h : ℕ) (W WF tau : ℤ) : ℤ :=
  let T : ℤ := 772131591 * q
  (W - WF + 2) * ((T - H + 1) * 51817845 - q * 618743930000 - h * 2343098406) -
    (T - H + 1) * 648799353894471785 + q * 9860714372869857423395 + h * 55712372335136344887 -
    tau * ((T - H + 1) * 2343098406 - q * 53131513315944 - h * 2827533637530)

def groupedDebt (q H : ℕ) (n₀ n₁ n₃ nᵣ nₑ : ℤ) : ℤ :=
  let T : ℕ := 772131591 * q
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
  0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau ∧
  0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau

attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q : ℕ) (hq : q = 1 ∨ q = 2) (t n₀ n₁ n₃ E tau : ℤ)
    (hn0 : 0 ≤ n₀) (hn1 : 0 ≤ n₁) (hv : 0 ≤ n₃) (he : 0 ≤ E) (hz : 0 ≤ tau)
    (plane : t + 2 * (n₀ + n₁) ≤ 471099) (ec : E + 3*n₃ ≤ 187256)
    (tight42 : 1000*t+1317*(n₀+n₁) ≤ 302325000+1142*n₃) (upper : t ≤ 370126) (ht : tau ≤ t)
    (row : 286057 * 1000000 ≤ 1000000*t + 2501795*n₀ + 1250811*n₁ - 1061750*n₃ - 56231*tau) :
    AffinePassH41 q t n₀ n₁ n₃ E tau := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold affineWeight
    linarith only [hn0,hn1,hv,ec,tight42,upper,ht]
  · unfold affineWeight
    linarith only [hn0,hn1,hv,ec,tight42,upper,ht]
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
      linarith only [row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]

theorem raw_margin_positive_H41 (q H h : ℕ) (hq : q = 1 ∨ q = 2)
    (hlo : 5 * q ≤ H) (hhi : H ≤ 42 * q) (hseed : h + 5 * q ≤ H)
    (t n₀ n₁ n₃ E tau : ℤ) (pass : AffinePassH41 q t n₀ n₁ n₃ E tau) :
    0 < rawMargin q H h t n₀ n₁ n₃ E tau := by
  obtain ⟨_, _, c0, c1, c2⟩ := pass
  have p0 : 0 < rawMargin q (5 * q) 0 t n₀ n₁ n₃ E tau := c0
  have p1 : 0 < rawMargin q (42 * q) 0 t n₀ n₁ n₃ E tau := c1
  have p2 : 0 < rawMargin q (42 * q) (37 * q) t n₀ n₁ n₃ E tau := c2
  have eq : 37 * (q : ℤ) * rawMargin q H h t n₀ n₁ n₃ E tau =
      (42 * (q : ℤ) - H) * rawMargin q (5 * q) 0 t n₀ n₁ n₃ E tau +
      ((H : ℤ) - 5 * q - h) * rawMargin q (42 * q) 0 t n₀ n₁ n₃ E tau +
      (h : ℤ) * rawMargin q (42 * q) (37 * q) t n₀ n₁ n₃ E tau := by
    unfold rawMargin sourcePart cofactorPart groupedDebt localCost; push_cast; ring
  have qp : 0 < q := by rcases hq with rfl | rfl <;> decide
  have a : 0 ≤ 42 * (q : ℤ) - H := by omega
  have b : 0 ≤ (H : ℤ) - 5 * q - h := by omega
  have c : 0 ≤ (h : ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 37 * (q : ℤ)) bad
  rcases (show 0 < 42 * (q : ℤ) - H ∨ 0 < (H : ℤ) - 5 * q - h ∨ 0 < (h : ℤ) by omega) with e | e | e
  · have ap := mul_pos e p0; have bp := mul_nonneg b p1.le; have cp := mul_nonneg c p2.le; omega
  · have ap := mul_nonneg a p0.le; have bp := mul_pos e p1; have cp := mul_nonneg c p2.le; omega
  · have ap := mul_nonneg a p0.le; have bp := mul_nonneg b p1.le; have cp := mul_pos e p2; omega

private theorem weight_affine (nr n₀ n₁ n₃ E : ℕ) (part : n₀ + n₁ + n₃ + nr + E = 2097152) :
    ((2 * (7318 * 1478981 + 1110 * nr + 2214 * n₃ + 1 * E) - 1 : ℕ) : ℤ) =
      affineWeight n₀ n₁ n₃ E := by
  have pos : 1 ≤ 2 * (7318 * 1478981 + 1110 * nr + 2214 * n₃ + 1 * E) := by omega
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
  unfold weight; have hA : A = 1478981 := rfl; rw [hA] at many ⊢
  exact (fun a r t e (ha : 1478981 ≤ a) =>
    (by omega : 2 * (7318 * 1478981 + 1110 * r + 2214 * t + 1 * e) - 1 <
      a * (2 * 7318) + r * (2 * 1110) + t * (2 * 2214) + e * (2 * 1)))
    Az.card (regular f).card (three f).card (excTwo f).card many

private theorem order_at (k r t e l : ℕ) (hk : k ≤ 3)
    (eq : resultantOrder (7318 + r + t + e) k 2414 ≤ l + 2 * r) :
    (2 * 7318 : ℤ) + 2 * (t : ℤ) + 2 * (e : ℤ) + 2414 * (2 * (k : ℤ) - 1) ≤ (l : ℤ) := by
  interval_cases k <;> simp [resultantOrder] at eq <;> omega

private theorem cleaned_weight_numeric (w wf nr nt ne : ℕ) (h1 : wf ≤ 5613000) (h2 : ne + 3 * nt ≤ 187256)
    (h3 : w + 2 * 1110 * nr ≤ 2 * (7318 * 1478981 + 1110 * nr + 2214 * nt + 1 * ne) - 1 + 2414 * (wf - 1048574)) :
    w ≤ 32941662621 := by
  have h4 := Nat.sub_le_sub_right h1 1048574
  have h5 := h3.trans (Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_left _ h4))
  norm_num at h5
  linarith only [h2,h5,Nat.zero_le ne]

private theorem cleaned_weight {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    (hi : f.WF ≤ 5613000) (charge : (excTwo f).card + 3 * (three f).card ≤ 187256)
    (wt : weightedSupportDegree Q wY + 2 * 1110 * (regular f).card ≤ weight f + 2414 * (f.WF - (wY - 1))) :
    weightedSupportDegree Q wY ≤ 32941662621 := by
  have hw : (wY - 1 : ℕ) = 1048574 := by decide
  rw [hw] at wt
  unfold weight at wt
  have hA : A = 1478981 := rfl
  rw [hA] at wt
  exact cleaned_weight_numeric _ _ _ _ _ hi charge wt

private theorem cleaned_deficit {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q} {Q : BiPoly (Polynomial K)}
    {Az : Finset I} (kcap : ∀ i, f.k i ≤ 3) (forced : three f ⊆ Az) (hexc : (excTwo f).card ≤ 187256)
    (wt : weightedSupportDegree Q wY + 2 * 1110 * (regular f).card ≤ weight f + 2414 * (f.WF - (wY - 1)))
    (ordQ : ∀ i, resultantOrder (primaryDepth f i) (f.k i) 2414 ≤ lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) + (if i ∈ regular f then 2220 else 0))
    (gapHi : G_val f.WF f.k Az < 63401) :
    (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (7318 : ℤ) * ((Az.card : ℤ) - (A : ℤ)) ≤ 153422112 := by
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
      2 * (7318 * 1478981 + 1110 * ((regular f).card : ℤ) + 2214 * ((three f).card : ℤ) + 1 * ((excTwo f).card : ℤ)) - 1 + 2414 * ((f.WF : ℤ) - 1048574) := by
    have h := Int.ofNat_le.mpr wt; have hwf := f.lower; rw [hw] at h hwf
    have hpos : 1 ≤ 2 * (7318 * 1478981 + 1110 * (regular f).card + 2214 * (three f).card + 1 * (excTwo f).card) :=
      (fun r t e => (by omega : 1 ≤ 2 * (7318 * 1478981 + 1110 * r + 2214 * t + 1 * e))) _ _ _
    have hW : (weight f : ℤ) = 2 * (7318 * 1478981 + 1110 * ((regular f).card : ℤ) + 2214 * ((three f).card : ℤ) + 1 * ((excTwo f).card : ℤ)) - 1 := by
      unfold weight; have hA : A = 1478981 := rfl; rw [hA]; zify [hpos]
    push_cast [Nat.cast_sub hwf] at h; linarith only [h, hW]
  have hG : (f.WF : ℤ) - 1048574 - (∑ i ∈ Az, (2 * (f.k i : ℤ) - 1)) ≤ 63400 := by omega
  have hEC : ((excTwo f).card : ℤ) ≤ 187256 := by exact_mod_cast hexc
  have hFitExc : (0 : ℤ) ≤ ((Az ∩ excTwo f).card : ℤ) := by positivity
  change _ - _ + 2 * (7318 : ℤ) * ((Az.card : ℤ) - (1478981 : ℕ)) ≤ (153422112 : ℕ)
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

private theorem hT_aux {q H : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 42 * q) : H ≤ 772131591 * q := by
  rcases hq with rfl | rfl <;> omega

private theorem wf_le_weight_aux {wf r t e : ℕ} (h : wf ≤ 5613000) :
    wf ≤ 2 * (7318 * 1478981 + 1110 * r + 2214 * t + 1 * e) - 1 := by omega

private theorem sr_bound_aux {q H h : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 42 * q) (hseed : h + 5 * q ≤ H) :
    q * (21473 + 2414) + h * 2414 ≤ 772131591 * q + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem cr_bound_aux {q H h : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 42 * q) (hseed : h + 5 * q ≤ H) :
    q * (21473 + 2414 - 5) + h * 2413 ≤ 772131591 * q - H + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem nr_eq_aux {a b d r e : ℕ} (h : a + b + d + r + e = 2097152) :
    (r : ℤ) = 2097152 - (a : ℤ) - (b : ℤ) - (d : ℤ) - (e : ℤ) := by omega

private theorem r1_bound_aux {q pd : ℕ} (hq : q = 1 ∨ q = 2) (hd : pd ≤ 10643) :
    q * (2414 + 2 * pd) ≤ 772131591 * q + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem r2_bound_aux {q H pd k : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 42 * q) (hd : pd ≤ 10643) :
    q * (2413 + 2 * (pd - k)) ≤ 772131591 * q - H + 1 := by
  rcases hq with rfl | rfl <;> omega

private theorem upper_bound_aux {q H d : ℕ} (hq : q = 1 ∨ q = 2) (hH : H ≤ 42 * q)
    (h1 : d ≤ 772131591 * q + 2414 * H) : d ≤ 772232979 * q := by
  rcases hq with rfl | rfl <;> omega

private theorem card_tests_congr {a b : ℕ} (h : a = b) (s v J T : ℕ) :
    Fintype.card (B6402RegularSystem.Tests a s v J T) =
    Fintype.card (B6402RegularSystem.Tests b s v J T) := by cases h; rfl

private theorem card_graded_congr {W₁ W₂ : ℕ} (h : W₁ = W₂) (w s q T J d h₀ : ℕ) :
    Fintype.card (GradedSlots w W₁ s q T J d h₀) =
    Fintype.card (GradedSlots w W₂ s q T J d h₀) := by cases h; rfl

private theorem sum_test_card48 {n b : ℕ} (a : Fin n → ℕ) (s v J T : ℕ)
    (same : ∀j, a j = b) :
    (∑j, Fintype.card (B6402RegularSystem.Tests (a j) s v J T)) =
    n * Fintype.card (B6402RegularSystem.Tests b s v J T) := by
  simp only [same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Fintype.card_fin]

theorem payment_of_affine_H41 {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (window : ResidualWindow f)
    (kcap : ∀ i, f.k i ≤ 3) (hi : f.WF ≤ 5613000) (n3 : (three f).card ≤ 62419)
    (d : K[X][X]) (red : IsReduced ((f.F.coeff 1).coeff 4) d)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (native : ∀ z ∈ S, Nonempty (NativeAt f z (P z) (Az z)))
    (gap : ∀ z ∈ S, G_val f.WF f.k (Az z) < 63401)
    (pass : AffinePassH41 q ((f.WF : ℤ) - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree) :
    FamilyPayment u₀ u₁ q S P Az (5639094031198729384 * q + 2097152 * (42 * q)) := by
  classical
  let H := mixed q f.F
  let h := seedDegree d
  let T := 772131591 * q
  have height : H ≤ 42 * q := window.height
  have hT : H ≤ T := hT_aux hq height
  have hseed : h + 5 * q ≤ H :=
    (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have hlo : 5 * q ≤ H := Nat.le_trans (Nat.le_add_left _ _) hseed
  have hexc : (excTwo f).card ≤ 187256 := by
    have hc := window.charge
    unfold B6407LabelAlphabet.charge at hc
    rw [excTwo_eq_exceptions]
    exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
  obtain ⟨part, h3⟩ := partition_counts f kcap
  have hW_eq : (weight f : ℤ) = affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) := by
    unfold weight; have hA : A = 1478981 := rfl
    rw [hA, h3, excTwo_card_eq]; exact weight_affine (regular f).card _ _ _ _ part
  have roomS : 1048575 * (21473 + 2414) + 2414 * d.natDegree ≤ weight f := by
    have := pass.1; rw [← hW_eq] at this; exact_mod_cast this
  have hWF_le : f.WF ≤ weight f := by
    unfold weight; have hA : A = 1478981 := rfl; rw [hA]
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
      exact sum_test_card48 (fun j => primaryDepth f (r j)) _ _ _ _ (fun j => (facts j).2.2.1)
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
  have exc : E.card ≤ 2097152 * (42 * q) := ec.trans (Nat.mul_le_mul rcard height)
  have upper : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 772232979 * q := fun j a =>
    upper_bound_aux hq height (sc j a)
  have hcharge : (excTwo f).card + 3 * (three f).card ≤ 187256 := by
    rw [excTwo_eq_exceptions,h3]
    have he : count f.k 3 = (B6407LabelAlphabet.forced f).card := by unfold count B6407LabelAlphabet.forced; rfl
    rw [he]
    have ch := window.charge
    unfold B6407LabelAlphabet.charge at ch
    omega
  have qw : weightedSupportDegree Q wY ≤ 32941662621 := cleaned_weight hi hcharge wt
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
        2 * (7318 : ℤ) * ((Az z).card - (A : ℤ)) ≤ 153422112 := by
    have hzS := (Finset.mem_sdiff.mp hz).1
    exact cleaned_deficit kcap (forced z hzS) hexc wt ordQ (gap z hzS)
  let cost := 5639094031198729384 * q
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az cost :=
    SliceTicket.lineOrder Q 7318 31129 (772232979 * q) 32941662621 153422112
      (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
  refine ⟨E, 1, fun _ => S \ E, fun _ => cost, fun _ => Finset.sdiff_subset, ?_, fun _ => ticket, ?_⟩
  · intro z hz
    by_cases zz : z ∈ E
    · exact Finset.mem_union_left _ zz
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz, zz⟩⟩)
  · rw [Fin.sum_univ_one, Nat.add_comm]; exact Nat.add_le_add_left exc cost


end ProximityPrize.SubmissionBinaryLower.B6430CrossDirectShear
end UnitOfCrossPlan430
