import ProximityPrize.SubmissionBinaryLower.GradedShearAffineMoments6407
import ProximityPrize.SubmissionBinaryLower.B6410AffineMomentRanges
import ProximityPrize.SubmissionBinaryLower.MixedGradedPricedCapture6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.NativeLabelPayments6407

import ProximityPrize.SubmissionBinaryLower.GradedShearNativeFactor6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeBudgetBridge6407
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
  ⟨true, 675, 21043829801, 100, 176, 430791, 6883314824, 21043955232 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 7318 31129 32881001997 145163788 q (726119974 * q)
      (4999095415969073454 * q) (priceWitness q) = true := by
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
set_option maxRecDepth 9698

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2463 : affineMoments 1048575 2462 14361 2463 = ![3034416, 4980488128, 0, 5222412848573536, 9644490928103177608, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix14361 : affineMoments 1048575 2462 14361 14361 = ![32333241, 251427557590, 0, 263640612650159830, 2545752732167625025345, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2462 14361 2463 5949 0 2462 0 2463 0 0 (by decide) _ _ sourcePrefix2463
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix14362 : affineMoments 1048575 2462 14361 14362 = ![32335703, 251462914372, 0, 263677686884815989, 2546285155251522124744, 0, 0, 0] := by
  rw [show (14362 : ℕ) = 14361 + 1 by decide, momentsNext, sourcePrefix14361]
  decide +kernel

theorem source_moments : affineMoments 1048575 2462 14361 16824 = ![35366425, 297475840486, 2488727472, 311925685910378086, 3279864471309667968873, 40689802052048569112, 38804860546144, 3064245320752] := by
  apply extendPairReceipt 1048575 2462 14361 14362 1231 1 2462 2 2460 2 (-2) (by decide) _ _ sourcePrefix14362
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2462 : affineMoments 1048575 2461 14357 2462 = ![3031953, 4974424222, 0, 5216054391371539, 9628836406471860994, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix14358 : affineMoments 1048575 2461 14357 14358 = ![32313957, 251221439834, 0, 263424482762537531, 2543126330982558711554, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2461 14357 2462 5948 0 2461 0 2462 0 0 (by decide) _ _ cofactorPrefix2462
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix16818 : affineMoments 1048575 2461 14357 16818 = ![35342217, 297183865404, 2485696750, 311619528186235041, 3275691119988744410139, 40628521858160547515, 38746419136280, 3059270896530] := by
  apply extendPairReceipt 1048575 2461 14357 14358 1230 1 2460 2 2460 2 (-2) (by decide) _ _ cofactorPrefix14358
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2461 14357 16819 = ![35342217, 297183865404, 2485696750, 311619528186235041, 3275691119988744410139, 40628521858160547515, 38746419136280, 3059270896530] := by
  rw [show (16819 : ℕ) = 16818 + 1 by decide, momentsNext, cofactorPrefix16818]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 689, 16434960794, 100, 173, 430794, 7026185703, 16435058754 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 4849 24209 25679625869 148043788 q (711401942 * q)
      (4999097042166738200 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_4849_2462 : rankKerD 4849 2462 = 45697485139 ∧ localMoment 4849 2462 = 188716610208362 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4849_2461 : rankKerD 4849 2461 = 45682876236 ∧ localMoment 4849 2461 = 188638105042704 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4850_2462 : rankKerD 4850 2462 = 45718339436 ∧ localMoment 4850 2462 = 188832437666565 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_4848_2461 : rankKerD 4848 2461 = 45662034100 ∧ localMoment 4848 2461 = 188522372365517 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5892_2462 : rankKerD 5892 2462 = 70124776685 ∧ localMoment 5892 2462 = 337341693215441 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5890_2461 : rankKerD 5890 2461 = 70049583015 ∧ localMoment 5890 2461 = 336861130931145 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6008_2462 : rankKerD 6008 2462 = 73172590787 ∧ localMoment 6008 2462 = 357568133599289 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6005_2461 : rankKerD 6005 2461 = 73068622010 ∧ localMoment 6005 2461 = 356888212160020 :=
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
set_option maxRecDepth 11092

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2475 : affineMoments 1048575 2474 16231 2475 = ![3064050, 5053639800, 0, 5299117826465100, 9833837906462609325, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix16231 : affineMoments 1048575 2474 16231 16231 = ![37103272, 323405466994, 0, 339114842928404122, 3694681884459876066619, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2474 16231 2475 6878 0 2474 0 2475 0 0 (by decide) _ _ sourcePrefix2475
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix16232 : affineMoments 1048575 2474 16231 16232 = ![37105746, 323445622488, 0, 339156948972466071, 3695365307661045560838, 0, 0, 0] := by
  rw [show (16232 : ℕ) = 16231 + 1 by decide, momentsNext, sourcePrefix16231]
  decide +kernel

theorem source_moments : affineMoments 1048575 2474 16231 18706 = ![40166084, 375643257060, 2525288494, 393890078596283084, 4629993858642197106660, 46255124056977607819, 44112370352464, 3124412806350] := by
  apply extendPairReceipt 1048575 2474 16231 16232 1237 1 2474 2 2472 2 (-2) (by decide) _ _ sourcePrefix16232
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2474 : affineMoments 1048575 2473 16227 2474 = ![3061575, 5047516650, 0, 5292697247515425, 9817953394141113375, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix16228 : affineMoments 1048575 2473 16227 16228 = ![37082094, 323156382998, 0, 338853659720501192, 3691143396561362069898, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2473 16227 2474 6877 0 2473 0 2474 0 0 (by decide) _ _ cofactorPrefix2474
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix18700 : affineMoments 1048575 2473 16227 18700 = ![40139958, 375298570282, 2522228156, 393528648710423044, 4624541610103756592764, 46187167202932630462, 44047561577112, 3119365289700] := by
  apply extendPairReceipt 1048575 2473 16227 16228 1236 1 2472 2 2472 2 (-2) (by decide) _ _ cofactorPrefix16228
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2473 16227 18701 = ![40139958, 375298570282, 2522228156, 393528648710423044, 4624541610103756592764, 46187167202932630462, 44047561577112, 3119365289700] := by
  rw [show (18701 : ℕ) = 18700 + 1 by decide, momentsNext, cofactorPrefix18700]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 692, 17824449823, 100, 172, 430795, 7056800891, 17824556065 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 5546 26127 27850905343 148763788 q (708302434 * q)
      (4999093084013451549 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_5546_2474 : rankKerD 5546 2474 = 61668944994 ∧ localMoment 5546 2474 = 282984235191370 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5546_2473 : rankKerD 5546 2473 = 61648843035 ∧ localMoment 5546 2473 = 282867977767482 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5547_2474 : rankKerD 5547 2474 = 61693335522 ∧ localMoment 5547 2474 = 283136487616183 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5545_2473 : rankKerD 5545 2473 = 61624466074 ∧ localMoment 5545 2473 = 282715841744591 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6567_2474 : rankKerD 6567 2474 = 89148667872 ∧ localMoment 6567 2474 = 468773767813043 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6565_2473 : rankKerD 6565 2473 = 89059872724 ∧ localMoment 6565 2473 = 468155867712131 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7207_2474 : rankKerD 7207 2474 = 109004451872 ∧ localMoment 7207 2474 = 619114159219763 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7204_2473 : rankKerD 7204 2473 = 108869507890 ∧ localMoment 7204 2473 = 618091519749770 :=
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
set_option maxRecDepth 11562

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2009 : affineMoments 1048575 2008 16833 2009 = ![2019045, 2702828240, 0, 2834116770343880, 4268888385330469250, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix16833 : affineMoments 1048575 2008 16833 16833 = ![31793049, 283188836628, 0, 296944703130132612, 3346661549167142895258, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2008 16833 2009 7412 0 2008 0 2009 0 0 (by decide) _ _ sourcePrefix2009
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix16834 : affineMoments 1048575 2008 16833 16834 = ![31795057, 283222637292, 0, 296980145659371384, 3347258153261819144334, 0, 0, 0] := by
  rw [show (16834 : ℕ) = 16833 + 1 by decide, momentsNext, sourcePrefix16833]
  decide +kernel

theorem source_moments : affineMoments 1048575 2008 16833 18842 = ![33811089, 318508909048, 1350405100, 333980445367123912, 3995341760276289291068, 25257562033871842910, 24087513117720, 1356144069420] := by
  apply extendPairReceipt 1048575 2008 16833 16834 1004 1 2008 2 2006 2 (-2) (by decide) _ _ sourcePrefix16834
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2008 : affineMoments 1048575 2007 16829 2008 = ![2017036, 2698794168, 0, 2829886745313516, 4260394495069498338, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix16830 : affineMoments 1048575 2007 16829 16830 = ![31772201, 282947819426, 0, 296691978553349727, 3343208477733574273428, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2007 16829 2008 7411 0 2007 0 2008 0 0 (by decide) _ _ cofactorPrefix2008
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix18836 : affineMoments 1048575 2007 16829 18836 = ![33786225, 318190218390, 1348389068, 333646274352261915, 3990325814033645074230, 25213492300177588950, 24045484900624, 1353445275252] := by
  apply extendPairReceipt 1048575 2007 16829 16830 1003 1 2006 2 2006 2 (-2) (by decide) _ _ cofactorPrefix16830
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2007 16829 18837 = ![33786225, 318190218390, 1348389068, 333646274352261915, 3990325814033645074230, 25213492300177588950, 24045484900624, 1353445275252] := by
  rw [show (18837 : ℕ) = 18836 + 1 by decide, momentsNext, cofactorPrefix18836]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 995, 16941464945, 100, 124, 430843, 10148934903, 16941565924 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 5781 24865 26471194283 214054732 q (492501328 * q)
      (4999099504774847759 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_5781_2008 : rankKerD 5781 2008 = 56824514775 ∧ localMoment 5781 2008 = 259384239272382 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5781_2007 : rankKerD 5781 2007 = 56800682253 ∧ localMoment 5781 2007 = 259254079756238 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5782_2008 : rankKerD 5782 2008 = 56845724033 ∧ localMoment 5782 2008 = 259518512495032 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5780_2007 : rankKerD 5780 2007 = 56779486566 ∧ localMoment 5780 2007 = 259119919808510 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6599_2008 : rankKerD 6599 2008 = 75515980420 ∧ localMoment 6599 2008 = 385472214212990 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6597_2007 : rankKerD 6597 2007 = 75434706885 ∧ localMoment 6597 2007 = 384929697821166 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7003_2008 : rankKerD 7003 2008 = 85739034578 ∧ localMoment 7003 2008 = 460558590670870 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7000_2007 : rankKerD 7000 2007 = 85623738556 ∧ localMoment 7000 2007 = 459737804416570 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem local_6070_2008 : rankKerD 6070 2008 = 63121161809 ∧ localMoment 6070 2008 = 300154356995416 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6068_2007 : rankKerD 6068 2007 = 63049776342 ∧ localMoment 6068 2007 = 299708127299294 :=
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
set_option maxRecDepth 10686

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem sourcePrefix2041 : affineMoments 1048575 2040 15553 2041 = ![2083861, 2834050960, 0, 2971713568356520, 4547464687977564730, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem sourcePrefix15553 : affineMoments 1048575 2040 15553 15553 = ![29655097, 245364431812, 0, 257282979554472820, 2681455827575377833010, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2040 15553 2041 6756 0 2040 0 2041 0 0 (by decide) _ _ sourcePrefix2041
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem sourcePrefix15554 : affineMoments 1048575 2040 15553 15554 = ![29657137, 245396159932, 0, 257316248865822040, 2681973265174792251670, 0, 0, 0] := by
  rw [show (15554 : ℕ) = 15553 + 1 by decide, momentsNext, sourcePrefix15553]
  decide +kernel

theorem source_moments : affineMoments 1048575 2040 15553 17594 = ![31737937, 279174826392, 1415984060, 292735711219228200, 3257459550304155607180, 24607387146837349030, 23467457562040, 1444657476860] := by
  apply extendPairReceipt 1048575 2040 15553 15554 1020 1 2040 2 2038 2 (-2) (by decide) _ _ sourcePrefix15554
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix2040 : affineMoments 1048575 2039 15549 2040 = ![2081820, 2829887320, 0, 2967347681625340, 4538558279045957530, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem cofactorPrefix15550 : affineMoments 1048575 2039 15549 15550 = ![29635465, 245150421650, 0, 257058573882650735, 2678592399492105489260, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2039 15549 2040 6755 0 2039 0 2040 0 0 (by decide) _ _ cofactorPrefix2040
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem cofactorPrefix17588 : affineMoments 1048575 2039 15549 17588 = ![31714225, 278886964150, 1413903260, 292433866108860475, 3253207373085284310150, 24564554767843573630, 23426609379280, 1441827589540] := by
  apply extendPairReceipt 1048575 2039 15549 15550 1019 1 2038 2 2038 2 (-2) (by decide) _ _ cofactorPrefix15550
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj; constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

theorem cofactor_moments : affineMoments 1048575 2039 15549 17589 = ![31714225, 278886964150, 1413903260, 292433866108860475, 3253207373085284310150, 24564554767843573630, 23426609379280, 1441827589540] := by
  rw [show (17589 : ℕ) = 17588 + 1 by decide, momentsNext, cofactorPrefix17588]
  decide +kernel

def priceWitness (q : ℕ) : CapWitness :=
  ⟨true, 971, 16196724327, 100, 126, 430841, 9904013397, 16196820867 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 5343 23713 25307593571 208851396 q (504685640 * q)
      (4999092962234933261 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_5343_2040 : rankKerD 5343 2040 = 48554159576 ∧ localMoment 5343 2040 = 208223793559158 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5343_2039 : rankKerD 5343 2039 = 48534426524 ∧ localMoment 5343 2039 = 208120683073382 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5344_2040 : rankKerD 5344 2040 = 48573886620 ∧ localMoment 5344 2040 = 208340320401330 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5342_2039 : rankKerD 5342 2039 = 48514712207 ∧ localMoment 5342 2039 = 208004256927428 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6162_2040 : rankKerD 6162 2040 = 66077625263 ∧ localMoment 6162 2040 = 319014519666492 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6160_2039 : rankKerD 6160 2039 = 66004033600 ∧ localMoment 6160 2039 = 318547447594810 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6509_2040 : rankKerD 6509 2040 = 74327687675 ∧ localMoment 6509 2040 = 375869947061590 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_6506_2039 : rankKerD 6506 2039 = 74223113609 ∧ localMoment 6506 2039 = 375166462746600 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem local_5610_2040 : rankKerD 5610 2040 = 53966200715 ∧ localMoment 5610 2040 = 240910972160500 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_5608_2039 : rankKerD 5608 2039 = 53902484884 ∧ localMoment 5608 2039 = 240535180175202 :=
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
  ⟨true, 674, 20861125919, 100, 176, 430791, 6873109761, 20861250261 * q, 0, 0⟩

theorem priced (q : ℕ) (hq : q = 1 ∨ q = 2) :
    Binary6407NativeCaps.allowance 7227 30439 32595569307 144923788 q (727201810 * q)
      (4999094627174511347 * q) (priceWitness q) = true := by
  rcases hq with rfl | rfl <;> decide +kernel

theorem local_7227_2410 : rankKerD 7227 2410 = 107253342218 ∧ localMoment 7227 2410 = 608008131738007 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7227_2409 : rankKerD 7227 2409 = 107215619687 ∧ localMoment 7227 2409 = 607754142438113 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7228_2410 : rankKerD 7228 2410 = 107285283151 ∧ localMoment 7228 2410 = 608259968043938 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_7226_2409 : rankKerD 7226 2409 = 107183695619 ∧ localMoment 7226 2409 = 607502480261930 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8178_2410 : rankKerD 8178 2410 = 139806935726 ∧ localMoment 8178 2410 = 880364047325338 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_8176_2409 : rankKerD 8176 2409 = 139683844944 ∧ localMoment 8176 2409 = 879352634997130 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_9460_2410 : rankKerD 9460 2410 = 190591512595 ∧ localMoment 9460 2410 = 1361902877560610 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem local_9457_2409 : rankKerD 9457 2409 = 190393867062 ∧ localMoment 9457 2409 = 1360042752542103 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6440Product
