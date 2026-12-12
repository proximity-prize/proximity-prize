import ProximityPrize.SubmissionBinaryLower.SmallGateKerD6410
import ProximityPrize.SubmissionBinaryLower.ScalarEquation
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410HighWeight

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6402LocalMoments B6407TotalDegree B6410BoostedTicket
open B6407GateOrdinary (count)
open B6407MixedTotal (three)
open B6407HybridP64 (BadOn6407)
open B6401FactorBound (G_val)
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 3500000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

private theorem moments_add (w s a b : ℕ) :
    moments w s (a+b)=moments w s a+∑ d∈Finset.range b,momentsAt w s (a+d) := by
  unfold moments
  rw [Finset.sum_range_add]
private theorem sourceChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 120 (0+d))=(23648, 3648676, 3825909169520, 684650374252370) := by decide +kernel
private theorem sourceSum256 : moments 1048575 120 256=(23648, 3648676, 3825909169520, 684650374252370) := by
  simpa only [zero_add,moments] using sourceChunk0
private theorem sourceChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 120 (256+d))=(30848, 11830144, 12404791401600, 4933863770484480) := by decide +kernel
private theorem sourceSum512 : moments 1048575 120 512=(54496, 15478820, 16230700571120, 5618514144736850) := by
  rw [show 512=256+256 from rfl,moments_add,sourceSum256,sourceChunk256]
  decide +kernel
private theorem sourceChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 120 (512+d))=(30848, 19727232, 20685480451200, 13404973836660480) := by decide +kernel
private theorem sourceSum768 : moments 1048575 120 768=(85344, 35206052, 36916181022320, 19023487981397330) := by
  rw [show 768=512+256 from rfl,moments_add,sourceSum512,sourceChunk512]
  decide +kernel
private theorem sourceChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 120 (768+d))=(30848, 27624320, 28966169500800, 26115796696231680) := by decide +kernel
private theorem sourceSum1024 : moments 1048575 120 1024=(116192, 62830372, 65882350523120, 45139284677629010) := by
  rw [show 1024=768+256 from rfl,moments_add,sourceSum768,sourceChunk768]
  decide +kernel
private theorem sourceChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 120 (1024+d))=(30848, 35521408, 37246858550400, 43066332349198080) := by decide +kernel
private theorem sourceSum1280 : moments 1048575 120 1280=(147040, 98351780, 103129209073520, 88205617026827090) := by
  rw [show 1280=1024+256 from rfl,moments_add,sourceSum1024,sourceChunk1024]
  decide +kernel
private theorem sourceChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 120 (1280+d))=(30848, 43418496, 45527547600000, 64256580795559680) := by decide +kernel
private theorem sourceSum1536 : moments 1048575 120 1536=(177888, 141770276, 148656756673520, 152462197822386770) := by
  rw [show 1536=1280+256 from rfl,moments_add,sourceSum1280,sourceChunk1280]
  decide +kernel
private theorem sourceChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 120 (1536+d))=(30848, 51315584, 53808236649600, 89686542035316480) := by decide +kernel
private theorem sourceSum1792 : moments 1048575 120 1792=(208736, 193085860, 202464993323120, 242148739857703250) := by
  rw [show 1792=1536+256 from rfl,moments_add,sourceSum1536,sourceChunk1536]
  decide +kernel
private theorem sourceChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 120 (1792+d))=(30848, 59212672, 62088925699200, 119356216068468480) := by decide +kernel
private theorem sourceSum2048 : moments 1048575 120 2048=(239584, 252298532, 264553919022320, 361504955926171730) := by
  rw [show 2048=1792+256 from rfl,moments_add,sourceSum1792,sourceChunk1792]
  decide +kernel
private theorem sourceChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 120 (2048+d))=(30848, 67109760, 70369614748800, 153265602895015680) := by decide +kernel
private theorem sourceSum2304 : moments 1048575 120 2304=(270432, 319408292, 334923533771120, 514770558821187410) := by
  rw [show 2304=2048+256 from rfl,moments_add,sourceSum2048,sourceChunk2048]
  decide +kernel
private theorem sourceChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 120 (2304+d))=(30848, 75006848, 78650303798400, 191414702514958080) := by decide +kernel
private theorem sourceSum2560 : moments 1048575 120 2560=(301280, 394415140, 413573837569520, 706185261336145490) := by
  rw [show 2560=2304+256 from rfl,moments_add,sourceSum2304,sourceChunk2304]
  decide +kernel
private theorem sourceChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 120 (2560+d))=(30848, 82903936, 86930992848000, 233803514928295680) := by decide +kernel
private theorem sourceSum2816 : moments 1048575 120 2816=(332128, 477319076, 500504830417520, 939988776264441170) := by
  rw [show 2816=2560+256 from rfl,moments_add,sourceSum2560,sourceChunk2560]
  decide +kernel
private theorem sourceChunk2816 : (∑ d∈Finset.range 256,momentsAt 1048575 120 (2816+d))=(30848, 90801024, 95211681897600, 280432040135028480) := by decide +kernel
private theorem sourceSum3072 : moments 1048575 120 3072=(362976, 568120100, 595716512315120, 1220420816399469650) := by
  rw [show 3072=2816+256 from rfl,moments_add,sourceSum2816,sourceChunk2816]
  decide +kernel
private theorem sourceChunk3072 : (∑ d∈Finset.range 256,momentsAt 1048575 120 (3072+d))=(30848, 98698112, 103492370947200, 331300278135156480) := by decide +kernel
private theorem sourceSum3328 : moments 1048575 120 3328=(393824, 666818212, 699208883262320, 1551721094534626130) := by
  rw [show 3328=3072+256 from rfl,moments_add,sourceSum3072,sourceChunk3072]
  decide +kernel
private theorem sourceChunk3328 : (∑ d∈Finset.range 256,momentsAt 1048575 120 (3328+d))=(30848, 106595200, 111773059996800, 386408228928679680) := by decide +kernel
private theorem sourceSum3584 : moments 1048575 120 3584=(424672, 773413412, 810981943259120, 1938129323463305810) := by
  rw [show 3584=3328+256 from rfl,moments_add,sourceSum3328,sourceChunk3328]
  decide +kernel
private theorem sourceChunk3584 : (∑ d∈Finset.range 256,momentsAt 1048575 120 (3584+d))=(30848, 114492288, 120053749046400, 445755892515598080) := by decide +kernel
private theorem sourceSum3840 : moments 1048575 120 3840=(455520, 887905700, 931035692305520, 2383885215978903890) := by
  rw [show 3840=3584+256 from rfl,moments_add,sourceSum3584,sourceChunk3584]
  decide +kernel
private theorem sourceChunk3840 : (∑ d∈Finset.range 256,momentsAt 1048575 120 (3840+d))=(30848, 122389376, 128334438096000, 509343268895911680) := by decide +kernel
private theorem sourceSum4096 : moments 1048575 120 4096=(486368, 1010295076, 1059370130401520, 2893228484874815570) := by
  rw [show 4096=3840+256 from rfl,moments_add,sourceSum3840,sourceChunk3840]
  decide +kernel
private theorem sourceChunk4096 : (∑ d∈Finset.range 143,momentsAt 1048575 120 (4096+d))=(17232, 71805744, 75293706985140, 313779668445507780) := by decide +kernel
private theorem sourceSum4239 : moments 1048575 120 4239=(503600, 1082100820, 1134663837386660, 3207008153320323350) := by
  rw [show 4239=4096+143 from rfl,moments_add,sourceSum4096,sourceChunk4096]
  decide +kernel
private theorem sourceMoments : moments 1048575 120 4239=(503600, 1082100820, 1134663837386660, 3207008153320323350) := sourceSum4239
private theorem cofactorChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 119 (0+d))=(23512, 3623244, 3799241826372, 679443824929494) := by decide +kernel
private theorem cofactorSum256 : moments 1048575 119 256=(23512, 3623244, 3799241826372, 679443824929494) := by
  simpa only [zero_add,moments] using cofactorChunk0
private theorem cofactorChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 119 (256+d))=(30592, 11732096, 12301980750592, 4893021366521216) := by decide +kernel
private theorem cofactorSum512 : moments 1048575 119 512=(54104, 15355340, 16101222576964, 5572465191450710) := by
  rw [show 512=256+256 from rfl,moments_add,cofactorSum256,cofactorChunk256]
  decide +kernel
private theorem cofactorChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 119 (512+d))=(30592, 19563648, 20513950388992, 13293900202282368) := by decide +kernel
private theorem cofactorSum768 : moments 1048575 119 768=(84696, 34918988, 36615172965956, 18866365393733078) := by
  rw [show 768=512+256 from rfl,moments_add,cofactorSum512,cofactorChunk512]
  decide +kernel
private theorem cofactorChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 119 (768+d))=(30592, 27395200, 28725920027392, 25899307492904320) := by decide +kernel
private theorem cofactorSum1024 : moments 1048575 119 1024=(115288, 62314188, 65341092993348, 44765672886637398) := by
  rw [show 1024=768+256 from rfl,moments_add,cofactorSum768,cofactorChunk768]
  decide +kernel
private theorem cofactorChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 119 (1024+d))=(30592, 35226752, 36937889665792, 42709243238387072) := by decide +kernel
private theorem cofactorSum1280 : moments 1048575 119 1280=(145880, 97540940, 102278982659140, 87474916125024470) := by
  rw [show 1280=1024+256 from rfl,moments_add,cofactorSum1024,cofactorChunk1024]
  decide +kernel
private theorem cofactorChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 119 (1280+d))=(30592, 43058304, 45149859304192, 63723707438730624) := by decide +kernel
private theorem cofactorSum1536 : moments 1048575 119 1536=(176472, 140599244, 147428841963332, 151198623563755094) := by
  rw [show 1536=1280+256 from rfl,moments_add,cofactorSum1280,cofactorChunk1280]
  decide +kernel
private theorem cofactorChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 119 (1536+d))=(30592, 50889856, 53361828942592, 88942700093934976) := by decide +kernel
private theorem cofactorSum1792 : moments 1048575 119 1792=(207064, 191489100, 200790670905924, 240141323657690070) := by
  rw [show 1792=1536+256 from rfl,moments_add,cofactorSum1536,cofactorChunk1536]
  decide +kernel
private theorem cofactorChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 119 (1792+d))=(30592, 58721408, 61573798580992, 118366221204000128) := by decide +kernel
private theorem cofactorSum2048 : moments 1048575 119 2048=(237656, 250210508, 262364469486916, 358507544861690198) := by
  rw [show 2048=1792+256 from rfl,moments_add,cofactorSum1792,cofactorChunk1792]
  decide +kernel
private theorem cofactorChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 119 (2048+d))=(30592, 66552960, 69785768219392, 151994270768926080) := by decide +kernel
private theorem cofactorSum2304 : moments 1048575 119 2304=(268248, 316763468, 332150237706308, 510501815630616278) := by
  rw [show 2304=2048+256 from rfl,moments_add,cofactorSum2048,cofactorChunk2048]
  decide +kernel
private theorem cofactorChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 119 (2304+d))=(30592, 74384512, 77997737857792, 189826848788712832) := by decide +kernel
private theorem cofactorSum2560 : moments 1048575 119 2560=(298840, 391147980, 410147975564100, 700328664419329110) := by
  rw [show 2560=2304+256 from rfl,moments_add,cofactorSum2304,cofactorChunk2304]
  decide +kernel
private theorem cofactorChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 119 (2560+d))=(30592, 82216064, 86209707496192, 231863955263360384) := by decide +kernel
private theorem cofactorSum2816 : moments 1048575 119 2816=(329432, 473364044, 496357683060292, 932192619682689494) := by
  rw [show 2816=2560+256 from rfl,moments_add,cofactorSum2560,cofactorChunk2560]
  decide +kernel
private theorem cofactorChunk2816 : (∑ d∈Finset.range 256,momentsAt 1048575 119 (2816+d))=(30592, 90047616, 94421677134592, 278105590192868736) := by decide +kernel
private theorem cofactorSum3072 : moments 1048575 119 3072=(360024, 563411660, 590779360194884, 1210298209875558230) := by
  rw [show 3072=2816+256 from rfl,moments_add,cofactorSum2816,cofactorChunk2816]
  decide +kernel
private theorem cofactorChunk3072 : (∑ d∈Finset.range 256,momentsAt 1048575 119 (3072+d))=(30592, 97879168, 102633646772992, 328551753577237888) := by decide +kernel
private theorem cofactorSum3328 : moments 1048575 119 3328=(390616, 661290828, 693413006967876, 1538849963452796118) := by
  rw [show 3328=3072+256 from rfl,moments_add,cofactorSum3072,cofactorChunk3072]
  decide +kernel
private theorem cofactorChunk3328 : (∑ d∈Finset.range 256,momentsAt 1048575 119 (3328+d))=(30592, 105710720, 110845616411392, 383202445416467840) := by decide +kernel
private theorem cofactorSum3584 : moments 1048575 119 3584=(421208, 767001548, 804258623379268, 1922052408869263958) := by
  rw [show 3584=3328+256 from rfl,moments_add,cofactorSum3328,cofactorChunk3328]
  decide +kernel
private theorem cofactorChunk3584 : (∑ d∈Finset.range 256,momentsAt 1048575 119 (3584+d))=(30592, 113542272, 119057586049792, 442057665710558592) := by decide +kernel
private theorem cofactorSum3840 : moments 1048575 119 3840=(451800, 880543820, 923316209429060, 2364110074579822550) := by
  rw [show 3840=3584+256 from rfl,moments_add,cofactorSum3584,cofactorChunk3584]
  decide +kernel
private theorem cofactorChunk3840 : (∑ d∈Finset.range 256,momentsAt 1048575 119 (3840+d))=(30592, 121373824, 127269555688192, 505117414459510144) := by decide +kernel
private theorem cofactorSum4096 : moments 1048575 119 4096=(482392, 1001917644, 1050585765117252, 2869227489039332694) := by
  rw [show 4096=3840+256 from rfl,moments_add,cofactorSum3840,cofactorChunk3840]
  decide +kernel
private theorem cofactorChunk4096 : (∑ d∈Finset.range 138,momentsAt 1048575 119 (4096+d))=(16491, 68676804, 72012778777191, 299924808914744664) := by decide +kernel
private theorem cofactorSum4234 : moments 1048575 119 4234=(498883, 1070594448, 1122598543894443, 3169152297954077358) := by
  rw [show 4234=4096+138 from rfl,moments_add,cofactorSum4096,cofactorChunk4096]
  decide +kernel
private theorem cofactorMoments : moments 1048575 119 4234=(498883, 1070594448, 1122598543894443, 3169152297954077358) := cofactorSum4234

private theorem local_1498_119 : rankKerD 1498 119=257922609 ∧ localMoment 1498 119=267819724312 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1499_119 : rankKerD 1499 119=258273730 ∧ localMoment 1499 119=268356406430 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1500_119 : rankKerD 1500 119=258625090 ∧ localMoment 1500 119=268893805070 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1500_120 : rankKerD 1500 120=260703730 ∧ localMoment 1500 120=271144264910 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2059_119 : rankKerD 2059 119=492443610 ∧ localMoment 2059 119=695440364990 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2062_120 : rankKerD 2062 120=497913533 ∧ localMoment 2062 120=704329920232 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private def sourcePart (q : ℕ) (W : ℤ) : ℤ :=
  (W+1)*((100000000*(q:ℤ)+1)*503600-q*1082100820)-
    ((100000000*(q:ℤ)+1)*1134663837386660-q*3207008153320323350)

private def cofactorPart (q H : ℕ) (W WF : ℤ) : ℤ :=
  (W-WF+2)*((100000000*(q:ℤ)-H+1)*498883-q*1070594448)-
    ((100000000*(q:ℤ)-H+1)*1122598543894443-q*3169152297954077358)

/-- A lower bound on twice the exact quotient dimension surplus. -/
def margin (q H : ℕ) (WF n₀ n₁ n₃ : ℤ) : ℤ :=
  let W := 4445120999+1124*n₃
  sourcePart q W-cofactorPart q H W WF-
    2*groupedCost 1500 120 562 q (100000000*q) H n₀ n₁ n₃

private theorem margin_affine (q H : ℕ)
    (lo : 5*q≤H) (hi : H≤106*q) (qp : 0<q) (WF n₀ n₁ n₃ : ℤ)
    (a : 0<margin q (5*q) WF n₀ n₁ n₃) (b : 0<margin q (106*q) WF n₀ n₁ n₃) :
    0<margin q H WF n₀ n₁ n₃ := by
  have eq : 101*(q:ℤ)*margin q H WF n₀ n₁ n₃=
      (106*(q:ℤ)-H)*margin q (5*q) WF n₀ n₁ n₃+
      ((H:ℤ)-5*q)*margin q (106*q) WF n₀ n₁ n₃ := by
    unfold margin sourcePart cofactorPart groupedCost localCost
    push_cast
    ring
  by_contra! fail
  have z0 : 0≤106*(q:ℤ)-H := by omega
  have z1 : 0≤(H:ℤ)-5*q := by omega
  have no := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤101*(q:ℤ)) fail
  rcases (show 0<106*(q:ℤ)-H ∨ 0<(H:ℤ)-5*q by omega) with h|h
  · have a' := mul_pos h a
    have b' := mul_nonneg z1 b.le
    omega
  · have a' := mul_nonneg z0 a.le
    have b' := mul_pos h b
    omega

private theorem high_weight_arith (q H wf c3 : ℕ) (hq : q = 1 ∨ q = 2)
    (hH : H ≤ 106 * q) (wcap : wf ≤ 5872020) :
    let W := weight 1500 562 c3
    let T := 100000000 * q
    H ≤ T ∧ q * (120 + 2 * (1500 + 562)) ≤ T - H + 1 ∧ wf ≤ W ∧
      wY * 4238 ≤ W ∧ wY * (4238 - 5) ≤ W - wf ∧
      q * 4238 ≤ T + 1 ∧ q * (4238 - 5) ≤ T - H + 1 ∧
      (W : ℤ) = 4445120999 + 1124 * (c3 : ℤ) := by
  dsimp only [weight, wY]
  have hpos : 1 ≤ 2 * (1500 * 1481707 + 562 * c3) := by omega
  rcases hq with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩ <;>
    (rw [Nat.cast_sub hpos]; push_cast; ring)

private theorem surplus_of_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hH : mixed q f.F≤106*q) (wcap : f.WF≤5872020)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3)) :
    Surplus f 1500 120 562 4238 (100000000*q) := by
  let W := weight 1500 562 (three f).card
  let H := mixed q f.F
  let T := 100000000*q
  have h3 : (three f).card = count f.k 3 := by
    unfold three count
    congr 1
  obtain ⟨ht, loc, hw, sw, cw, st, ct, wc0⟩ := high_weight_arith q H f.WF (three f).card hq hH wcap
  have hw' : f.WF ≤ W := hw
  have ht' : H ≤ T := ht
  have wc : (W:ℤ)=4445120999+1124*(count f.k 3:ℤ) := by
    rw [← h3]
    exact wc0
  have se := dimension_eq_moments 1048575 W 120 q T 4238 1 (by decide) (by decide) sw st
  have ce := dimension_eq_moments 1048575 (W-f.WF) 119 q (T-H) 4233 2 (by decide) (by decide) cw ct
  dsimp only at se ce
  rw [sourceMoments] at se
  rw [cofactorMoments] at ce
  dsimp only at se ce
  zify [hw',ht'] at se ce
  have sl : (linearDimension wY W 120 q T 4238 1:ℤ)=sourcePart q W := by
    unfold sourcePart
    change (linearDimension 1048575 W 120 q (100000000*q) 4238 1:ℤ) = _
    dsimp only [T] at se
    push_cast at se
    linear_combination se
  have cl : (linearDimension wY (W-f.WF) 119 q (T-H) 4233 2:ℤ)=cofactorPart q H W f.WF := by
    unfold cofactorPart
    change (linearDimension 1048575 (W-f.WF) 119 q (100000000*q - H) 4233 2:ℤ) = _
    dsimp only [T] at ce
    push_cast at ce
    linear_combination ce
  apply surplus_of_linear f 1500 120 562 4238 T kcap ht loc sw cw
  dsimp only
  rw [sl,cl,wc]
  unfold margin at positive
  linarith only [positive]

attribute [local irreducible] rankKerD localMoment

private theorem encoded (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool) (WF n₀ n₁ n₃ : ℤ) :
    margin q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃=
      if q=1 then
        if upper=false then -276251800921741845132+49887227410020*WF+140494046218636*n₀+70223123826796*n₁-7570944696086*n₃
        else -276250468638233186428+49887177022837*WF+140493904317474*n₀+70223052900354*n₁-7561682744596*n₃
      else
        if upper=false then -552503599080958521380+99774454321157*WF+280988091032310*n₀+140446246951350*n₁-15141889316476*n₃
        else -552500934513941203972+99774353546791*WF+280987807229986*n₀+140446105098466*n₁-15123365413496*n₃
    := by
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [margin,sourcePart,cofactorPart,groupedCost,localCost,
      local_1498_119.1, local_1498_119.2, local_1499_119.1, local_1499_119.2, local_1500_119.1, local_1500_119.2, local_1500_120.1, local_1500_120.2, local_2059_119.1, local_2059_119.2, local_2062_120.1, local_2062_120.2] <;> ring

private def witness (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,17,7176547351,45,6211,426921,175971061,8251939445,0,0⟩ else ⟨true,17,3799348598,85,6216,426916,175973098,8251939445,0,0⟩

theorem price (q : ℕ) (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 1500 4718 5046233555 2516520 q (100012720*q) (40000000000000000*q) (witness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem pay {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3) (hH : mixed q f.F≤106*q)
    (wcap : f.WF≤5872020) (ncap : (three f).card≤19839)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3))
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481707≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤40000000000000000*q := by
  have wt : weight 1500 562 (three f).card+120*(f.WF-(wY-1))≤5046233555 := by
    unfold weight
    norm_num [wY]
    omega
  have ht : 100000000*q+120*mixed q f.F≤100012720*q := by omega
  exact labels_of_surplus hq f 1500 120 562 4238 (100000000*q) 5046233555 (100012720*q) 20971 (40000000000000000*q) (witness q)
    (by decide) (by decide) (hH.trans (Nat.mul_le_mul_right q (by decide))) kcap
    (surplus_of_margin hq f kcap hH wcap positive) wt ht (price q hq) S P Az deg van many agree bad forced gap

/-- The order-three-boosted ticket removes the high-weight part of the native shell. -/
theorem labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hlo : 5*q≤mixed q f.F) (hhi : mixed q f.F≤106*q)
    (ncap : (three f).card≤19839) (low : 5540541≤f.WF) (high : f.WF≤5872020)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481707≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤40000000000000000*q := by
  have fp (upper : Bool) :
      0<margin q ((if upper then 106 else 5)*q) f.WF (count f.k 0) (count f.k 1) (count f.k 3) := by
    rw [encoded q hq upper]
    have wl : (5540541:ℤ)≤f.WF := by exact_mod_cast low
    have h3 : (three f).card = count f.k 3 := by
      unfold three count
      congr 1
    have n3 : (count f.k 3:ℤ)≤19839 := by exact_mod_cast (h3 ▸ ncap)
    have n0 : 0≤(count f.k 0:ℤ) := by positivity
    have n1 : 0≤(count f.k 1:ℤ) := by positivity
    rcases hq with rfl|rfl <;> cases upper <;>
      simp only [ite_true, ite_false, show (2:ℕ) ≠ 1 by decide, show (true = false) ↔ False by decide] <;>
      linarith only [wl,n3,n0,n1]
  exact pay hq f kcap hhi high ncap
    (margin_affine q _ hlo hhi (by omega) _ _ _ _ (fp false) (fp true))
    S P Az deg van many agree bad forced gap

/-- Scalar list bound for the high-weight native shell (`5540541 ≤ f.WF ≤ 5872020`). -/
theorem scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = B6401FactorBound.cLiftZ F₀)
    (kcap : ∀ i, f.k i ≤ 3)
    (hlo : 5 * 1 ≤ mixed 1 f.F) (hhi : mixed 1 f.F ≤ 106 * 1)
    (ncap : (three f).card ≤ 19839) (low : 5540541 ≤ f.WF) (high : f.WF ≤ 5872020)
    (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481707 ≤ (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i).card)
    (forced : ∀ P ∈ S, three f ⊆ Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i) :
    S.card ≤ 4718 := by
  classical
  have fp (upper : Bool) :
      0 < margin 1 ((if upper then 106 else 5) * 1) f.WF (count f.k 0) (count f.k 1) (count f.k 3) := by
    rw [encoded 1 (Or.inl rfl) upper]
    have wl : (5540541 : ℤ) ≤ f.WF := by exact_mod_cast low
    have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
    have n3 : (count f.k 3 : ℤ) ≤ 19839 := by exact_mod_cast (h3 ▸ ncap)
    have n0 : 0 ≤ (count f.k 0 : ℤ) := by positivity
    have n1 : 0 ≤ (count f.k 1 : ℤ) := by positivity
    cases upper <;> simp only [ite_true, ite_false, show (true = false) ↔ False by decide] <;>
      linarith only [wl, n3, n0, n1]
  have surp : Surplus f 1500 120 562 4238 (100000000 * 1) :=
    surplus_of_margin (Or.inl rfl) f kcap hhi high (margin_affine 1 _ hlo hhi (by decide) _ _ _ _ (fp false) (fp true))
  let H := mixed 1 f.F
  let W := weight 1500 562 (three f).card
  have hT : H ≤ 100000000 * 1 := hhi.trans (by decide)
  have budget := surp
  unfold Surplus at budget
  rw [← f.fw] at budget
  obtain ⟨Q, E, qn, qd, exc, zcap, _, _, roots⟩ := B6407MixedTotal.regular_capture_cleared
    (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 120) (q := 1) (T := 100000000 * 1) (H := H) (J := 4238)
    (by decide) (by decide) hT BinaryIRSProfile.domain (B6407HybridP64.linePow u (fun _ => 0) 1)
    (B6407HybridP64.linePow_natDegree_le u (fun _ => 0) 1) f.k (depth f 1500 562) (fun _ => 0)
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 1500 0 562 1481707 (by decide) (by decide)
    (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun i => by simp [depth]) (fun i => by simp) (by simp [W, weight])
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => r.elim0) (fun r => r.elim0) (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using budget)
  simp only [Fintype.card_fin, zero_mul] at exc
  have emp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
  have ht : 100000000 * 1 + 120 * H ≤ 100012720 := by omega
  have hroom : (∅ : Finset K).card + 100012720 < Fintype.card K := by
    rw [Finset.card_empty, zero_add, BF64.card_ext3]; decide
  exact ((B6402ScalarEquation.count Q qn 100012720 (fun j a => (zcap j a).trans ht) ∅ hroom S fun z _ P hP => by
    have hvan : evalContact (evalZContact f.F z) P = 0 := by
      rw [lift, B6401FactorBound.evalZContact_cLiftZ]; exact onF P hP
    exact roots z (by simp [emp]) P (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i)
      (deg P hP) hvan (fun i => by rw [B6407HybridP64.eval_linePow]; simp) (many P hP) (forced P hP)).trans qd).trans (by decide)

end ProximityPrize.SubmissionBinaryLower.B6410HighWeight
