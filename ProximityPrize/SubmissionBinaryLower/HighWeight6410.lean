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
private theorem sourceChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 110 (0+d))=(22238, 3387866, 3552430485835, 631609296921185) := by decide +kernel
private theorem sourceSum256 : moments 1048575 110 256=(22238, 3387866, 3552430485835, 631609296921185) := by
  simpa only [zero_add,moments] using sourceChunk0
private theorem sourceChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 110 (256+d))=(28288, 10848384, 11375342704000, 4524410277594240) := by decide +kernel
private theorem sourceSum512 : moments 1048575 110 512=(50526, 14236250, 14927773189835, 5156019574515425) := by
  rw [show 512=256+256 from rfl,moments_add,sourceSum256,sourceChunk256]
  decide +kernel
private theorem sourceChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 110 (512+d))=(28288, 18090112, 18968837641600, 12292520842560640) := by decide +kernel
private theorem sourceSum768 : moments 1048575 110 768=(78814, 32326362, 33896610831435, 17448540417076065) := by
  rw [show 768=512+256 from rfl,moments_add,sourceSum512,sourceChunk512]
  decide +kernel
private theorem sourceChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 110 (768+d))=(28288, 25331840, 26562332579200, 23948500815578240) := by decide +kernel
private theorem sourceSum1024 : moments 1048575 110 1024=(107102, 57658202, 60458943410635, 41397041232654305) := by
  rw [show 1024=768+256 from rfl,moments_add,sourceSum768,sourceChunk768]
  decide +kernel
private theorem sourceChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 110 (1024+d))=(28288, 32573568, 34155827516800, 39492350196647040) := by decide +kernel
private theorem sourceSum1280 : moments 1048575 110 1280=(135390, 90231770, 94614770927435, 80889391429301345) := by
  rw [show 1280=1024+256 from rfl,moments_add,sourceSum1024,sourceChunk1024]
  decide +kernel
private theorem sourceChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 110 (1280+d))=(28288, 39815296, 41749322454400, 58924068985767040) := by decide +kernel
private theorem sourceSum1536 : moments 1048575 110 1536=(163678, 130047066, 136364093381835, 139813460415068385) := by
  rw [show 1536=1280+256 from rfl,moments_add,sourceSum1280,sourceChunk1280]
  decide +kernel
private theorem sourceChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 110 (1536+d))=(28288, 47057024, 49342817392000, 82243657182938240) := by decide +kernel
private theorem sourceSum1792 : moments 1048575 110 1792=(191966, 177104090, 185706910773835, 222057117598006625) := by
  rw [show 1792=1536+256 from rfl,moments_add,sourceSum1536,sourceChunk1536]
  decide +kernel
private theorem sourceChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 110 (1792+d))=(28288, 54298752, 56936312329600, 109451114788160640) := by decide +kernel
private theorem sourceSum2048 : moments 1048575 110 2048=(220254, 231402842, 242643223103435, 331508232386167265) := by
  rw [show 2048=1792+256 from rfl,moments_add,sourceSum1792,sourceChunk1792]
  decide +kernel
private theorem sourceChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 110 (2048+d))=(28288, 61540480, 64529807267200, 140546441801434240) := by decide +kernel
private theorem sourceSum2304 : moments 1048575 110 2304=(248542, 292943322, 307173030370635, 472054674187601505) := by
  rw [show 2304=2048+256 from rfl,moments_add,sourceSum2048,sourceChunk2048]
  decide +kernel
private theorem sourceChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 110 (2304+d))=(28288, 68782208, 72123302204800, 175529638222759040) := by decide +kernel
private theorem sourceSum2560 : moments 1048575 110 2560=(276830, 361725530, 379296332575435, 647584312410360545) := by
  rw [show 2560=2304+256 from rfl,moments_add,sourceSum2304,sourceChunk2304]
  decide +kernel
private theorem sourceChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 110 (2560+d))=(28288, 76023936, 79716797142400, 214400704052135040) := by decide +kernel
private theorem sourceSum2816 : moments 1048575 110 2816=(305118, 437749466, 459013129717835, 861985016462495585) := by
  rw [show 2816=2560+256 from rfl,moments_add,sourceSum2560,sourceChunk2560]
  decide +kernel
private theorem sourceChunk2816 : (∑ d∈Finset.range 256,momentsAt 1048575 110 (2816+d))=(28288, 83265664, 87310292080000, 257159639289562240) := by decide +kernel
private theorem sourceSum3072 : moments 1048575 110 3072=(333406, 521015130, 546323421797835, 1119144655752057825) := by
  rw [show 3072=2816+256 from rfl,moments_add,sourceSum2816,sourceChunk2816]
  decide +kernel
private theorem sourceChunk3072 : (∑ d∈Finset.range 256,momentsAt 1048575 110 (3072+d))=(28288, 90507392, 94903787017600, 303806443935040640) := by decide +kernel
private theorem sourceSum3328 : moments 1048575 110 3328=(361694, 611522522, 641227208815435, 1422951099687098465) := by
  rw [show 3328=3072+256 from rfl,moments_add,sourceSum3072,sourceChunk3072]
  decide +kernel
private theorem sourceChunk3328 : (∑ d∈Finset.range 256,momentsAt 1048575 110 (3328+d))=(28288, 97749120, 102497281955200, 354341117988570240) := by decide +kernel
private theorem sourceSum3584 : moments 1048575 110 3584=(389982, 709271642, 743724490770635, 1777292217675668705) := by
  rw [show 3584=3328+256 from rfl,moments_add,sourceSum3328,sourceChunk3328]
  decide +kernel
private theorem sourceChunk3584 : (∑ d∈Finset.range 256,momentsAt 1048575 110 (3584+d))=(28288, 104990848, 110090776892800, 408763661450151040) := by decide +kernel
private theorem sourceSum3840 : moments 1048575 110 3840=(418270, 814262490, 853815267663435, 2186055879125819745) := by
  rw [show 3840=3584+256 from rfl,moments_add,sourceSum3584,sourceChunk3584]
  decide +kernel
private theorem sourceChunk3840 : (∑ d∈Finset.range 256,momentsAt 1048575 110 (3840+d))=(28288, 112232576, 117684271830400, 467074074319783040) := by decide +kernel
private theorem sourceSum4096 : moments 1048575 110 4096=(446558, 926495066, 971499539493835, 2653129953445602785) := by
  rw [show 4096=3840+256 from rfl,moments_add,sourceSum3840,sourceChunk3840]
  decide +kernel
private theorem sourceChunk4096 : (∑ d∈Finset.range 143,momentsAt 1048575 110 (4096+d))=(15802, 65846934, 69045447953845, 287740617978427515) := by decide +kernel
private theorem sourceSum4239 : moments 1048575 110 4239=(462360, 992342000, 1040544987447680, 2940870571424030300) := by
  rw [show 4239=4096+143 from rfl,moments_add,sourceSum4096,sourceChunk4096]
  decide +kernel
private theorem sourceMoments : moments 1048575 110 4239=(462360, 992342000, 1040544987447680, 2940870571424030300) := sourceSum4239
private theorem cofactorChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 109 (0+d))=(22092, 3361294, 3524567766922, 626266390775819) := by decide +kernel
private theorem cofactorSum256 : moments 1048575 109 256=(22092, 3361294, 3524567766922, 626266390775819) := by
  simpa only [zero_add,moments] using cofactorChunk0
private theorem cofactorChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 109 (256+d))=(28032, 10750336, 11272532050432, 4483567872650496) := by decide +kernel
private theorem cofactorSum512 : moments 1048575 109 512=(50124, 14111630, 14797099817354, 5109834263426315) := by
  rw [show 512=256+256 from rfl,moments_add,cofactorSum256,cofactorChunk256]
  decide +kernel
private theorem cofactorChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 109 (512+d))=(28032, 17926528, 18797307576832, 12181447206546688) := by decide +kernel
private theorem cofactorSum768 : moments 1048575 109 768=(78156, 32038158, 33594407394186, 17291281469973003) := by
  rw [show 768=512+256 from rfl,moments_add,cofactorSum512,cofactorChunk512]
  decide +kernel
private theorem cofactorChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 109 (768+d))=(28032, 25102720, 26322083103232, 23732011609959680) := by decide +kernel
private theorem cofactorSum1024 : moments 1048575 109 1024=(106188, 57140878, 59916490497418, 41023293079932683) := by
  rw [show 1024=768+256 from rfl,moments_add,cofactorSum768,cofactorChunk768]
  decide +kernel
private theorem cofactorChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 109 (1024+d))=(28032, 32278912, 33846858629632, 39135261082889472) := by decide +kernel
private theorem cofactorSum1280 : moments 1048575 109 1280=(134220, 89419790, 93763349127050, 80158554162822155) := by
  rw [show 1280=1024+256 from rfl,moments_add,cofactorSum1024,cofactorChunk1024]
  decide +kernel
private theorem cofactorChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 109 (1280+d))=(28032, 39455104, 41371634156032, 58391195625336064) := by decide +kernel
private theorem cofactorSum1536 : moments 1048575 109 1536=(162252, 128874894, 135134983283082, 138549749788158219) := by
  rw [show 1536=1280+256 from rfl,moments_add,cofactorSum1280,cofactorChunk1280]
  decide +kernel
private theorem cofactorChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 109 (1536+d))=(28032, 46631296, 48896409682432, 81499815237299456) := by decide +kernel
private theorem cofactorSum1792 : moments 1048575 109 1792=(190284, 175506190, 184031392965514, 220049565025457675) := by
  rw [show 1792=1536+256 from rfl,moments_add,cofactorSum1536,cofactorChunk1536]
  decide +kernel
private theorem cofactorChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 109 (1792+d))=(28032, 53807488, 56421185208832, 108461119918779648) := by decide +kernel
private theorem cofactorSum2048 : moments 1048575 109 2048=(218316, 229313678, 240452578174346, 328510684944237323) := by
  rw [show 2048=1792+256 from rfl,moments_add,cofactorSum1792,cofactorChunk1792]
  decide +kernel
private theorem cofactorChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 109 (2048+d))=(28032, 60983680, 63945960735232, 139275109669776640) := by decide +kernel
private theorem cofactorSum2304 : moments 1048575 109 2304=(246348, 290297358, 304398538909578, 467785794614013963) := by
  rw [show 2304=2048+256 from rfl,moments_add,cofactorSum2048,cofactorChunk2048]
  decide +kernel
private theorem cofactorChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 109 (2304+d))=(28032, 68159872, 71470736261632, 173941784490290432) := by decide +kernel
private theorem cofactorSum2560 : moments 1048575 109 2560=(274380, 358457230, 375869275171210, 641727579104304395) := by
  rw [show 2560=2304+256 from rfl,moments_add,cofactorSum2304,cofactorChunk2304]
  decide +kernel
private theorem cofactorChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 109 (2560+d))=(28032, 75336064, 78995511788032, 212461144380321024) := by decide +kernel
private theorem cofactorSum2816 : moments 1048575 109 2816=(302412, 433793294, 454864786959242, 854188723484625419) := by
  rw [show 2816=2560+256 from rfl,moments_add,cofactorSum2560,cofactorChunk2560]
  decide +kernel
private theorem cofactorChunk2816 : (∑ d∈Finset.range 256,momentsAt 1048575 109 (2816+d))=(28032, 82512256, 86520287314432, 254833189339868416) := by decide +kernel
private theorem cofactorSum3072 : moments 1048575 109 3072=(330444, 516305550, 541385074273674, 1109021912824493835) := by
  rw [show 3072=2816+256 from rfl,moments_add,cofactorSum2816,cofactorChunk2816]
  decide +kernel
private theorem cofactorChunk3072 : (∑ d∈Finset.range 256,momentsAt 1048575 109 (3072+d))=(28032, 89688448, 94045062840832, 301057919368932608) := by decide +kernel
private theorem cofactorSum3328 : moments 1048575 109 3328=(358476, 605993998, 635430137114506, 1410079832193426443) := by
  rw [show 3328=3072+256 from rfl,moments_add,cofactorSum3072,cofactorChunk3072]
  decide +kernel
private theorem cofactorChunk3328 : (∑ d∈Finset.range 256,momentsAt 1048575 109 (3328+d))=(28032, 96864640, 101569838367232, 351135334467513600) := by decide +kernel
private theorem cofactorSum3584 : moments 1048575 109 3584=(386508, 702858638, 736999975481738, 1761215166660940043) := by
  rw [show 3584=3328+256 from rfl,moments_add,cofactorSum3328,cofactorChunk3328]
  decide +kernel
private theorem cofactorChunk3584 : (∑ d∈Finset.range 256,momentsAt 1048575 109 (3584+d))=(28032, 104040832, 109094613893632, 405065434635611392) := by decide +kernel
private theorem cofactorSum3840 : moments 1048575 109 3840=(414540, 806899470, 846094589375370, 2166280601296551435) := by
  rw [show 3840=3584+256 from rfl,moments_add,cofactorSum3584,cofactorChunk3584]
  decide +kernel
private theorem cofactorChunk3840 : (∑ d∈Finset.range 256,momentsAt 1048575 109 (3840+d))=(28032, 111217024, 116619389420032, 462848219873225984) := by decide +kernel
private theorem cofactorSum4096 : moments 1048575 109 4096=(442572, 918116494, 962713978795402, 2629128821169777419) := by
  rw [show 4096=3840+256 from rfl,moments_add,cofactorSum3840,cofactorChunk3840]
  decide +kernel
private theorem cofactorChunk4096 : (∑ d∈Finset.range 138,momentsAt 1048575 109 (4096+d))=(15111, 62929794, 65986607923761, 274826524074057399) := by decide +kernel
private theorem cofactorSum4234 : moments 1048575 109 4234=(457683, 981046288, 1028700586719163, 2903955345243834818) := by
  rw [show 4234=4096+138 from rfl,moments_add,cofactorSum4096,cofactorChunk4096]
  decide +kernel
private theorem cofactorMoments : moments 1048575 109 4234=(457683, 981046288, 1028700586719163, 2903955345243834818) := cofactorSum4234
private theorem local_1498_109 : rankKerD 1498 109=237117779 ∧ localMoment 1498 109=245405457757 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1499_109 : rankKerD 1499 109=237440065 ∧ localMoment 1499 109=245897228690 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1500_109 : rankKerD 1500 109=237762570 ∧ localMoment 1500 109=246389656185 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1500_110 : rankKerD 1500 110=239855065 ∧ localMoment 1500 110=248640036005 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2062_109 : rankKerD 2062 109=453656837 ∧ localMoment 2062 109=640031054293 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_2065_110 : rankKerD 2065 110=459040035 ∧ localMoment 2065 110=648699457750 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private def sourcePart (q : ℕ) (W : ℤ) : ℤ :=
  (W+1)*((100000000*(q:ℤ)+1)*462360-q*992342000)-
    ((100000000*(q:ℤ)+1)*1040544987447680-q*2940870571424030300)

private def cofactorPart (q H : ℕ) (W WF : ℤ) : ℤ :=
  (W-WF+2)*((100000000*(q:ℤ)-H+1)*457683-q*981046288)-
    ((100000000*(q:ℤ)-H+1)*1028700586719163-q*2903955345243834818)

/-- A lower bound on twice the exact quotient dimension surplus. -/
def margin (q H : ℕ) (WF n₀ n₁ n₃ : ℤ) : ℤ :=
  let W := 4444637999+1130*n₃
  sourcePart q W-cofactorPart q H W WF-
    2*groupedCost 1500 110 565 q (100000000*q) H n₀ n₁ n₃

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
    let W := weight 1500 565 c3
    let T := 100000000 * q
    H ≤ T ∧ q * (110 + 2 * (1500 + 565)) ≤ T - H + 1 ∧ wf ≤ W ∧
      wY * 4238 ≤ W ∧ wY * (4238 - 5) ≤ W - wf ∧
      q * 4238 ≤ T + 1 ∧ q * (4238 - 5) ≤ T - H + 1 ∧
      (W : ℤ) = 4444637999 + 1130 * (c3 : ℤ) := by
  dsimp only [weight, wY]
  have hpos : 1 ≤ 2 * (1500 * 1481546 + 565 * c3) := by omega
  rcases hq with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩ <;>
    (rw [Nat.cast_sub hpos]; push_cast; ring)

private theorem surplus_of_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hH : mixed q f.F≤106*q) (wcap : f.WF≤5872020)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3)) :
    Surplus f 1500 110 565 4238 (100000000*q) := by
  let W := weight 1500 565 (three f).card
  let H := mixed q f.F
  let T := 100000000*q
  have h3 : (three f).card = count f.k 3 := by
    unfold three count
    congr 1
  obtain ⟨ht, loc, hw, sw, cw, st, ct, wc0⟩ := high_weight_arith q H f.WF (three f).card hq hH wcap
  have hw' : f.WF ≤ W := hw
  have ht' : H ≤ T := ht
  have wc : (W:ℤ)=4444637999+1130*(count f.k 3:ℤ) := by
    rw [← h3]
    exact wc0
  have se := dimension_eq_moments 1048575 W 110 q T 4238 1 (by decide) (by decide) sw st
  have ce := dimension_eq_moments 1048575 (W-f.WF) 109 q (T-H) 4233 2 (by decide) (by decide) cw ct
  dsimp only at se ce
  rw [sourceMoments] at se
  rw [cofactorMoments] at ce
  dsimp only at se ce
  zify [hw',ht'] at se ce
  have sl : (linearDimension wY W 110 q T 4238 1:ℤ)=sourcePart q W := by
    unfold sourcePart
    change (linearDimension 1048575 W 110 q (100000000*q) 4238 1:ℤ) = _
    dsimp only [T] at se
    push_cast at se
    linear_combination se
  have cl : (linearDimension wY (W-f.WF) 109 q (T-H) 4233 2:ℤ)=cofactorPart q H W f.WF := by
    unfold cofactorPart
    change (linearDimension 1048575 (W-f.WF) 109 q (100000000*q - H) 4233 2:ℤ) = _
    dsimp only [T] at ce
    push_cast at ce
    linear_combination ce
  apply surplus_of_linear f 1500 110 565 4238 T kcap ht loc sw cw
  dsimp only
  rw [sl,cl,wc]
  unfold margin at positive
  linarith only [positive]

attribute [local irreducible] rankKerD localMoment

private theorem encoded (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool) (WF n₀ n₁ n₃ : ℤ) :
    margin q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃=
      if q=1 then
        if upper=false then -253783558818293185462+45767317122980*WF+128956226444816*n₀+64456213879846*n₁-682875992586*n₃
        else -253782448765818453358+45767270896997*WF+128956096197034*n₀+64456148778074*n₁-674381521512*n₃
      else
        if upper=false then -507567115098747491780+91534633788277*WF+257912451600050*n₀+128912427115120*n₁-1365751978358*n₃
        else -507564894993798027572+91534541336311*WF+257912191104486*n₀+128912296911576*n₁-1348763036210*n₃
    := by
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [margin,sourcePart,cofactorPart,groupedCost,localCost,
      local_1498_109.1, local_1498_109.2, local_1499_109.1, local_1499_109.2, local_1500_109.1, local_1500_109.2, local_1500_110.1, local_1500_110.2, local_2062_109.1, local_2062_109.2, local_2065_110.1, local_2065_110.2] <;> ring

private def witness (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,16,6400507904,50,6578,426393,163799728,9057618742,0,0⟩ else ⟨true,16,4267005270,75,6581,426390,163800866,9057618742,0,0⟩

theorem price (q : ℕ) (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 1500 4678 5000555049 2306810 q (100011660*q) (40000000000000000*q) (witness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem pay {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3) (hH : mixed q f.F≤106*q)
    (wcap : f.WF≤5872020) (ncap : (three f).card≤22423)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3))
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481546≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤40000000000000000*q := by
  have wt : weight 1500 565 (three f).card+110*(f.WF-(wY-1))≤5000555049 := by
    unfold weight
    norm_num [wY]
    omega
  have ht : 100000000*q+110*mixed q f.F≤100011660*q := by omega
  exact labels_of_surplus hq f 1500 110 565 4238 (100000000*q) 5000555049 (100011660*q) 20971 (40000000000000000*q) (witness q)
    (by decide) (by decide) (hH.trans (Nat.mul_le_mul_right q (by decide))) kcap
    (surplus_of_margin hq f kcap hH wcap positive) wt ht (price q hq) S P Az deg van many agree bad forced gap

/-- The order-three-boosted ticket removes the high-weight part of the native shell. -/
theorem labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hlo : 5*q≤mixed q f.F) (hhi : mixed q f.F≤106*q)
    (ncap : (three f).card≤22423) (low : 5545501≤f.WF) (high : f.WF≤5872020)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481546≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤40000000000000000*q := by
  have fp (upper : Bool) :
      0<margin q ((if upper then 106 else 5)*q) f.WF (count f.k 0) (count f.k 1) (count f.k 3) := by
    rw [encoded q hq upper]
    have wl : (5545501:ℤ)≤f.WF := by exact_mod_cast low
    have h3 : (three f).card = count f.k 3 := by
      unfold three count
      congr 1
    have n3 : (count f.k 3:ℤ)≤22423 := by exact_mod_cast (h3 ▸ ncap)
    have n0 : 0≤(count f.k 0:ℤ) := by positivity
    have n1 : 0≤(count f.k 1:ℤ) := by positivity
    rcases hq with rfl|rfl <;> cases upper <;>
      simp only [ite_true, ite_false, show (2:ℕ) ≠ 1 by decide, show (true = false) ↔ False by decide] <;>
      linarith only [wl,n3,n0,n1]
  exact pay hq f kcap hhi high ncap
    (margin_affine q _ hlo hhi (by omega) _ _ _ _ (fp false) (fp true))
    S P Az deg van many agree bad forced gap

/-- Scalar list bound for the high-weight native shell (`5545501 ≤ f.WF ≤ 5872020`). -/
theorem scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = B6401FactorBound.cLiftZ F₀)
    (kcap : ∀ i, f.k i ≤ 3)
    (hlo : 5 * 1 ≤ mixed 1 f.F) (hhi : mixed 1 f.F ≤ 106 * 1)
    (ncap : (three f).card ≤ 22423) (low : 5545501 ≤ f.WF) (high : f.WF ≤ 5872020)
    (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481546 ≤ (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i).card)
    (forced : ∀ P ∈ S, three f ⊆ Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i) :
    S.card ≤ 4678 := by
  classical
  have fp (upper : Bool) :
      0 < margin 1 ((if upper then 106 else 5) * 1) f.WF (count f.k 0) (count f.k 1) (count f.k 3) := by
    rw [encoded 1 (Or.inl rfl) upper]
    have wl : (5545501 : ℤ) ≤ f.WF := by exact_mod_cast low
    have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
    have n3 : (count f.k 3 : ℤ) ≤ 22423 := by exact_mod_cast (h3 ▸ ncap)
    have n0 : 0 ≤ (count f.k 0 : ℤ) := by positivity
    have n1 : 0 ≤ (count f.k 1 : ℤ) := by positivity
    cases upper <;> simp only [ite_true, ite_false, show (true = false) ↔ False by decide] <;>
      linarith only [wl, n3, n0, n1]
  have surp : Surplus f 1500 110 565 4238 (100000000 * 1) :=
    surplus_of_margin (Or.inl rfl) f kcap hhi high (margin_affine 1 _ hlo hhi (by decide) _ _ _ _ (fp false) (fp true))
  let H := mixed 1 f.F
  let W := weight 1500 565 (three f).card
  have hT : H ≤ 100000000 * 1 := hhi.trans (by decide)
  have budget := surp
  unfold Surplus at budget
  rw [← f.fw] at budget
  obtain ⟨Q, E, qn, qd, exc, zcap, _, _, roots⟩ := B6407MixedTotal.regular_capture_cleared
    (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 110) (q := 1) (T := 100000000 * 1) (H := H) (J := 4238)
    (by decide) (by decide) hT BinaryIRSProfile.domain (B6407HybridP64.linePow u (fun _ => 0) 1)
    (B6407HybridP64.linePow_natDegree_le u (fun _ => 0) 1) f.k (depth f 1500 565) (fun _ => 0)
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 1500 0 565 1481546 (by decide) (by decide)
    (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun i => by simp [depth]) (fun i => by simp) (by simp [W, weight])
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => r.elim0) (fun r => r.elim0) (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using budget)
  simp only [Fintype.card_fin, zero_mul] at exc
  have emp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
  have ht : 100000000 * 1 + 110 * H ≤ 100011660 := by omega
  have hroom : (∅ : Finset K).card + 100011660 < Fintype.card K := by
    rw [Finset.card_empty, zero_add, BF64.card_ext3]; decide
  exact ((B6402ScalarEquation.count Q qn 100011660 (fun j a => (zcap j a).trans ht) ∅ hroom S fun z _ P hP => by
    have hvan : evalContact (evalZContact f.F z) P = 0 := by
      rw [lift, B6401FactorBound.evalZContact_cLiftZ]; exact onF P hP
    exact roots z (by simp [emp]) P (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i)
      (deg P hP) hvan (fun i => by rw [B6407HybridP64.eval_linePow]; simp) (many P hP) (forced P hP)).trans qd).trans (by decide)

end ProximityPrize.SubmissionBinaryLower.B6410HighWeight
