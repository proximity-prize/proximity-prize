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
private theorem sourceChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 118 (0+d))=(23374, 3597438, 3772182316275, 674154100559355) := by decide +kernel
private theorem sourceSum256 : moments 1048575 118 256=(23374, 3597438, 3772182316275, 674154100559355) := by
  simpa only [zero_add,moments] using sourceChunk0
private theorem sourceChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 118 (256+d))=(30336, 11633792, 12198901664128, 4851973072691840) := by decide +kernel
private theorem sourceSum512 : moments 1048575 118 512=(53710, 15231230, 15971083980403, 5526127173251195) := by
  rw [show 512=256+256 from rfl,moments_add,sourceSum256,sourceChunk256]
  decide +kernel
private theorem sourceChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 118 (512+d))=(30336, 19399808, 20342151891328, 13182483239150208) := by decide +kernel
private theorem sourceSum768 : moments 1048575 118 768=(84046, 34631038, 36313235871731, 18708610412401403) := by
  rw [show 768=512+256 from rfl,moments_add,sourceSum512,sourceChunk512]
  decide +kernel
private theorem sourceChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 118 (768+d))=(30336, 27165824, 28485402118528, 25682337521934976) := by decide +kernel
private theorem sourceSum1024 : moments 1048575 118 1024=(114382, 61796862, 64798637990259, 44390947934336379) := by
  rw [show 1024=768+256 from rfl,moments_add,sourceSum768,sourceChunk768]
  decide +kernel
private theorem sourceChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 118 (1024+d))=(30336, 34931840, 36628652345728, 42351535921046144) := by decide +kernel
private theorem sourceSum1280 : moments 1048575 118 1280=(144718, 96728702, 101427290335987, 86742483855382523) := by
  rw [show 1280=1024+256 from rfl,moments_add,sourceSum1024,sourceChunk1024]
  decide +kernel
private theorem sourceChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 118 (1280+d))=(30336, 42697856, 44771902572928, 63190078436483712) := by decide +kernel
private theorem sourceSum1536 : moments 1048575 118 1536=(175054, 139426558, 146199192908915, 149932562291866235) := by
  rw [show 1536=1280+256 from rfl,moments_add,sourceSum1280,sourceChunk1280]
  decide +kernel
private theorem sourceChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 118 (1536+d))=(30336, 50463872, 52915152800128, 88197965068247680) := by decide +kernel
private theorem sourceSum1792 : moments 1048575 118 1792=(205390, 189890430, 199114345709043, 238130527360113915) := by
  rw [show 1792=1536+256 from rfl,moments_add,sourceSum1536,sourceChunk1536]
  decide +kernel
private theorem sourceChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 118 (1792+d))=(30336, 58229888, 61058403027328, 117375195816338048) := by decide +kernel
private theorem sourceSum2048 : moments 1048575 118 2048=(235726, 248120318, 260172748736371, 355505723176451963) := by
  rw [show 2048=1792+256 from rfl,moments_add,sourceSum1792,sourceChunk1792]
  decide +kernel
private theorem sourceChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 118 (2048+d))=(30336, 65995904, 69201653254528, 150721770680754816) := by decide +kernel
private theorem sourceSum2304 : moments 1048575 118 2304=(266062, 314116222, 329374401990899, 506227493857206779) := by
  rw [show 2304=2048+256 from rfl,moments_add,sourceSum2048,sourceChunk2048]
  decide +kernel
private theorem sourceChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 118 (2304+d))=(30336, 73761920, 77344903481728, 188237689661497984) := by decide +kernel
private theorem sourceSum2560 : moments 1048575 118 2560=(296398, 387878142, 406719305472627, 694465183518704763) := by
  rw [show 2560=2304+256 from rfl,moments_add,sourceSum2304,sourceChunk2304]
  decide +kernel
private theorem sourceChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 118 (2560+d))=(30336, 81527936, 85488153708928, 229922952758567552) := by decide +kernel
private theorem sourceSum2816 : moments 1048575 118 2816=(326734, 469406078, 492207459181555, 924388136277272315) := by
  rw [show 2816=2560+256 from rfl,moments_add,sourceSum2560,sourceChunk2560]
  decide +kernel
private theorem sourceChunk2816 : (∑ d∈Finset.range 256,momentsAt 1048575 118 (2816+d))=(30336, 89293952, 93631403936128, 275777559971963520) := by decide +kernel
private theorem sourceSum3072 : moments 1048575 118 3072=(357070, 558700030, 585838863117683, 1200165696249235835) := by
  rw [show 3072=2816+256 from rfl,moments_add,sourceSum2816,sourceChunk2816]
  decide +kernel
private theorem sourceChunk3072 : (∑ d∈Finset.range 256,momentsAt 1048575 118 (3072+d))=(30336, 97059968, 101774654163328, 325801511301685888) := by decide +kernel
private theorem sourceSum3328 : moments 1048575 118 3328=(387406, 655759998, 687613517281011, 1525967207550921723) := by
  rw [show 3328=3072+256 from rfl,moments_add,sourceSum3072,sourceChunk3072]
  decide +kernel
private theorem sourceChunk3328 : (∑ d∈Finset.range 256,momentsAt 1048575 118 (3328+d))=(30336, 104825984, 109917904390528, 379994806747734656) := by decide +kernel
private theorem sourceSum3584 : moments 1048575 118 3584=(417742, 760585982, 797531421671539, 1905962014298656379) := by
  rw [show 3584=3328+256 from rfl,moments_add,sourceSum3328,sourceChunk3328]
  decide +kernel
private theorem sourceChunk3584 : (∑ d∈Finset.range 256,momentsAt 1048575 118 (3584+d))=(30336, 112592000, 118061154617728, 438357446310109824) := by decide +kernel
private theorem sourceSum3840 : moments 1048575 118 3840=(448078, 873177982, 915592576289267, 2344319460608766203) := by
  rw [show 3840=3584+256 from rfl,moments_add,sourceSum3584,sourceChunk3584]
  decide +kernel
private theorem sourceChunk3840 : (∑ d∈Finset.range 256,momentsAt 1048575 118 (3840+d))=(30336, 120358016, 126204404844928, 500889429988811392) := by decide +kernel
private theorem sourceSum4096 : moments 1048575 118 4096=(478414, 993535998, 1041796981134195, 2845208890597577595) := by
  rw [show 4096=3840+256 from rfl,moments_add,sourceSum3840,sourceChunk3840]
  decide +kernel
private theorem sourceChunk4096 : (∑ d∈Finset.range 256,momentsAt 1048575 118 (4096+d))=(30336, 128124032, 134347655072128, 567590757783839360) := by decide +kernel
private theorem sourceSum4352 : moments 1048575 118 4352=(508750, 1121660030, 1176144636206323, 3412799648381416955) := by
  rw [show 4352=4096+256 from rfl,moments_add,sourceSum4096,sourceChunk4096]
  decide +kernel
private theorem sourceChunk4352 : (∑ d∈Finset.range 170,momentsAt 1048575 118 (4352+d))=(20145, 89373250, 93714554435210, 415815293815020055) := by decide +kernel
private theorem sourceSum4522 : moments 1048575 118 4522=(528895, 1211033280, 1269859190641533, 3828614942196437010) := by
  rw [show 4522=4352+170 from rfl,moments_add,sourceSum4352,sourceChunk4352]
  decide +kernel
private theorem sourceMoments : moments 1048575 118 4522=(528895, 1211033280, 1269859190641533, 3828614942196437010) := sourceSum4522
private theorem cofactorChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 117 (0+d))=(23236, 3571770, 3745267509390, 668918350496745) := by decide +kernel
private theorem cofactorSum256 : moments 1048575 117 256=(23236, 3571770, 3745267509390, 668918350496745) := by
  simpa only [zero_add,moments] using cofactorChunk0
private theorem cofactorChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 117 (256+d))=(30080, 11535744, 12096091012608, 4811130668532480) := by decide +kernel
private theorem cofactorSum512 : moments 1048575 117 512=(53316, 15107514, 15841358521998, 5480049019029225) := by
  rw [show 512=256+256 from rfl,moments_add,cofactorSum256,cofactorChunk256]
  decide +kernel
private theorem cofactorChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 117 (512+d))=(30080, 19236224, 20170621828608, 13071409604444928) := by decide +kernel
private theorem cofactorSum768 : moments 1048575 117 768=(83396, 34343738, 36011980350606, 18551458623474153) := by
  rw [show 768=512+256 from rfl,moments_add,cofactorSum512,cofactorChunk512]
  decide +kernel
private theorem cofactorChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 117 (768+d))=(30080, 26936704, 28245152644608, 25465848318149376) := by decide +kernel
private theorem cofactorSum1024 : moments 1048575 117 1024=(113476, 61280442, 64257132995214, 44017306941623529) := by
  rw [show 1024=768+256 from rfl,moments_add,cofactorSum768,cofactorChunk768]
  decide +kernel
private theorem cofactorChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 117 (1024+d))=(30080, 34637184, 36319683460608, 41994446809645824) := by decide +kernel
private theorem cofactorSum1280 : moments 1048575 117 1280=(143556, 95917626, 100576816455822, 86011753751269353) := by
  rw [show 1280=1024+256 from rfl,moments_add,cofactorSum1024,cofactorChunk1024]
  decide +kernel
private theorem cofactorChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 117 (1280+d))=(30080, 42337664, 44394214276608, 62657205078934272) := by decide +kernel
private theorem cofactorSum1536 : moments 1048575 117 1536=(173636, 138255290, 144971030732430, 148668958830203625) := by
  rw [show 1536=1280+256 from rfl,moments_add,cofactorSum1280,cofactorChunk1280]
  decide +kernel
private theorem cofactorChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 117 (1536+d))=(30080, 50038144, 52468745092608, 87454123126014720) := by decide +kernel
private theorem cofactorSum1792 : moments 1048575 117 1792=(203716, 188293434, 197439775825038, 236123081956218345) := by
  rw [show 1792=1536+256 from rfl,moments_add,cofactorSum1536,cofactorChunk1536]
  decide +kernel
private theorem cofactorChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 117 (1792+d))=(30080, 57738624, 60543275908608, 116385200950887168) := by decide +kernel
private theorem cofactorSum2048 : moments 1048575 117 2048=(233796, 246032058, 257983051733646, 352508282907105513) := by
  rw [show 2048=1792+256 from rfl,moments_add,cofactorSum1792,cofactorChunk1792]
  decide +kernel
private theorem cofactorChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 117 (2048+d))=(30080, 65439104, 68617806724608, 149450438553551616) := by decide +kernel
private theorem cofactorSum2304 : moments 1048575 117 2304=(263876, 311471162, 326600858458254, 501958721460657129) := by
  rw [show 2304=2048+256 from rfl,moments_add,cofactorSum2048,cofactorChunk2048]
  decide +kernel
private theorem cofactorChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 117 (2304+d))=(30080, 73139584, 76692337540608, 186649835934008064) := by decide +kernel
private theorem cofactorSum2560 : moments 1048575 117 2560=(293956, 384610746, 403293195998862, 688608557394665193) := by
  rw [show 2560=2304+256 from rfl,moments_add,cofactorSum2304,cofactorChunk2304]
  decide +kernel
private theorem cofactorChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 117 (2560+d))=(30080, 80840064, 84766868356608, 227983393092256512) := by decide +kernel
private theorem cofactorSum2816 : moments 1048575 117 2816=(324036, 465450810, 488060064355470, 916591950486921705) := by
  rw [show 2816=2560+256 from rfl,moments_add,cofactorSum2560,cofactorChunk2560]
  decide +kernel
private theorem cofactorChunk2816 : (∑ d∈Finset.range 256,momentsAt 1048575 117 (2816+d))=(30080, 88540544, 92841399172608, 273451110028296960) := by decide +kernel
private theorem cofactorSum3072 : moments 1048575 117 3072=(354116, 553991354, 580901463528078, 1190043060515218665) := by
  rw [show 3072=2816+256 from rfl,moments_add,cofactorSum2816,cofactorChunk2816]
  decide +kernel
private theorem cofactorChunk3072 : (∑ d∈Finset.range 256,momentsAt 1048575 117 (3072+d))=(30080, 96241024, 100915929988608, 323052986742129408) := by decide +kernel
private theorem cofactorSum3328 : moments 1048575 117 3328=(384196, 650232378, 681817393516686, 1513096047257348073) := by
  rw [show 3328=3072+256 from rfl,moments_add,cofactorSum3072,cofactorChunk3072]
  decide +kernel
private theorem cofactorChunk3328 : (∑ d∈Finset.range 256,momentsAt 1048575 117 (3328+d))=(30080, 103941504, 108990460804608, 376789023233753856) := by decide +kernel
private theorem cofactorSum3584 : moments 1048575 117 3584=(414276, 754173882, 790807854321294, 1889885070491101929) := by
  rw [show 3584=3328+256 from rfl,moments_add,cofactorSum3328,cofactorChunk3328]
  decide +kernel
private theorem cofactorChunk3584 : (∑ d∈Finset.range 256,momentsAt 1048575 117 (3584+d))=(30080, 111641984, 117064991620608, 434659219503170304) := by decide +kernel
private theorem cofactorSum3840 : moments 1048575 117 3840=(444356, 865815866, 907872845941902, 2324544289994272233) := by
  rw [show 3840=3584+256 from rfl,moments_add,cofactorSum3584,cofactorChunk3584]
  decide +kernel
private theorem cofactorChunk3840 : (∑ d∈Finset.range 256,momentsAt 1048575 117 (3840+d))=(30080, 119342464, 125139522436608, 496663575550378752) := by decide +kernel
private theorem cofactorSum4096 : moments 1048575 117 4096=(474436, 985158330, 1033012368378510, 2821207865544650985) := by
  rw [show 4096=3840+256 from rfl,moments_add,cofactorSum3840,cofactorChunk3840]
  decide +kernel
private theorem cofactorChunk4096 : (∑ d∈Finset.range 256,momentsAt 1048575 117 (4096+d))=(30080, 127042944, 133214053252608, 562802091375379200) := by decide +kernel
private theorem cofactorSum4352 : moments 1048575 117 4352=(504516, 1112201274, 1166226421631118, 3384009956920030185) := by
  rw [show 4352=4096+256 from rfl,moments_add,cofactorSum4096,cofactorChunk4096]
  decide +kernel
private theorem cofactorChunk4352 : (∑ d∈Finset.range 165,momentsAt 1048575 117 (4352+d))=(19387, 85961958, 90137558980566, 399716053238399544) := by decide +kernel
private theorem cofactorSum4517 : moments 1048575 117 4517=(523903, 1198163232, 1256363980611684, 3783726010158429729) := by
  rw [show 4517=4352+165 from rfl,moments_add,cofactorSum4352,cofactorChunk4352]
  decide +kernel
private theorem cofactorMoments : moments 1048575 117 4517=(523903, 1198163232, 1256363980611684, 3783726010158429729) := cofactorSum4517
private theorem local_998_199 : rankKerD 1598 117=289472157 ∧ localMoment 1598 117=319670216359 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_999_199 : rankKerD 1599 117=289841019 ∧ localMoment 1599 117=320270695732 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1000_199 : rankKerD 1600 117=290210116 ∧ localMoment 1600 117=320871926635 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1000_200 : rankKerD 1600 118=292589819 ∧ localMoment 1600 118=323603047951 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1247_199 : rankKerD 2202 117=555059715 ∧ localMoment 2202 117=836392903711 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1250_200 : rankKerD 2205 118=561203769 ∧ localMoment 2205 118=846963692736 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private def sourcePart (q : ℕ) (W : ℤ) : ℤ :=
  (W+1)*((100000000*(q:ℤ)+1)*528895-q*1211033280)-
    ((100000000*(q:ℤ)+1)*1269859190641533-q*3828614942196437010)

private def cofactorPart (q H : ℕ) (W WF : ℤ) : ℤ :=
  (W-WF+2)*((100000000*(q:ℤ)-H+1)*523903-q*1198163232)-
    ((100000000*(q:ℤ)-H+1)*1256363980611684-q*3783726010158429729)

/-- A lower bound on twice the exact quotient dimension surplus. -/
def margin (q H : ℕ) (WF n₀ n₁ n₃ : ℤ) : ℤ :=
  let W := 4741462399+1210*n₃
  sourcePart q W-cofactorPart q H W WF-
    2*groupedCost 1600 118 605 q (100000000*q) H n₀ n₁ n₃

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
    let W := weight 1600 605 c3
    let T := 100000000 * q
    H ≤ T ∧ q * (118 + 2 * (1600 + 605)) ≤ T - H + 1 ∧ wf ≤ W ∧
      wY * 4521 ≤ W ∧ wY * (4521 - 5) ≤ W - wf ∧
      q * 4521 ≤ T + 1 ∧ q * (4521 - 5) ≤ T - H + 1 ∧
      (W : ℤ) = 4741462399 + 1210 * (c3 : ℤ) := by
  dsimp only [weight, wY]
  have hpos : 1 ≤ 2 * (1600 * 1481707 + 605 * c3) := by omega
  rcases hq with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩ <;>
    (rw [Nat.cast_sub hpos]; push_cast; ring)

private theorem surplus_of_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hH : mixed q f.F≤106*q) (wcap : f.WF≤5872020)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3)) :
    Surplus f 1600 118 605 4521 (100000000*q) := by
  let W := weight 1600 605 (three f).card
  let H := mixed q f.F
  let T := 100000000*q
  have h3 : (three f).card = count f.k 3 := by
    unfold three count
    congr 1
  obtain ⟨ht, loc, hw, sw, cw, st, ct, wc0⟩ := high_weight_arith q H f.WF (three f).card hq hH wcap
  have hw' : f.WF ≤ W := hw
  have ht' : H ≤ T := ht
  have wc : (W:ℤ)=4741462399+1210*(count f.k 3:ℤ) := by
    rw [← h3]
    exact wc0
  have se := dimension_eq_moments 1048575 W 118 q T 4521 1 (by decide) (by decide) sw st
  have ce := dimension_eq_moments 1048575 (W-f.WF) 117 q (T-H) 4516 2 (by decide) (by decide) cw ct
  dsimp only at se ce
  rw [sourceMoments] at se
  rw [cofactorMoments] at ce
  dsimp only at se ce
  zify [hw',ht'] at se ce
  have sl : (linearDimension wY W 118 q T 4521 1:ℤ)=sourcePart q W := by
    unfold sourcePart
    change (linearDimension 1048575 W 118 q (100000000*q) 4521 1:ℤ) = _
    dsimp only [T] at se
    push_cast at se
    linear_combination se
  have cl : (linearDimension wY (W-f.WF) 117 q (T-H) 4516 2:ℤ)=cofactorPart q H W f.WF := by
    unfold cofactorPart
    change (linearDimension 1048575 (W-f.WF) 117 q (100000000*q - H) 4516 2:ℤ) = _
    dsimp only [T] at ce
    push_cast at ce
    linear_combination ce
  apply surplus_of_linear f 1600 118 605 4521 T kcap ht loc sw cw
  dsimp only
  rw [sl,cl,wc]
  unfold margin at positive
  linarith only [positive]

attribute [local irreducible] rankKerD localMoment

private theorem encoded (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool) (WF n₀ n₁ n₃ : ℤ) :
    margin q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃=
      if q=1 then
        if upper=false then -290224818505568494464+52389099741156*WF+147589390675776*n₀+73771196090358*n₁-1248183118108*n₃
        else -290223448120432259673+52389046826953*WF+147589241608058*n₀+73771121580234*n₁-1237805619194*n₃
      else
        if upper=false then -580449634108884538728+104778198958409*WF+295178779875634*n₀+147542391442992*n₁-2496366223752*n₃
        else -580446893338612069146+104778093130003*WF+295178481740198*n₀+147542242422744*n₁-2475611225924*n₃
    := by
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [margin,sourcePart,cofactorPart,groupedCost,localCost,
      local_998_199.1, local_998_199.2, local_999_199.1, local_999_199.2, local_1000_199.1, local_1000_199.2, local_1000_200.1, local_1000_200.2, local_1247_199.1, local_1247_199.2, local_1250_200.1, local_1250_200.2] <;> ring

private def witness (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,17,6828326912,50,6212,426920,173499097,8281408275,0,0⟩ else ⟨true,17,6828326912,50,6212,426920,173499097,16562816550,0,0⟩

theorem price (q : ℕ) (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 1600 4993 5334642687 2474578 q (100012508*q) (40000000000000000*q) (witness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem pay {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3) (hH : mixed q f.F≤106*q)
    (wcap : f.WF≤5872020) (ncap : (three f).card≤19846)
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
  have wt : weight 1600 605 (three f).card+118*(f.WF-(wY-1))≤5334642687 := by
    unfold weight
    norm_num [wY]
    omega
  have ht : 100000000*q+118*mixed q f.F≤100012508*q := by omega
  exact labels_of_surplus hq f 1600 118 605 4521 (100000000*q) 5334642687 (100012508*q) 20971 (40000000000000000*q) (witness q)
    (by decide) (by decide) (hH.trans (Nat.mul_le_mul_right q (by decide))) kcap
    (surplus_of_margin hq f kcap hH wcap positive) wt ht (price q hq) S P Az deg van many agree bad forced gap

/-- The order-three-boosted ticket removes the high-weight part of the native shell. -/
theorem labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hlo : 5*q≤mixed q f.F) (hhi : mixed q f.F≤106*q)
    (ncap : (three f).card≤19846) (low : 5540541≤f.WF) (high : f.WF≤5872020)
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
    have n3 : (count f.k 3:ℤ)≤19846 := by exact_mod_cast (h3 ▸ ncap)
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
    (ncap : (three f).card ≤ 19846) (low : 5540541 ≤ f.WF) (high : f.WF ≤ 5872020)
    (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481707 ≤ (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i).card)
    (forced : ∀ P ∈ S, three f ⊆ Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i) :
    S.card ≤ 4993 := by
  classical
  have fp (upper : Bool) :
      0 < margin 1 ((if upper then 106 else 5) * 1) f.WF (count f.k 0) (count f.k 1) (count f.k 3) := by
    rw [encoded 1 (Or.inl rfl) upper]
    have wl : (5540541 : ℤ) ≤ f.WF := by exact_mod_cast low
    have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
    have n3 : (count f.k 3 : ℤ) ≤ 19846 := by exact_mod_cast (h3 ▸ ncap)
    have n0 : 0 ≤ (count f.k 0 : ℤ) := by positivity
    have n1 : 0 ≤ (count f.k 1 : ℤ) := by positivity
    cases upper <;> simp only [ite_true, ite_false, show (true = false) ↔ False by decide] <;>
      linarith only [wl, n3, n0, n1]
  have surp : Surplus f 1600 118 605 4521 (100000000 * 1) :=
    surplus_of_margin (Or.inl rfl) f kcap hhi high (margin_affine 1 _ hlo hhi (by decide) _ _ _ _ (fp false) (fp true))
  let H := mixed 1 f.F
  let W := weight 1600 605 (three f).card
  have hT : H ≤ 100000000 * 1 := hhi.trans (by decide)
  have budget := surp
  unfold Surplus at budget
  rw [← f.fw] at budget
  obtain ⟨Q, E, qn, qd, exc, zcap, _, _, roots⟩ := B6407MixedTotal.regular_capture_cleared
    (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 118) (q := 1) (T := 100000000 * 1) (H := H) (J := 4521)
    (by decide) (by decide) hT BinaryIRSProfile.domain (B6407HybridP64.linePow u (fun _ => 0) 1)
    (B6407HybridP64.linePow_natDegree_le u (fun _ => 0) 1) f.k (depth f 1600 605) (fun _ => 0)
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 1600 0 605 1481707 (by decide) (by decide)
    (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun i => by simp [depth]) (fun i => by simp) (by simp [W, weight])
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => r.elim0) (fun r => r.elim0) (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using budget)
  simp only [Fintype.card_fin, zero_mul] at exc
  have emp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
  have ht : 100000000 * 1 + 118 * H ≤ 100012508 := by omega
  have hroom : (∅ : Finset K).card + 100012508 < Fintype.card K := by
    rw [Finset.card_empty, zero_add, BF64.card_ext3]; decide
  exact ((B6402ScalarEquation.count Q qn 100012508 (fun j a => (zcap j a).trans ht) ∅ hroom S fun z _ P hP => by
    have hvan : evalContact (evalZContact f.F z) P = 0 := by
      rw [lift, B6401FactorBound.evalZContact_cLiftZ]; exact onF P hP
    exact roots z (by simp [emp]) P (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i)
      (deg P hP) hvan (fun i => by rw [B6407HybridP64.eval_linePow]; simp) (many P hP) (forced P hP)).trans qd).trans (by decide)

end ProximityPrize.SubmissionBinaryLower.B6410HighWeight
