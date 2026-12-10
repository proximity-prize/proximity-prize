import ProximityPrize.SubmissionBinaryLower.SmallGateKerD6409
import ProximityPrize.SubmissionBinaryLower.ScalarEquation
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6409HighWeight

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6402LocalMoments B6407TotalDegree B6409BoostedTicket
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
private theorem sourceChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 240 (0+d))=(32768, 5560296, 5830384613440, 1114546071833140) := by decide +kernel
private theorem sourceSum256 : moments 1048575 240 256=(32768, 5560296, 5830384613440, 1114546071833140) := by
  simpa only [zero_add,moments] using sourceChunk0
private theorem sourceChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 240 (256+d))=(61568, 23611264, 24758173776000, 9847304919394560) := by decide +kernel
private theorem sourceSum512 : moments 1048575 240 512=(94336, 29171560, 30588558389440, 10961850991227700) := by
  rw [show 512=256+256 from rfl,moments_add,sourceSum256,sourceChunk256]
  decide +kernel
private theorem sourceChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 240 (512+d))=(61568, 39372672, 41285192169600, 26754408488904960) := by decide +kernel
private theorem sourceSum768 : moments 1048575 240 768=(155904, 68544232, 71873750559040, 37716259480132660) := by
  rw [show 768=512+256 from rfl,moments_add,sourceSum512,sourceChunk512]
  decide +kernel
private theorem sourceChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 240 (768+d))=(61568, 55134080, 57812210563200, 52123345475938560) := by decide +kernel
private theorem sourceSum1024 : moments 1048575 240 1024=(217472, 123678312, 129685961122240, 89839604956071220) := by
  rw [show 1024=768+256 from rfl,moments_add,sourceSum768,sourceChunk768]
  decide +kernel
private theorem sourceChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 240 (1024+d))=(61568, 70895488, 74339228956800, 85954115880495360) := by decide +kernel
private theorem sourceSum1280 : moments 1048575 240 1280=(279040, 194573800, 204025190079040, 175793720836566580) := by
  rw [show 1280=1024+256 from rfl,moments_add,sourceSum1024,sourceChunk1024]
  decide +kernel
private theorem sourceChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 240 (1280+d))=(61568, 86656896, 90866247350400, 128246719702575360) := by decide +kernel
private theorem sourceSum1536 : moments 1048575 240 1536=(340608, 281230696, 294891437429440, 304040440539141940) := by
  rw [show 1536=1280+256 from rfl,moments_add,sourceSum1280,sourceChunk1280]
  decide +kernel
private theorem sourceChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 240 (1536+d))=(61568, 102418304, 107393265744000, 179001156942178560) := by decide +kernel
private theorem sourceSum1792 : moments 1048575 240 1792=(402176, 383649000, 402284703173440, 483041597481320500) := by
  rw [show 1792=1536+256 from rfl,moments_add,sourceSum1536,sourceChunk1536]
  decide +kernel
private theorem sourceChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 240 (1792+d))=(61568, 118179712, 123920284137600, 238217427599304960) := by decide +kernel
private theorem sourceSum2048 : moments 1048575 240 2048=(463744, 501828712, 526204987311040, 721259025080625460) := by
  rw [show 2048=1792+256 from rfl,moments_add,sourceSum1792,sourceChunk1792]
  decide +kernel
private theorem sourceChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 240 (2048+d))=(61568, 133941120, 140447302531200, 305895531673954560) := by decide +kernel
private theorem sourceSum2304 : moments 1048575 240 2304=(525312, 635769832, 666652289842240, 1027154556754580020) := by
  rw [show 2304=2048+256 from rfl,moments_add,sourceSum2048,sourceChunk2048]
  decide +kernel
private theorem sourceChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 240 (2304+d))=(61568, 149702528, 156974320924800, 382035469166127360) := by decide +kernel
private theorem sourceSum2560 : moments 1048575 240 2560=(586880, 785472360, 823626610767040, 1409190025920707380) := by
  rw [show 2560=2304+256 from rfl,moments_add,sourceSum2304,sourceChunk2304]
  decide +kernel
private theorem sourceChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 240 (2560+d))=(61568, 165463936, 173501339318400, 466637240075823360) := by decide +kernel
private theorem sourceSum2816 : moments 1048575 240 2816=(648448, 950936296, 997127950085440, 1875827265996530740) := by
  rw [show 2816=2560+256 from rfl,moments_add,sourceSum2560,sourceChunk2560]
  decide +kernel
private theorem sourceChunk2816 : (∑ d∈Finset.range 10,momentsAt 1048575 240 (2816+d))=(2405, 6783300, 7112798509500, 20061661607319600) := by decide +kernel
private theorem sourceSum2826 : moments 1048575 240 2826=(650853, 957719596, 1004240748594940, 1895888927603850340) := by
  rw [show 2826=2816+10 from rfl,moments_add,sourceSum2816,sourceChunk2816]
  decide +kernel

private theorem sourceMoments : moments 1048575 240 2826=(650853, 957719596, 1004240748594940, 1895888927603850340) := sourceSum2826
private theorem cofactorChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 239 (0+d))=(32752, 5556344, 5826240648872, 1113522160263644) := by decide +kernel
private theorem cofactorSum256 : moments 1048575 239 256=(32752, 5556344, 5826240648872, 1113522160263644) := by
  simpa only [zero_add,moments] using cofactorChunk0
private theorem cofactorChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 239 (256+d))=(61312, 23513216, 24655363155712, 9806462527197056) := by decide +kernel
private theorem cofactorSum512 : moments 1048575 239 512=(94064, 29069560, 30481603804584, 10919984687460700) := by
  rw [show 512=256+256 from rfl,moments_add,cofactorSum256,cofactorChunk256]
  decide +kernel
private theorem cofactorChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 239 (512+d))=(61312, 39209088, 41113662138112, 26643334874156928) := by decide +kernel
private theorem cofactorSum768 : moments 1048575 239 768=(155376, 68278648, 71595265942696, 37563319561617628) := by
  rw [show 768=512+256 from rfl,moments_add,cofactorSum512,cofactorChunk512]
  decide +kernel
private theorem cofactorChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 239 (768+d))=(61312, 54904960, 57571961120512, 51906856300105600) := by decide +kernel
private theorem cofactorSum1024 : moments 1048575 239 1024=(216688, 123183608, 129167227063208, 89470175861723228) := by
  rw [show 1024=768+256 from rfl,moments_add,cofactorSum768,cofactorChunk768]
  decide +kernel
private theorem cofactorChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 239 (1024+d))=(61312, 70600832, 74030260102912, 85597026805043072) := by decide +kernel
private theorem cofactorSum1280 : moments 1048575 239 1280=(278000, 193784440, 203197487166120, 175067202666766300) := by
  rw [show 1280=1024+256 from rfl,moments_add,cofactorSum1024,cofactorChunk1024]
  decide +kernel
private theorem cofactorChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 239 (1280+d))=(61312, 86296704, 90488559085312, 127713846388969344) := by decide +kernel
private theorem cofactorSum1536 : moments 1048575 239 1536=(339312, 280081144, 293686046251432, 302781049055735644) := by
  rw [show 1536=1280+256 from rfl,moments_add,cofactorSum1280,cofactorChunk1280]
  decide +kernel
private theorem cofactorChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 239 (1536+d))=(61312, 101992576, 106946858067712, 178257315051884416) := by decide +kernel
private theorem cofactorSum1792 : moments 1048575 239 1792=(400624, 382073720, 400632904319144, 481038364107620060) := by
  rw [show 1792=1536+256 from rfl,moments_add,cofactorSum1536,cofactorChunk1536]
  decide +kernel
private theorem cofactorChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 239 (1792+d))=(61312, 117688448, 123405157050112, 237227432793788288) := by decide +kernel
private theorem cofactorSum2048 : moments 1048575 239 2048=(461936, 499762168, 524038061369256, 718265796901408348) := by
  rw [show 2048=1792+256 from rfl,moments_add,cofactorSum1792,cofactorChunk1792]
  decide +kernel
private theorem cofactorChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 239 (2048+d))=(61312, 133384320, 139863456032512, 304624199614680960) := by decide +kernel
private theorem cofactorSum2304 : moments 1048575 239 2304=(523248, 633146488, 663901517401768, 1022889996516089308) := by
  rw [show 2304=2048+256 from rfl,moments_add,cofactorSum2048,cofactorChunk2048]
  decide +kernel
private theorem cofactorChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 239 (2304+d))=(61312, 149080192, 156321755014912, 380447615514562432) := by decide +kernel
private theorem cofactorSum2560 : moments 1048575 239 2560=(584560, 782226680, 820223272416680, 1403337612030651740) := by
  rw [show 2560=2304+256 from rfl,moments_add,cofactorSum2304,cofactorChunk2304]
  decide +kernel
private theorem cofactorChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 239 (2560+d))=(61312, 164776064, 172780053997312, 464697680493432704) := by decide +kernel
private theorem cofactorSum2816 : moments 1048575 239 2816=(645872, 947002744, 993003326413992, 1868035292524084444) := by
  rw [show 2816=2560+256 from rfl,moments_add,cofactorSum2560,cofactorChunk2560]
  decide +kernel
private theorem cofactorChunk2816 : (∑ d∈Finset.range 5,momentsAt 1048575 239 (2816+d))=(1197, 3373146, 3536996424267, 9967258431775806) := by decide +kernel
private theorem cofactorSum2821 : moments 1048575 239 2821=(647069, 950375890, 996540322838259, 1878002550955860250) := by
  rw [show 2821=2816+5 from rfl,moments_add,cofactorSum2816,cofactorChunk2816]
  decide +kernel

private theorem cofactorMoments : moments 1048575 239 2821=(647069, 950375890, 996540322838259, 1878002550955860250) := cofactorSum2821
private theorem local_998_239 : rankKerD 998 239=212434619 ∧ localMoment 998 239=158873855022 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_999_239 : rankKerD 999 239=212884460 ∧ localMoment 999 239=159351447660 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1000_239 : rankKerD 1000 239=213334780 ∧ localMoment 1000 239=159829997340 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1000_240 : rankKerD 1000 240=214124460 ∧ localMoment 1000 240=160499178620 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1347_239 : rankKerD 1347 239=398516882 ∧ localMoment 1347 239=390399985268 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1350_240 : rankKerD 1350 240=401897885 ∧ localMoment 1350 240=394656036170 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private def sourcePart (q : ℕ) (W : ℤ) : ℤ :=
  (W+1)*((100000000*(q:ℤ)+1)*650853-q*957719596)-
    ((100000000*(q:ℤ)+1)*1004240748594940-q*1895888927603850340)

private def cofactorPart (q H : ℕ) (W WF : ℤ) : ℤ :=
  (W-WF+2)*((100000000*(q:ℤ)-H+1)*647069-q*950375890)-
    ((100000000*(q:ℤ)-H+1)*996540322838259-q*1878002550955860250)

/-- A lower bound on twice the exact quotient dimension surplus. -/
def margin (q H : ℕ) (WF n₀ n₁ n₃ : ℤ) : ℤ :=
  let W := 2964375999+700*n₃
  sourcePart q W-cofactorPart q H W WF-
    2*groupedCost 1000 240 350 q (100000000*q) H n₀ n₁ n₃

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
    let W := weight 1000 350 c3
    let T := 100000000 * q
    H ≤ T ∧ q * (240 + 2 * (1000 + 350)) ≤ T - H + 1 ∧ wf ≤ W ∧
      wY * 2825 ≤ W ∧ wY * (2825 - 5) ≤ W - wf ∧
      q * 2825 ≤ T + 1 ∧ q * (2825 - 5) ≤ T - H + 1 ∧
      (W : ℤ) = 2964375999 + 700 * (c3 : ℤ) := by
  dsimp only [weight, wY]
  have hpos : 1 ≤ 2 * (1000 * 1482188 + 350 * c3) := by omega
  rcases hq with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩ <;>
    (rw [Nat.cast_sub hpos]; push_cast; ring)

private theorem surplus_of_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hH : mixed q f.F≤106*q) (wcap : f.WF≤5872020)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3)) :
    Surplus f 1000 240 350 2825 (100000000*q) := by
  let W := weight 1000 350 (three f).card
  let H := mixed q f.F
  let T := 100000000*q
  have h3 : (three f).card = count f.k 3 := by
    unfold three count
    congr 1
  obtain ⟨ht, loc, hw, sw, cw, st, ct, wc0⟩ := high_weight_arith q H f.WF (three f).card hq hH wcap
  have hw' : f.WF ≤ W := hw
  have ht' : H ≤ T := ht
  have wc : (W:ℤ)=2964375999+700*(count f.k 3:ℤ) := by
    rw [← h3]
    exact wc0
  have se := dimension_eq_moments 1048575 W 240 q T 2825 1 (by decide) (by decide) sw st
  have ce := dimension_eq_moments 1048575 (W-f.WF) 239 q (T-H) 2820 2 (by decide) (by decide) cw ct
  dsimp only at se ce
  rw [sourceMoments] at se
  rw [cofactorMoments] at ce
  dsimp only at se ce
  zify [hw',ht'] at se ce
  have sl : (linearDimension wY W 240 q T 2825 1:ℤ)=sourcePart q W := by
    unfold sourcePart
    change (linearDimension 1048575 W 240 q (100000000*q) 2825 1:ℤ) = _
    dsimp only [T] at se
    push_cast at se
    linear_combination se
  have cl : (linearDimension wY (W-f.WF) 239 q (T-H) 2820 2:ℤ)=cofactorPart q H W f.WF := by
    unfold cofactorPart
    change (linearDimension 1048575 (W-f.WF) 239 q (100000000*q - H) 2820 2:ℤ) = _
    dsimp only [T] at ce
    push_cast at ce
    linear_combination ce
  apply surplus_of_linear f 1000 240 350 2825 T kcap ht loc sw cw
  dsimp only
  rw [sl,cl,wc]
  unfold margin at positive
  linarith only [positive]

attribute [local irreducible] rankKerD localMoment

private theorem encoded (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool) (WF n₀ n₁ n₃ : ℤ) :
    margin q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃=
      if q=1 then
        if upper=false then -357090365138687476472+64705947035834*WF+180030280514076*n₀+89967241215996*n₁-73351875954246*n₃
        else -357087274526613670438+64705881681865*WF+180030098681554*n₀+89967150348114*n₁-73343716793072*n₃
      else
        if upper=false then -714180726706440467530+129411893424599*WF+360060559227830*n₀+179934481532310*n₁-146703751174968*n₃
        else -714174545482292855462+129411762716661*WF+360060195562786*n₀+179934299796546*n₁-146687432852620*n₃
    := by
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [margin,sourcePart,cofactorPart,groupedCost,localCost,
      local_998_239.1, local_998_239.2, local_999_239.1, local_999_239.2, local_1000_239.1, local_1000_239.2, local_1000_240.1, local_1000_240.2, local_1347_239.1, local_1347_239.2, local_1350_240.1, local_1350_240.2] <;> ring

private def witness (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,32,1631739601,162,3396,430217,321872585,4060606061,0,0⟩
  else ⟨true,32,1631739601,162,3396,430217,321872585,4060606061,0,0⟩

theorem price (q : ℕ) (hq : q=1 ∨ q=2) :
    B6409CapSound.allowance 1000 3785 4130583639 5033040 q (100025440*q) (40000000000000000*q) (witness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem pay {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3) (hH : mixed q f.F≤106*q)
    (wcap : f.WF≤5872020) (ncap : (three f).card≤12258)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3))
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1482188≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤40000000000000000*q := by
  have wt : weight 1000 350 (three f).card+240*(f.WF-(wY-1))≤4130583639 := by
    unfold weight
    norm_num [wY]
    omega
  have ht : 100000000*q+240*mixed q f.F≤100025440*q := by omega
  exact labels_of_surplus hq f 1000 240 350 2825 (100000000*q) 4130583639 (100025440*q) 20971 (40000000000000000*q) (witness q)
    (by decide) (by decide) (hH.trans (Nat.mul_le_mul_right q (by decide))) kcap
    (surplus_of_margin hq f kcap hH wcap positive) wt ht (price q hq) S P Az deg van many agree bad forced gap

/-- The order-three-boosted ticket removes the high-weight part of the native shell. -/
theorem labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hlo : 5*q≤mixed q f.F) (hhi : mixed q f.F≤106*q)
    (ncap : (three f).card≤12258) (low : 5540541≤f.WF) (high : f.WF≤5872020)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1482188≤(Az z).card)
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
    have n3 : (count f.k 3:ℤ)≤12258 := by exact_mod_cast (h3 ▸ ncap)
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
    (ncap : (three f).card ≤ 12258) (low : 5540541 ≤ f.WF) (high : f.WF ≤ 5872020)
    (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1482188 ≤ (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i).card)
    (forced : ∀ P ∈ S, three f ⊆ Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i) :
    S.card ≤ 3785 := by
  classical
  have fp (upper : Bool) :
      0 < margin 1 ((if upper then 106 else 5) * 1) f.WF (count f.k 0) (count f.k 1) (count f.k 3) := by
    rw [encoded 1 (Or.inl rfl) upper]
    have wl : (5540541 : ℤ) ≤ f.WF := by exact_mod_cast low
    have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
    have n3 : (count f.k 3 : ℤ) ≤ 12258 := by exact_mod_cast (h3 ▸ ncap)
    have n0 : 0 ≤ (count f.k 0 : ℤ) := by positivity
    have n1 : 0 ≤ (count f.k 1 : ℤ) := by positivity
    cases upper <;> simp only [ite_true, ite_false, show (true = false) ↔ False by decide] <;>
      linarith only [wl, n3, n0, n1]
  have surp : Surplus f 1000 240 350 2825 (100000000 * 1) :=
    surplus_of_margin (Or.inl rfl) f kcap hhi high (margin_affine 1 _ hlo hhi (by decide) _ _ _ _ (fp false) (fp true))
  let H := mixed 1 f.F
  let W := weight 1000 350 (three f).card
  have hT : H ≤ 100000000 * 1 := hhi.trans (by decide)
  have budget := surp
  unfold Surplus at budget
  rw [← f.fw] at budget
  obtain ⟨Q, E, qn, qd, exc, zcap, _, _, roots⟩ := B6407MixedTotal.regular_capture_cleared
    (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 240) (q := 1) (T := 100000000 * 1) (H := H) (J := 2825)
    (by decide) (by decide) hT BinaryIRSProfile.domain (B6407HybridP64.linePow u (fun _ => 0) 1)
    (B6407HybridP64.linePow_natDegree_le u (fun _ => 0) 1) f.k (depth f 1000 350) (fun _ => 0)
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 1000 0 350 1482188 (by decide) (by decide)
    (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun i => by simp [depth]) (fun i => by simp) (by simp [W, weight])
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => r.elim0) (fun r => r.elim0) (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using budget)
  simp only [Fintype.card_fin, zero_mul] at exc
  have emp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
  have ht : 100000000 * 1 + 240 * H ≤ 100025440 := by omega
  have hroom : (∅ : Finset K).card + 100025440 < Fintype.card K := by
    rw [Finset.card_empty, zero_add, BF64.card_ext3]; decide
  exact (B6402ScalarEquation.count Q qn 100025440 (fun j a => (zcap j a).trans ht) ∅ hroom S fun z _ P hP => by
    have hvan : evalContact (evalZContact f.F z) P = 0 := by
      rw [lift, B6401FactorBound.evalZContact_cLiftZ]; exact onF P hP
    exact roots z (by simp [emp]) P (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i)
      (deg P hP) hvan (fun i => by rw [B6407HybridP64.eval_linePow]; simp) (many P hP) (forced P hP)).trans qd

end ProximityPrize.SubmissionBinaryLower.B6409HighWeight
