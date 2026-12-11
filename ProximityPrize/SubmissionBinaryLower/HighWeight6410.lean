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
private theorem sourceChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 100 (0+d))=(20728, 3116106, 3267469902300, 577309246558725) := by decide +kernel
private theorem sourceSum256 : moments 1048575 100 256=(20728, 3116106, 3267469902300, 577309246558725) := by
  simpa only [zero_add,moments] using sourceChunk0
private theorem sourceChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 100 (256+d))=(25728, 9866624, 10345893980800, 4114956774886400) := by decide +kernel
private theorem sourceSum512 : moments 1048575 100 512=(46456, 12982730, 13613363883100, 4692266021445125) := by
  rw [show 512=256+256 from rfl,moments_add,sourceSum256,sourceChunk256]
  decide +kernel
private theorem sourceChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 100 (512+d))=(25728, 16452992, 17252194806400, 11180067832089600) := by decide +kernel
private theorem sourceSum768 : moments 1048575 100 768=(72184, 29435722, 30865558689500, 15872333853534725) := by
  rw [show 768=512+256 from rfl,moments_add,sourceSum512,sourceChunk512]
  decide +kernel
private theorem sourceChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 100 (768+d))=(25728, 23039360, 24158495632000, 21781204912000000) := by decide +kernel
private theorem sourceSum1024 : moments 1048575 100 1024=(97912, 52475082, 55024054321500, 37653538765534725) := by
  rw [show 1024=768+256 from rfl,moments_add,sourceSum768,sourceChunk768]
  decide +kernel
private theorem sourceChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 100 (1024+d))=(25728, 29625728, 31064796457600, 35918368014617600) := by decide +kernel
private theorem sourceSum1280 : moments 1048575 100 1280=(123640, 82100810, 86088850779100, 73571906780152325) := by
  rw [show 1280=1024+256 from rfl,moments_add,sourceSum1024,sourceChunk1024]
  decide +kernel
private theorem sourceChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 100 (1280+d))=(25728, 36212096, 37971097283200, 53591557139942400) := by decide +kernel
private theorem sourceSum1536 : moments 1048575 100 1536=(149368, 118312906, 124059948062300, 127163463920094725) := by
  rw [show 1536=1280+256 from rfl,moments_add,sourceSum1280,sourceChunk1280]
  decide +kernel
private theorem sourceChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 100 (1536+d))=(25728, 42798464, 44877398108800, 74800772287974400) := by decide +kernel
private theorem sourceSum1792 : moments 1048575 100 1792=(175096, 161111370, 168937346171100, 201964236208069125) := by
  rw [show 1792=1536+256 from rfl,moments_add,sourceSum1536,sourceChunk1536]
  decide +kernel
private theorem sourceChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 100 (1792+d))=(25728, 49384832, 51783698934400, 99546013458713600) := by decide +kernel
private theorem sourceSum2048 : moments 1048575 100 2048=(200824, 210496202, 220721045105500, 301510249666782725) := by
  rw [show 2048=1792+256 from rfl,moments_add,sourceSum1792,sourceChunk1792]
  decide +kernel
private theorem sourceChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 100 (2048+d))=(25728, 55971200, 58689999760000, 127827280652160000) := by decide +kernel
private theorem sourceSum2304 : moments 1048575 100 2304=(226552, 266467402, 279411044865500, 429337530318942725) := by
  rw [show 2304=2048+256 from rfl,moments_add,sourceSum2048,sourceChunk2048]
  decide +kernel
private theorem sourceChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 100 (2304+d))=(25728, 62557568, 65596300585600, 159644573868313600) := by decide +kernel
private theorem sourceSum2560 : moments 1048575 100 2560=(252280, 329024970, 345007345451100, 588982104187256325) := by
  rw [show 2560=2304+256 from rfl,moments_add,sourceSum2304,sourceChunk2304]
  decide +kernel
private theorem sourceChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 100 (2560+d))=(25728, 69143936, 72502601411200, 194997893107174400) := by decide +kernel
private theorem sourceSum2816 : moments 1048575 100 2816=(278008, 398168906, 417509946862300, 783979997294430725) := by
  rw [show 2816=2560+256 from rfl,moments_add,sourceSum2560,sourceChunk2560]
  decide +kernel
private theorem sourceChunk2816 : (∑ d∈Finset.range 10,momentsAt 1048575 100 (2816+d))=(1005, 2834600, 2972290645000, 8383347064455750) := by decide +kernel
private theorem sourceSum2826 : moments 1048575 100 2826=(279013, 401003506, 420482237507300, 792363344358886475) := by
  rw [show 2826=2816+10 from rfl,moments_add,sourceSum2816,sourceChunk2816]
  decide +kernel

private theorem sourceMoments : moments 1048575 100 2826=(279013, 401003506, 420482237507300, 792363344358886475) := sourceSum2826
private theorem cofactorChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 99 (0+d))=(20572, 3088494, 3238516664922, 571852842493119) := by decide +kernel
private theorem cofactorSum256 : moments 1048575 99 256=(20572, 3088494, 3238516664922, 571852842493119) := by
  simpa only [zero_add,moments] using cofactorChunk0
private theorem cofactorChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 99 (256+d))=(25472, 9768576, 10243083324672, 4074114368962176) := by decide +kernel
private theorem cofactorSum512 : moments 1048575 99 512=(46044, 12857070, 13481599989594, 4645967211455295) := by
  rw [show 512=256+256 from rfl,moments_add,cofactorSum256,cofactorChunk256]
  decide +kernel
private theorem cofactorChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 99 (512+d))=(25472, 16289408, 17080664739072, 11068994194439808) := by decide +kernel
private theorem cofactorSum768 : moments 1048575 99 768=(71516, 29146478, 30562264728666, 15714961405895103) := by
  rw [show 768=512+256 from rfl,moments_add,cofactorSum512,cofactorChunk512]
  decide +kernel
private theorem cofactorChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 99 (768+d))=(25472, 22810240, 23918246153472, 21564715704090240) := by decide +kernel
private theorem cofactorSum1024 : moments 1048575 99 1024=(96988, 51956718, 54480510882138, 37279677109985343) := by
  rw [show 1024=768+256 from rfl,moments_add,cofactorSum768,cofactorChunk768]
  decide +kernel
private theorem cofactorChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 99 (1024+d))=(25472, 29331072, 30755827567872, 35561278897913472) := by decide +kernel
private theorem cofactorSum1280 : moments 1048575 99 1280=(122460, 81287790, 85236338450010, 72840956007898815) := by
  rw [show 1280=1024+256 from rfl,moments_add,cofactorSum1024,cofactorChunk1024]
  decide +kernel
private theorem cofactorChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 99 (1280+d))=(25472, 35851904, 37593408982272, 53058683775909504) := by decide +kernel
private theorem cofactorSum1536 : moments 1048575 99 1536=(147932, 117139694, 122829747432282, 125899639783808319) := by
  rw [show 1536=1280+256 from rfl,moments_add,cofactorSum1280,cofactorChunk1280]
  decide +kernel
private theorem cofactorChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 99 (1536+d))=(25472, 42372736, 44430990396672, 74056930338078336) := by decide +kernel
private theorem cofactorSum1792 : moments 1048575 99 1792=(173404, 159512430, 167260737828954, 199956570121886655) := by
  rw [show 1792=1536+256 from rfl,moments_add,cofactorSum1536,cofactorChunk1536]
  decide +kernel
private theorem cofactorChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 99 (1792+d))=(25472, 48893568, 51268571811072, 98556018584419968) := by decide +kernel
private theorem cofactorSum2048 : moments 1048575 99 2048=(198876, 208405998, 218529309640026, 298512588706306623) := by
  rw [show 2048=1792+256 from rfl,moments_add,cofactorSum1792,cofactorChunk1792]
  decide +kernel
private theorem cofactorChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 99 (2048+d))=(25472, 55414400, 58106153225472, 126555948514934400) := by decide +kernel
private theorem cofactorSum2304 : moments 1048575 99 2304=(224348, 263820398, 276635462865498, 425068537221241023) := by
  rw [show 2304=2048+256 from rfl,moments_add,cofactorSum2048,cofactorChunk2048]
  decide +kernel
private theorem cofactorChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 99 (2304+d))=(25472, 61935232, 64943734639872, 158056720129621632) := by decide +kernel
private theorem cofactorSum2560 : moments 1048575 99 2560=(249820, 325755630, 341579197505370, 583125257350862655) := by
  rw [show 2560=2304+256 from rfl,moments_add,cofactorSum2304,cofactorChunk2304]
  decide +kernel
private theorem cofactorChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 99 (2560+d))=(25472, 68456064, 71781316054272, 193058333428481664) := by decide +kernel
private theorem cofactorSum2816 : moments 1048575 99 2816=(275292, 394211694, 413360513559642, 776183590779344319) := by
  rw [show 2816=2560+256 from rfl,moments_add,cofactorSum2560,cofactorChunk2560]
  decide +kernel
private theorem cofactorChunk2816 : (∑ d∈Finset.range 5,momentsAt 1048575 99 (2816+d))=(497, 1400546, 1468577497497, 4138452428132946) := by decide +kernel
private theorem cofactorSum2821 : moments 1048575 99 2821=(275789, 395612240, 414829091057139, 780322043207477265) := by
  rw [show 2821=2816+5 from rfl,moments_add,cofactorSum2816,cofactorChunk2816]
  decide +kernel

private theorem cofactorMoments : moments 1048575 99 2821=(275789, 395612240, 414829091057139, 780322043207477265) := cofactorSum2821
private theorem local_998_99 : rankKerD 998 99=94423299 ∧ localMoment 998 99=65944923927 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_999_99 : rankKerD 999 99=94617150 ∧ localMoment 999 99=66143332275 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1000_99 : rankKerD 1000 99=94811200 ∧ localMoment 1000 99=66342138225 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1000_100 : rankKerD 1000 100=95717150 ∧ localMoment 1000 100=67009065925 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1347_99 : rankKerD 1347 99=174161772 ∧ localMoment 1347 99=162129758083 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1350_100 : rankKerD 1350 100=176646075 ∧ localMoment 1350 100=164855934975 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private def sourcePart (q : ℕ) (W : ℤ) : ℤ :=
  (W+1)*((100000000*(q:ℤ)+1)*279013-q*401003506)-
    ((100000000*(q:ℤ)+1)*420482237507300-q*792363344358886475)

private def cofactorPart (q H : ℕ) (W WF : ℤ) : ℤ :=
  (W-WF+2)*((100000000*(q:ℤ)-H+1)*275789-q*395612240)-
    ((100000000*(q:ℤ)-H+1)*414829091057139-q*780322043207477265)

/-- A lower bound on twice the exact quotient dimension surplus. -/
def margin (q H : ℕ) (WF n₀ n₁ n₃ : ℤ) : ℤ :=
  let W := 2963573999+700*n₃
  sourcePart q W-cofactorPart q H W WF-
    2*groupedCost 1000 100 350 q (100000000*q) H n₀ n₁ n₃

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
    H ≤ T ∧ q * (100 + 2 * (1000 + 350)) ≤ T - H + 1 ∧ wf ≤ W ∧
      wY * 2825 ≤ W ∧ wY * (2825 - 5) ≤ W - wf ∧
      q * 2825 ≤ T + 1 ∧ q * (2825 - 5) ≤ T - H + 1 ∧
      (W : ℤ) = 2963573999 + 700 * (c3 : ℤ) := by
  dsimp only [weight, wY]
  have hpos : 1 ≤ 2 * (1000 * 1481787 + 350 * c3) := by omega
  rcases hq with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩ <;>
    (rw [Nat.cast_sub hpos]; push_cast; ring)

private theorem surplus_of_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hH : mixed q f.F≤106*q) (wcap : f.WF≤5872020)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3)) :
    Surplus f 1000 100 350 2825 (100000000*q) := by
  let W := weight 1000 350 (three f).card
  let H := mixed q f.F
  let T := 100000000*q
  have h3 : (three f).card = count f.k 3 := by
    unfold three count
    congr 1
  obtain ⟨ht, loc, hw, sw, cw, st, ct, wc0⟩ := high_weight_arith q H f.WF (three f).card hq hH wcap
  have hw' : f.WF ≤ W := hw
  have ht' : H ≤ T := ht
  have wc : (W:ℤ)=2963573999+700*(count f.k 3:ℤ) := by
    rw [← h3]
    exact wc0
  have se := dimension_eq_moments 1048575 W 100 q T 2825 1 (by decide) (by decide) sw st
  have ce := dimension_eq_moments 1048575 (W-f.WF) 99 q (T-H) 2820 2 (by decide) (by decide) cw ct
  dsimp only at se ce
  rw [sourceMoments] at se
  rw [cofactorMoments] at ce
  dsimp only at se ce
  zify [hw',ht'] at se ce
  have sl : (linearDimension wY W 100 q T 2825 1:ℤ)=sourcePart q W := by
    unfold sourcePart
    change (linearDimension 1048575 W 100 q (100000000*q) 2825 1:ℤ) = _
    dsimp only [T] at se
    push_cast at se
    linear_combination se
  have cl : (linearDimension wY (W-f.WF) 99 q (T-H) 2820 2:ℤ)=cofactorPart q H W f.WF := by
    unfold cofactorPart
    change (linearDimension 1048575 (W-f.WF) 99 q (100000000*q - H) 2820 2:ℤ) = _
    dsimp only [T] at ce
    push_cast at ce
    linear_combination ce
  apply surplus_of_linear f 1000 100 350 2825 T kcap ht loc sw cw
  dsimp only
  rw [sl,cl,wc]
  unfold margin at positive
  linarith only [positive]

attribute [local irreducible] rankKerD localMoment

private theorem encoded (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool) (WF n₀ n₁ n₃ : ℤ) :
    margin q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃=
      if q=1 then
        if upper=false then -152538299509955379042+27578503284604*WF+77579402468196*n₀+38769801632496*n₁-12410682063746*n₃
        else -152537647858115387888+27578475429915*WF+77579324112194*n₀+38769762474594*n₁-12407290952992*n₃
      else
        if upper=false then -305076597494522183430+55157006293419*WF+155158804160590*n₀+77539602877290*n₁-24821364003388*n₃
        else -305075294190842201122+55156950584041*WF+155158647448586*n₀+77539524561486*n₁-24814581781880*n₃
    := by
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [margin,sourcePart,cofactorPart,groupedCost,localCost,
      local_998_99.1, local_998_99.2, local_999_99.1, local_999_99.2, local_1000_99.1, local_1000_99.2, local_1000_100.1, local_1000_100.2, local_1347_99.1, local_1347_99.2, local_1350_100.1, local_1350_100.2] <;> ring

private def witness (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,12,1475723920,150,8640,424572,152077336,11220432356,0,0⟩ else ⟨true,12,1475723920,150,8640,424572,152077336,11220432356,0,0⟩

theorem price (q : ℕ) (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 1000 3225 3458903599 2097100 q (100010600*q) (40000000000000000*q) (witness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem pay {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3) (hH : mixed q f.F≤106*q)
    (wcap : f.WF≤5872020) (ncap : (three f).card≤18550)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3))
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481787≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤40000000000000000*q := by
  have wt : weight 1000 350 (three f).card+100*(f.WF-(wY-1))≤3458903599 := by
    unfold weight
    norm_num [wY]
    omega
  have ht : 100000000*q+100*mixed q f.F≤100010600*q := by omega
  exact labels_of_surplus hq f 1000 100 350 2825 (100000000*q) 3458903599 (100010600*q) 20971 (40000000000000000*q) (witness q)
    (by decide) (by decide) (hH.trans (Nat.mul_le_mul_right q (by decide))) kcap
    (surplus_of_margin hq f kcap hH wcap positive) wt ht (price q hq) S P Az deg van many agree bad forced gap

/-- The order-three-boosted ticket removes the high-weight part of the native shell. -/
theorem labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hlo : 5*q≤mixed q f.F) (hhi : mixed q f.F≤106*q)
    (ncap : (three f).card≤18550) (low : 5540541≤f.WF) (high : f.WF≤5872020)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481787≤(Az z).card)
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
    have n3 : (count f.k 3:ℤ)≤18550 := by exact_mod_cast (h3 ▸ ncap)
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
    (ncap : (three f).card ≤ 18550) (low : 5540541 ≤ f.WF) (high : f.WF ≤ 5872020)
    (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481787 ≤ (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i).card)
    (forced : ∀ P ∈ S, three f ⊆ Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i) :
    S.card ≤ 3785 := by
  classical
  have fp (upper : Bool) :
      0 < margin 1 ((if upper then 106 else 5) * 1) f.WF (count f.k 0) (count f.k 1) (count f.k 3) := by
    rw [encoded 1 (Or.inl rfl) upper]
    have wl : (5540541 : ℤ) ≤ f.WF := by exact_mod_cast low
    have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
    have n3 : (count f.k 3 : ℤ) ≤ 18550 := by exact_mod_cast (h3 ▸ ncap)
    have n0 : 0 ≤ (count f.k 0 : ℤ) := by positivity
    have n1 : 0 ≤ (count f.k 1 : ℤ) := by positivity
    cases upper <;> simp only [ite_true, ite_false, show (true = false) ↔ False by decide] <;>
      linarith only [wl, n3, n0, n1]
  have surp : Surplus f 1000 100 350 2825 (100000000 * 1) :=
    surplus_of_margin (Or.inl rfl) f kcap hhi high (margin_affine 1 _ hlo hhi (by decide) _ _ _ _ (fp false) (fp true))
  let H := mixed 1 f.F
  let W := weight 1000 350 (three f).card
  have hT : H ≤ 100000000 * 1 := hhi.trans (by decide)
  have budget := surp
  unfold Surplus at budget
  rw [← f.fw] at budget
  obtain ⟨Q, E, qn, qd, exc, zcap, _, _, roots⟩ := B6407MixedTotal.regular_capture_cleared
    (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 100) (q := 1) (T := 100000000 * 1) (H := H) (J := 2825)
    (by decide) (by decide) hT BinaryIRSProfile.domain (B6407HybridP64.linePow u (fun _ => 0) 1)
    (B6407HybridP64.linePow_natDegree_le u (fun _ => 0) 1) f.k (depth f 1000 350) (fun _ => 0)
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 1000 0 350 1481787 (by decide) (by decide)
    (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun i => by simp [depth]) (fun i => by simp) (by simp [W, weight])
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => r.elim0) (fun r => r.elim0) (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using budget)
  simp only [Fintype.card_fin, zero_mul] at exc
  have emp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
  have ht : 100000000 * 1 + 100 * H ≤ 100010600 := by omega
  have hroom : (∅ : Finset K).card + 100010600 < Fintype.card K := by
    rw [Finset.card_empty, zero_add, BF64.card_ext3]; decide
  exact ((B6402ScalarEquation.count Q qn 100010600 (fun j a => (zcap j a).trans ht) ∅ hroom S fun z _ P hP => by
    have hvan : evalContact (evalZContact f.F z) P = 0 := by
      rw [lift, B6401FactorBound.evalZContact_cLiftZ]; exact onF P hP
    exact roots z (by simp [emp]) P (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i)
      (deg P hP) hvan (fun i => by rw [B6407HybridP64.eval_linePow]; simp) (many P hP) (forced P hP)).trans qd).trans (by decide)

end ProximityPrize.SubmissionBinaryLower.B6410HighWeight
