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
private theorem sourceChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (0+d))=(31328, 5220956, 5474561484400, 1030437155355950) := by decide +kernel
private theorem sourceSum256 : moments 1048575 200 256=(31328, 5220956, 5474561484400, 1030437155355950) := by
  simpa only [zero_add,moments] using sourceChunk0
private theorem sourceChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (256+d))=(51328, 19684224, 20640380060800, 8209491360172800) := by decide +kernel
private theorem sourceSum512 : moments 1048575 200 512=(82656, 24905180, 26114941545200, 9239928515528750) := by
  rw [show 512=256+256 from rfl,moments_add,sourceSum256,sourceChunk256]
  decide +kernel
private theorem sourceChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (512+d))=(51328, 32824192, 34418622006400, 22304597200096000) := by decide +kernel
private theorem sourceSum768 : moments 1048575 200 768=(133984, 57729372, 60533563551600, 31544525715624750) := by
  rw [show 768=512+256 from rfl,moments_add,sourceSum512,sourceChunk512]
  decide +kernel
private theorem sourceChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (768+d))=(51328, 45964160, 48196863952000, 43454162916166400) := by decide +kernel
private theorem sourceSum1024 : moments 1048575 200 1024=(185312, 103693532, 108730427503600, 74998688631791150) := by
  rw [show 1024=768+256 from rfl,moments_add,sourceSum768,sourceChunk768]
  decide +kernel
private theorem sourceChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (1024+d))=(51328, 59104128, 61975105897600, 71658188508384000) := by decide +kernel
private theorem sourceSum1280 : moments 1048575 200 1280=(236640, 162797660, 170705533401200, 146656877140175150) := by
  rw [show 1280=1024+256 from rfl,moments_add,sourceSum1024,sourceChunk1024]
  decide +kernel
private theorem sourceChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (1280+d))=(51328, 72244096, 75753347843200, 106916673976748800) := by decide +kernel
private theorem sourceSum1536 : moments 1048575 200 1536=(287968, 235041756, 246458881244400, 253573551116923950) := by
  rw [show 1536=1280+256 from rfl,moments_add,sourceSum1280,sourceChunk1280]
  decide +kernel
private theorem sourceChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (1536+d))=(51328, 85384064, 89531589788800, 149229619321260800) := by decide +kernel
private theorem sourceSum1792 : moments 1048575 200 1792=(339296, 320425820, 335990471033200, 402803170438184750) := by
  rw [show 1792=1536+256 from rfl,moments_add,sourceSum1536,sourceChunk1536]
  decide +kernel
private theorem sourceChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (1792+d))=(51328, 98524032, 103309831734400, 198597024541920000) := by decide +kernel
private theorem sourceSum2048 : moments 1048575 200 2048=(390624, 418949852, 439300302767600, 601400194980104750) := by
  rw [show 2048=1792+256 from rfl,moments_add,sourceSum1792,sourceChunk1792]
  decide +kernel
private theorem sourceChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (2048+d))=(51328, 111664000, 117088073680000, 255018889638726400) := by decide +kernel
private theorem sourceSum2304 : moments 1048575 200 2304=(441952, 530613852, 556388376447600, 856419084618831150) := by
  rw [show 2304=2048+256 from rfl,moments_add,sourceSum2048,sourceChunk2048]
  decide +kernel
private theorem sourceChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (2304+d))=(51328, 124803968, 130866315625600, 318495214611680000) := by decide +kernel
private theorem sourceSum2560 : moments 1048575 200 2560=(493280, 655417820, 687254692073200, 1174914299230511150) := by
  rw [show 2560=2304+256 from rfl,moments_add,sourceSum2304,sourceChunk2304]
  decide +kernel
private theorem sourceChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 200 (2560+d))=(51328, 137943936, 144644557571200, 389025999460780800) := by decide +kernel
private theorem sourceSum2816 : moments 1048575 200 2816=(544608, 793361756, 831899249644400, 1563940298691291950) := by
  rw [show 2816=2560+256 from rfl,moments_add,sourceSum2560,sourceChunk2560]
  decide +kernel
private theorem sourceChunk2816 : (∑ d∈Finset.range 10,momentsAt 1048575 200 (2816+d))=(2005, 5655100, 5929796282500, 16725000365768500) := by decide +kernel
private theorem sourceSum2826 : moments 1048575 200 2826=(546613, 799016856, 837829045926900, 1580665299057060450) := by
  rw [show 2826=2816+10 from rfl,moments_add,sourceSum2816,sourceChunk2816]
  decide +kernel

private theorem sourceMoments : moments 1048575 200 2826=(546613, 799016856, 837829045926900, 1580665299057060450) := sourceSum2826
private theorem cofactorChunk0 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (0+d))=(31272, 5208244, 5461232010172, 1027396038733994) := by decide +kernel
private theorem cofactorSum256 : moments 1048575 199 256=(31272, 5208244, 5461232010172, 1027396038733994) := by
  simpa only [zero_add,moments] using cofactorChunk0
private theorem cofactorChunk256 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (256+d))=(51072, 19586176, 20537569430272, 8168648964053376) := by decide +kernel
private theorem cofactorSum512 : moments 1048575 199 512=(82344, 24794420, 25998801440444, 9196045002787370) := by
  rw [show 512=256+256 from rfl,moments_add,cofactorSum256,cofactorChunk256]
  decide +kernel
private theorem cofactorChunk512 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (512+d))=(51072, 32660608, 34247091964672, 22193523578804608) := by decide +kernel
private theorem cofactorSum768 : moments 1048575 199 768=(133416, 57455028, 60245893405116, 31389568581591978) := by
  rw [show 768=512+256 from rfl,moments_add,cofactorSum512,cofactorChunk512]
  decide +kernel
private theorem cofactorChunk768 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (768+d))=(51072, 45735040, 47956614499072, 43237673731168640) := by decide +kernel
private theorem cofactorSum1024 : moments 1048575 199 1024=(184488, 103190068, 108202507904188, 74627242312760618) := by
  rw [show 1024=768+256 from rfl,moments_add,cofactorSum768,cofactorChunk768]
  decide +kernel
private theorem cofactorChunk1024 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (1024+d))=(51072, 58809472, 61666137033472, 71301099421145472) := by decide +kernel
private theorem cofactorSum1280 : moments 1048575 199 1280=(235560, 161999540, 169868644937660, 145928341733906090) := by
  rw [show 1280=1024+256 from rfl,moments_add,cofactorSum1024,cofactorChunk1024]
  decide +kernel
private theorem cofactorChunk1280 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (1280+d))=(51072, 71883904, 75375659567872, 106383800648735104) := by decide +kernel
private theorem cofactorSum1536 : moments 1048575 199 1536=(286632, 233883444, 245244304505532, 252312142382641194) := by
  rw [show 1536=1280+256 from rfl,moments_add,cofactorSum1280,cofactorChunk1280]
  decide +kernel
private theorem cofactorChunk1536 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (1536+d))=(51072, 84958336, 89085182102272, 148485777413937536) := by decide +kernel
private theorem cofactorSum1792 : moments 1048575 199 1792=(337704, 318841780, 334329486607804, 400797919796578730) := by
  rw [show 1792=1536+256 from rfl,moments_add,cofactorSum1536,cofactorChunk1536]
  decide +kernel
private theorem cofactorChunk1792 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (1792+d))=(51072, 98032768, 102794704636672, 197607029716752768) := by decide +kernel
private theorem cofactorSum2048 : moments 1048575 199 2048=(388776, 416874548, 437124191244476, 598404949513331498) := by
  rw [show 2048=1792+256 from rfl,moments_add,cofactorSum1792,cofactorChunk1792]
  decide +kernel
private theorem cofactorChunk2048 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (2048+d))=(51072, 111107200, 116504227171072, 253747557557180800) := by decide +kernel
private theorem cofactorSum2304 : moments 1048575 199 2304=(439848, 527981748, 553628418415548, 852152507070512298) := by
  rw [show 2304=2048+256 from rfl,moments_add,cofactorSum2048,cofactorChunk2048]
  decide +kernel
private theorem cofactorChunk2304 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (2304+d))=(51072, 124181632, 130213749705472, 316907360935221632) := by decide +kernel
private theorem cofactorSum2560 : moments 1048575 199 2560=(490920, 652163380, 683842168121020, 1169059868005733930) := by
  rw [show 2560=2304+256 from rfl,moments_add,cofactorSum2304,cofactorChunk2304]
  decide +kernel
private theorem cofactorChunk2560 : (∑ d∈Finset.range 256,momentsAt 1048575 199 (2560+d))=(51072, 137256064, 143923272239872, 387086439850875264) := by decide +kernel
private theorem cofactorSum2816 : moments 1048575 199 2816=(541992, 789419444, 827765440360892, 1556146307856609194) := by
  rw [show 2816=2560+256 from rfl,moments_add,cofactorSum2560,cofactorChunk2560]
  decide +kernel
private theorem cofactorChunk2816 : (∑ d∈Finset.range 5,momentsAt 1048575 199 (2816+d))=(997, 2809546, 2946019598047, 8301885316057846) := by decide +kernel
private theorem cofactorSum2821 : moments 1048575 199 2821=(542989, 792228990, 830711459958939, 1564448193172667040) := by
  rw [show 2821=2816+5 from rfl,moments_add,cofactorSum2816,cofactorChunk2816]
  decide +kernel

private theorem cofactorMoments : moments 1048575 199 2821=(542989, 792228990, 830711459958939, 1564448193172667040) := cofactorSum2821
private theorem local_998_199 : rankKerD 998 199=180355099 ∧ localMoment 998 199=132288007352 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_999_199 : rankKerD 999 199=180733800 ∧ localMoment 999 199=132685831050 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1000_199 : rankKerD 1000 199=181112900 ∧ localMoment 1000 199=133084451950 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1000_200 : rankKerD 1000 200=181933800 ∧ localMoment 1000 200=133752631350 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1247_199 : rankKerD 1247 199=286971172 ∧ localMoment 1247 199=257989132058 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem local_1250_200 : rankKerD 1250 200=289740175 ∧ localMoment 1250 200=261158664600 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

private def sourcePart (q : ℕ) (W : ℤ) : ℤ :=
  (W+1)*((100000000*(q:ℤ)+1)*546613-q*799016856)-
    ((100000000*(q:ℤ)+1)*837829045926900-q*1580665299057060450)

private def cofactorPart (q H : ℕ) (W WF : ℤ) : ℤ :=
  (W-WF+2)*((100000000*(q:ℤ)-H+1)*542989-q*792228990)-
    ((100000000*(q:ℤ)-H+1)*830711459958939-q*1564448193172667040)

/-- A lower bound on twice the exact quotient dimension surplus. -/
def margin (q H : ℕ) (WF n₀ n₁ n₃ : ℤ) : ℤ :=
  let W := 2963733999+500*n₃
  sourcePart q W-cofactorPart q H W WF-
    2*groupedCost 1000 200 250 q (100000000*q) H n₀ n₁ n₃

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
    let W := weight 1000 250 c3
    let T := 100000000 * q
    H ≤ T ∧ q * (200 + 2 * (1000 + 250)) ≤ T - H + 1 ∧ wf ≤ W ∧
      wY * 2825 ≤ W ∧ wY * (2825 - 5) ≤ W - wf ∧
      q * 2825 ≤ T + 1 ∧ q * (2825 - 5) ≤ T - H + 1 ∧
      (W : ℤ) = 2963733999 + 500 * (c3 : ℤ) := by
  dsimp only [weight, wY]
  have hpos : 1 ≤ 2 * (1000 * 1481867 + 250 * c3) := by omega
  rcases hq with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩ <;>
    (rw [Nat.cast_sub hpos]; push_cast; ring)

private theorem surplus_of_margin {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hH : mixed q f.F≤106*q) (wcap : f.WF≤5872020)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3)) :
    Surplus f 1000 200 250 2825 (100000000*q) := by
  let W := weight 1000 250 (three f).card
  let H := mixed q f.F
  let T := 100000000*q
  have h3 : (three f).card = count f.k 3 := by
    unfold three count
    congr 1
  obtain ⟨ht, loc, hw, sw, cw, st, ct, wc0⟩ := high_weight_arith q H f.WF (three f).card hq hH wcap
  have hw' : f.WF ≤ W := hw
  have ht' : H ≤ T := ht
  have wc : (W:ℤ)=2963733999+500*(count f.k 3:ℤ) := by
    rw [← h3]
    exact wc0
  have se := dimension_eq_moments 1048575 W 200 q T 2825 1 (by decide) (by decide) sw st
  have ce := dimension_eq_moments 1048575 (W-f.WF) 199 q (T-H) 2820 2 (by decide) (by decide) cw ct
  dsimp only at se ce
  rw [sourceMoments] at se
  rw [cofactorMoments] at ce
  dsimp only at se ce
  zify [hw',ht'] at se ce
  have sl : (linearDimension wY W 200 q T 2825 1:ℤ)=sourcePart q W := by
    unfold sourcePart
    change (linearDimension 1048575 W 200 q (100000000*q) 2825 1:ℤ) = _
    dsimp only [T] at se
    push_cast at se
    linear_combination se
  have cl : (linearDimension wY (W-f.WF) 199 q (T-H) 2820 2:ℤ)=cofactorPart q H W f.WF := by
    unfold cofactorPart
    change (linearDimension 1048575 (W-f.WF) 199 q (100000000*q - H) 2820 2:ℤ) = _
    dsimp only [T] at ce
    push_cast at ce
    linear_combination ce
  apply surplus_of_linear f 1000 200 250 2825 T kcap ht loc sw cw
  dsimp only
  rw [sl,cl,wc]
  unfold margin at positive
  linarith only [positive]

attribute [local irreducible] rankKerD localMoment

private theorem encoded (q : ℕ) (hq : q=1 ∨ q=2) (upper : Bool) (WF n₀ n₁ n₃ : ℤ) :
    margin q ((if upper then 106 else 5)*q) WF n₀ n₁ n₃=
      if q=1 then
        if upper=false then -299854291151306358492+54298105599054*WF+151558601048396*n₀+75739401322996*n₁-56860093372746*n₃
        else -299852059113082609138+54298050757165*WF+151558447972594*n₀+75739324825394*n₁-56854208874992*n₃
      else
        if upper=false then -599708579304046302930+108596210655119*WF+303117200581190*n₀+151478801888590*n₁-113720186176888*n₃
        else -599704115227598804222+108596100971341*WF+303116894429586*n₀+151478648893386*n₁-113708417181380*n₃
    := by
  rcases hq with rfl|rfl <;> cases upper <;>
    norm_num [margin,sourcePart,cofactorPart,groupedCost,localCost,
      local_998_199.1, local_998_199.2, local_999_199.1, local_999_199.2, local_1000_199.1, local_1000_199.2, local_1000_200.1, local_1000_200.2, local_1247_199.1, local_1247_199.2, local_1250_200.1, local_1250_200.2] <;> ring

private def witness (q : ℕ) : B6407IntFarkas.CapWitness :=
  if q=1 then ⟨true,24,1679734866,150,4478,428814,273670957,5732360093,0,0⟩ else ⟨true,24,1679734866,150,4478,428814,273670957,5732360093,0,0⟩

theorem price (q : ℕ) (hq : q=1 ∨ q=2) :
    B6410CapSound.allowance 1000 3625 3937049199 4194200 q (100021200*q) (40000000000000000*q) (witness q)=true := by
  rcases hq with rfl|rfl <;> decide +kernel

private theorem pay {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3) (hH : mixed q f.F≤106*q)
    (wcap : f.WF≤5872020) (ncap : (three f).card≤17252)
    (positive : 0<margin q (mixed q f.F) f.WF (count f.k 0) (count f.k 1) (count f.k 3))
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481867≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,three f⊆Az z)
    (gap : ∀ z∈S,G_val f.WF f.k (Az z)≤20971) :
    S.card≤40000000000000000*q := by
  have wt : weight 1000 250 (three f).card+200*(f.WF-(wY-1))≤3937049199 := by
    unfold weight
    norm_num [wY]
    omega
  have ht : 100000000*q+200*mixed q f.F≤100021200*q := by omega
  exact labels_of_surplus hq f 1000 200 250 2825 (100000000*q) 3937049199 (100021200*q) 20971 (40000000000000000*q) (witness q)
    (by decide) (by decide) (hH.trans (Nat.mul_le_mul_right q (by decide))) kcap
    (surplus_of_margin hq f kcap hH wcap positive) wt ht (price q hq) S P Az deg van many agree bad forced gap

/-- The order-three-boosted ticket removes the high-weight part of the native shell. -/
theorem labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (kcap : ∀ i,f.k i≤3)
    (hlo : 5*q≤mixed q f.F) (hhi : mixed q f.F≤106*q)
    (ncap : (three f).card≤17252) (low : 5540541≤f.WF) (high : f.WF≤5872020)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481867≤(Az z).card)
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
    have n3 : (count f.k 3:ℤ)≤17252 := by exact_mod_cast (h3 ▸ ncap)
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
    (ncap : (three f).card ≤ 17252) (low : 5540541 ≤ f.WF) (high : f.WF ≤ 5872020)
    (S : Finset (K[X]))
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481867 ≤ (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i).card)
    (forced : ∀ P ∈ S, three f ⊆ Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i) :
    S.card ≤ 3785 := by
  classical
  have fp (upper : Bool) :
      0 < margin 1 ((if upper then 106 else 5) * 1) f.WF (count f.k 0) (count f.k 1) (count f.k 3) := by
    rw [encoded 1 (Or.inl rfl) upper]
    have wl : (5540541 : ℤ) ≤ f.WF := by exact_mod_cast low
    have h3 : (three f).card = count f.k 3 := by unfold three count; congr 1
    have n3 : (count f.k 3 : ℤ) ≤ 17252 := by exact_mod_cast (h3 ▸ ncap)
    have n0 : 0 ≤ (count f.k 0 : ℤ) := by positivity
    have n1 : 0 ≤ (count f.k 1 : ℤ) := by positivity
    cases upper <;> simp only [ite_true, ite_false, show (true = false) ↔ False by decide] <;>
      linarith only [wl, n3, n0, n1]
  have surp : Surplus f 1000 200 250 2825 (100000000 * 1) :=
    surplus_of_margin (Or.inl rfl) f kcap hhi high (margin_affine 1 _ hlo hhi (by decide) _ _ _ _ (fp false) (fp true))
  let H := mixed 1 f.F
  let W := weight 1000 250 (three f).card
  have hT : H ≤ 100000000 * 1 := hhi.trans (by decide)
  have budget := surp
  unfold Surplus at budget
  rw [← f.fw] at budget
  obtain ⟨Q, E, qn, qd, exc, zcap, _, _, roots⟩ := B6407MixedTotal.regular_capture_cleared
    (R := Fin 0) (w := wY) (W := W) (WF := f.WF) (s := 200) (q := 1) (T := 100000000 * 1) (H := H) (J := 2825)
    (by decide) (by decide) hT BinaryIRSProfile.domain (B6407HybridP64.linePow u (fun _ => 0) 1)
    (B6407HybridP64.linePow_natDegree_le u (fun _ => 0) 1) f.k (depth f 1000 250) (fun _ => 0)
    Fin.elim0 (fun _ => 0) (fun _ h => (h rfl).elim) ∅ (three f) 1000 0 250 1481867 (by decide) (by decide)
    (fun _ h => (Finset.notMem_empty _ h).elim)
    (fun i => by simp [depth]) (fun i => by simp) (by simp [W, weight])
    f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
    (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
    (fun r => r.elim0) (fun r => r.elim0) (by simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using budget)
  simp only [Fintype.card_fin, zero_mul] at exc
  have emp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero exc)
  have ht : 100000000 * 1 + 200 * H ≤ 100021200 := by omega
  have hroom : (∅ : Finset K).card + 100021200 < Fintype.card K := by
    rw [Finset.card_empty, zero_add, BF64.card_ext3]; decide
  exact ((B6402ScalarEquation.count Q qn 100021200 (fun j a => (zcap j a).trans ht) ∅ hroom S fun z _ P hP => by
    have hvan : evalContact (evalZContact f.F z) P = 0 := by
      rw [lift, B6401FactorBound.evalZContact_cLiftZ]; exact onF P hP
    exact roots z (by simp [emp]) P (Finset.univ.filter fun i : I => P.eval (BinaryIRSProfile.domain i) = u i)
      (deg P hP) hvan (fun i => by rw [B6407HybridP64.eval_linePow]; simp) (many P hP) (forced P hP)).trans qd).trans (by decide)

end ProximityPrize.SubmissionBinaryLower.B6410HighWeight
