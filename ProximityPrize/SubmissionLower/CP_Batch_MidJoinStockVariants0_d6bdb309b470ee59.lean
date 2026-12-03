import ProximityPrize.SubmissionLower.CP_MidJoinStockFast
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockFreeRows0_b4ef5cc009453c8a
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockPhysical32_a582b04017a8037b
set_option Elab.async false
theorem speedCardI_v0 : Fintype.card K1.I = 2^18 := Fintype.card_fin _
theorem speedSeedWeight_v0 (d U : ℕ) : Checkpoint.MidJoinStockWords.Rates.seedWeight d U =
    ⌈Research6969.MarkedAdaptive.price (2^18) d 179720 * (U:ℚ)⌉₊ + 4 := by
  unfold Checkpoint.MidJoinStockWords.Rates.seedWeight; rw [speedCardI_v0]
theorem speedOrdWeight_v0 (d r : ℕ) : Checkpoint.MidJoinStockWords.Rates.ordWeight d r =
    ⌈Research6969.MarkedAdaptive.price (2^18) d 179720 * (r:ℚ) + ((2^18-d:ℕ):ℚ)/(179720-d:ℕ)⌉₊ + 4 := by
  unfold Checkpoint.MidJoinStockWords.Rates.ordWeight; rw [speedCardI_v0]

/- Transported from Checkpoint.MidJoinStockVariants0. -/
section PackedOriginalSource

















































set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Lower6960.Stock6971MainCases.Middle0
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 15, 21, 15, 25, 21, 30, 40, 40, 65, 65, 75, 75] i
  bank i := ![bank3 1102, bank10 1206, bank16 1326, bank24 1404, bank33 1655, bank42 1886, bank52 2212, bank65 2772, bank83 3955, bank93 2467, bank89 5201, bank123 3043, bank168 3916, bank122 10626, bank147 5174, bank199 7608, bank158 18445, bank211 8704, bank171 27879] i
  head := src2924
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14755, 129567, 600942, 2346791],
    ![24861/2, 108144, 1973997/4, 3811563/2],
    ![53228/9, 157313/3, 464100, 1758276],
    ![29433/8, 510483/16, 770054/3, 986076],
    ![5468/3, 292379/18, 660749/4, 10461255/16],
    ![36739/32, 330977/32, 909052/9, 3556996/9],
    ![86036/121, 774263/121, 499501/7, 285348],
    ![86036/121, 774263/121, 499501/7, 285348],
    ![254619/484, 2669989/484, 441476/9, 15642025/64],
    ![254619/484, 2669989/484, 441476/9, 6086089/25],
    ![254619/484, 2669989/484, 441476/9, 6086089/25],
    ![254619/484, 656173/121, 441476/9, 12823202/75],
    ![254619/484, 656173/121, 441476/9, 1687707/11],
    ![41249/100, 656173/121, 441476/9, 1687707/11],
    ![41249/100, 964433/200, 2167967/49, 1687707/11],
    ![41249/100, 1936810/441, 193674/5, 72135252/529],
    ![480716/1323, 1936810/441, 193674/5, 72135252/529],
    ![480716/1323, 22923908/5329, 103097365/2704, 72135252/529],
    ![1826342/5329, 22923908/5329, 103097365/2704, 72135252/529]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 9, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 20, 3, 0, 0, 0, 0, 3, 24, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 1 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 6321, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2924⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_2_16_1326
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_33_1655
    · exact Checkpoint.MidJoinStockFreeRows.free_7_42_1886
    · exact Checkpoint.MidJoinStockFreeRows.free_10_52_2212
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_21_83_3955
    · exact Checkpoint.MidJoinStockFreeRows.free_15_93_2467
    · exact Checkpoint.MidJoinStockFreeRows.free_25_89_5201
    · exact Checkpoint.MidJoinStockFreeRows.free_21_123_3043
    · exact Checkpoint.MidJoinStockFreeRows.free_30_168_3916
    · exact Checkpoint.MidJoinStockFreeRows.free_40_122_10626
    · exact Checkpoint.MidJoinStockFreeRows.free_40_147_5174
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_65_158_18445
    · exact Checkpoint.MidJoinStockFreeRows.free_75_211_8704
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 80/100, [273425829, 356396580, 357398106, 357571189, 357751774, 358365782, 188859074, 188866086, 188900511, 125852357, 87998777, 125917758, 76864796, 73151109, 78190865, 94048835, 109203280, 147731751, 230363174], [1328308, 971220, 968471, 967996, 967500, 965815, 2007930, 2007845, 2007430, 3104667, 4523179, 3102836, 5210404, 5484074, 5118681, 4217624, 3611211, 2608589, 1612119],
  ![122281380022680, 1611874418956, 207326856600, 5218715760], 155048224417569276⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 6, 6, 6, 9, 12, 9, 14, 15, 14, 12, 10, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle0

namespace Lower6960.Stock6971RescueData.Middle0
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,3,1,1⟩
  bank i := ![bank221 28329, bank221 29915, bank220 32425, bank226 38163, bank236 43388, bank245 53481, bank245 50201, bank252 62415, bank303 87335, bank345 165034] i
  reserve i := ![0, 1, 2, 4, 6, 10, 8, 13, 20, 50] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 1

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank221 28329
    · exact Checkpoint.Stock6971Ranks.rank221 29915
    · exact Checkpoint.Stock6971Ranks.rank220 32425
    · exact Checkpoint.Stock6971Ranks.rank226 38163
    · exact Checkpoint.Stock6971Ranks.rank236 43388
    · exact Checkpoint.Stock6971Ranks.rank245 53481
    · exact Checkpoint.Stock6971Ranks.rank245 50201
    · exact Checkpoint.Stock6971Ranks.rank252 62415
    · exact Checkpoint.Stock6971Ranks.rank303 87335
    · exact Checkpoint.Stock6971Ranks.rank345 165034
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2317⟩
    · exact ⟨_, cover2318⟩
    · exact ⟨_, cover2319⟩
    · exact ⟨_, cover2320⟩
    · exact ⟨_, cover2321⟩
    · exact ⟨_, cover2323⟩
    · exact ⟨_, cover2322⟩
    · exact ⟨_, cover2324⟩
    · exact ⟨_, cover2325⟩
    · exact ⟨_, cover2326⟩

def price : EarlyPrice := ⟨3, 1, 9, 100/100, 80/100, ![64317050480, 131064619566, 668759520, 1337517324], 2226828223473260⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle0

namespace Lower6960.Stock6971Transfer.Saved0
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle0.price Lower6960.Stock6971RescueData.Middle0.price :=
  ⟨342, 4301, 223, 3269, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle0.plan Lower6960.Stock6971RescueData.Middle0.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 3 1 1 :=
  ⟨Lower6960.Stock6971MainCases.Middle0.plan, Lower6960.Stock6971MainCases.Middle0.price, Lower6960.Stock6971MainCases.Middle0.valid, Lower6960.Stock6971MainCases.Middle0.priced, Lower6960.Stock6971MainCases.Middle0.sources,
   Lower6960.Stock6971RescueData.Middle0.plan, Lower6960.Stock6971RescueData.Middle0.price, Lower6960.Stock6971RescueData.Middle0.sources, Lower6960.Stock6971RescueData.Middle0.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved0


namespace Lower6960.Stock6971MainCases.Middle1
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 13, 21, 40, 40, 65, 65, 75, 75] i
  bank i := ![bank3 1102, bank10 1206, bank16 1326, bank24 1404, bank28 1523, bank33 1655, bank42 1886, bank52 2212, bank65 2772, bank83 3955, bank83 2285, bank123 3043, bank122 10626, bank147 5174, bank199 7608, bank158 18445, bank211 8704, bank171 27879] i
  head := src2925
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14880, 129226, 601532, 2310439],
    ![24861/2, 107478, 1961787/4, 3766941/2],
    ![53228/9, 52117, 464100, 1758276],
    ![29433/8, 507301/16, 2295806/9, 974532],
    ![62542/25, 546272/25, 312215/2, 9514181/16],
    ![5468/3, 290603/18, 312215/2, 9514181/16],
    ![36739/32, 328979/32, 909052/9, 3556996/9],
    ![86036/121, 769601/121, 3475565/49, 1974052/7],
    ![86036/121, 769601/121, 3475565/49, 1974052/7],
    ![254619/484, 2657113/484, 2195836/45, 15642025/64],
    ![254619/484, 2657113/484, 2195836/45, 15642025/64],
    ![254619/484, 651733/121, 2195836/45, 38019242/225],
    ![41249/100, 651733/121, 2195836/45, 38019242/225],
    ![41249/100, 958291/200, 2154277/49, 158404],
    ![41249/100, 13090/3, 25977418/675, 71290764/529],
    ![480716/1323, 13090/3, 25977418/675, 71290764/529],
    ![480716/1323, 22776796/5329, 102441059/2704, 71290764/529],
    ![1826342/5329, 22776796/5329, 102441059/2704, 71290764/529]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 13, 12, 0, 3, 21, 20, 3, 0, 0, 0, 0, 3, 24, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 3 2 385475 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 6247, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2925⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_2_16_1326
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_28_1523
    · exact Checkpoint.MidJoinStockFreeRows.free_5_33_1655
    · exact Checkpoint.MidJoinStockFreeRows.free_7_42_1886
    · exact Checkpoint.MidJoinStockFreeRows.free_10_52_2212
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_21_83_3955
    · exact Checkpoint.MidJoinStockFreeRows.free_13_83_2285
    · exact Checkpoint.MidJoinStockFreeRows.free_21_123_3043
    · exact Checkpoint.MidJoinStockFreeRows.free_40_122_10626
    · exact Checkpoint.MidJoinStockFreeRows.free_40_147_5174
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_65_158_18445
    · exact Checkpoint.MidJoinStockFreeRows.free_75_211_8704
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 80/100, [273009852, 357282902, 357279163, 357133150, 355390221, 356594952, 356888435, 162501166, 162477607, 162381925, 162428242, 78776582, 78759359, 77611820, 89848447, 103831948, 147236918, 230054071], [1330439, 968787, 968798, 969198, 973982, 970676, 969870, 2362651, 2363043, 2364637, 2363865, 5078167, 5079358, 5158733, 4429762, 3798746, 2616829, 1614664],
  ![122117301968220, 1612209730784, 207048663900, 5259550440], 154445160413693784⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 14, 14, 14, 12, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle1

namespace Lower6960.Stock6971RescueData.Middle1
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,3,1,3⟩
  bank i := ![bank220 27818, bank221 28739, bank221 30442, bank227 35783, bank245 51382, bank236 41688, bank251 61388, bank270 76682, bank303 91195, bank332 132834, bank382 302198] i
  reserve i := ![0, 1, 2, 4, 10, 6, 13, 20, 25, 40, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 3
  slopeFloor := 1
  physicalFloor := 385475
  seedFloor := 2

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank220 27818
    · exact Checkpoint.Stock6971Ranks.rank221 28739
    · exact Checkpoint.Stock6971Ranks.rank221 30442
    · exact Checkpoint.Stock6971Ranks.rank227 35783
    · exact Checkpoint.Stock6971Ranks.rank245 51382
    · exact Checkpoint.Stock6971Ranks.rank236 41688
    · exact Checkpoint.Stock6971Ranks.rank251 61388
    · exact Checkpoint.Stock6971Ranks.rank270 76682
    · exact Checkpoint.Stock6971Ranks.rank303 91195
    · exact Checkpoint.Stock6971Ranks.rank332 132834
    · exact Checkpoint.Stock6971Ranks.rank382 302198
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2327⟩
    · exact ⟨_, cover2328⟩
    · exact ⟨_, cover2329⟩
    · exact ⟨_, cover2330⟩
    · exact ⟨_, cover2332⟩
    · exact ⟨_, cover2331⟩
    · exact ⟨_, cover2333⟩
    · exact ⟨_, cover2334⟩
    · exact ⟨_, cover2335⟩
    · exact ⟨_, cover2336⟩
    · exact ⟨_, cover2337⟩

def price : EarlyPrice := ⟨3, 3, 10, 95/100, 80/100, ![353315396096, 248338937258, 3519147520, 2346111390], 2770600121945355⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle1

namespace Lower6960.Stock6971Transfer.Saved1
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle1.price Lower6960.Stock6971RescueData.Middle1.price :=
  ⟨342, 4274, 179, 2803, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle1.plan Lower6960.Stock6971RescueData.Middle1.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 3 2 3 :=
  ⟨Lower6960.Stock6971MainCases.Middle1.plan, Lower6960.Stock6971MainCases.Middle1.price, Lower6960.Stock6971MainCases.Middle1.valid, Lower6960.Stock6971MainCases.Middle1.priced, Lower6960.Stock6971MainCases.Middle1.sources,
   Lower6960.Stock6971RescueData.Middle1.plan, Lower6960.Stock6971RescueData.Middle1.price, Lower6960.Stock6971RescueData.Middle1.sources, Lower6960.Stock6971RescueData.Middle1.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved1


namespace Lower6960.Stock6971MainCases.Middle2
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 7, 10, 15, 13, 21, 21, 65, 65, 75] i
  bank i := ![bank3 1102, bank10 1206, bank24 1404, bank33 1655, bank42 1886, bank52 2212, bank65 2772, bank83 2285, bank83 3955, bank123 3043, bank198 7884, bank158 18445, bank171 27879] i
  head := src3037
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15074, 129538, 602532, 2273763],
    ![24861/2, 104634, 1909647/4, 3576393/2],
    ![29433/8, 493713/16, 248278, 925236],
    ![5468/3, 283019/18, 639689/4, 9815805/16],
    ![36739/32, 320447/32, 909052/9, 3556996/9],
    ![86036/121, 749693/121, 3386137/49, 1874196/7],
    ![86036/121, 749693/121, 3386137/49, 1874196/7],
    ![86036/121, 749693/121, 3386137/49, 1874196/7],
    ![254619/484, 2602129/484, 771225/16, 3351015/14],
    ![254619/484, 632773/121, 771225/16, 4010674/25],
    ![658228/1323, 616796/147, 2774666/75, 3463704/25],
    ![480716/1323, 616796/147, 2774666/75, 3463704/25],
    ![1826342/5329, 616796/147, 2774666/75, 3463704/25]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 8, 0, 0, 0, 7, 3, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 4 1 513967 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5931, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3037⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_33_1655
    · exact Checkpoint.MidJoinStockFreeRows.free_7_42_1886
    · exact Checkpoint.MidJoinStockFreeRows.free_10_52_2212
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_13_83_2285
    · exact Checkpoint.MidJoinStockFreeRows.free_21_83_3955
    · exact Checkpoint.MidJoinStockFreeRows.free_21_123_3043
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_65_158_18445
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [269816210, 348129386, 348903874, 349256091, 348344927, 149040181, 148902840, 133799260, 131871722, 86775462, 108615557, 100000000, 228996646], [1346802, 993912, 991786, 990819, 993320, 2586801, 2589088, 2910351, 2952676, 4586684, 3631645, 3960723, 1623372],
  ![121555999629720, 1613356873544, 206096981400, 4711149310], 151831183540764603⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 7, 7, 8, 8, 13, 10, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle2

namespace Lower6960.Stock6971RescueData.Middle2
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,1⟩
  bank i := ![bank155 12950, bank155 14026, bank192 15626, bank192 16643, bank203 20519, bank155 16821, bank228 26076, bank237 30498, bank252 46195, bank329 99689, bank356 153698] i
  reserve i := ![0, 1, 2, 3, 6, 3, 10, 13, 25, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 513967
  seedFloor := 1

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank155 12950
    · exact Checkpoint.Stock6971Ranks.rank155 14026
    · exact Checkpoint.Stock6971Ranks.rank192 15626
    · exact Checkpoint.Stock6971Ranks.rank192 16643
    · exact Checkpoint.Stock6971Ranks.rank203 20519
    · exact Checkpoint.Stock6971Ranks.rank155 16821
    · exact Checkpoint.Stock6971Ranks.rank228 26076
    · exact Checkpoint.Stock6971Ranks.rank237 30498
    · exact Checkpoint.Stock6971Ranks.rank252 46195
    · exact Checkpoint.Stock6971Ranks.rank329 99689
    · exact Checkpoint.Stock6971Ranks.rank356 153698
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2785⟩
    · exact ⟨_, cover2786⟩
    · exact ⟨_, cover2787⟩
    · exact ⟨_, cover2789⟩
    · exact ⟨_, cover2790⟩
    · exact ⟨_, cover2788⟩
    · exact ⟨_, cover2791⟩
    · exact ⟨_, cover2792⟩
    · exact ⟨_, cover2793⟩
    · exact ⟨_, cover2794⟩
    · exact ⟨_, cover2795⟩

def price : EarlyPrice := ⟨4, 1, 10, 95/100, 80/100, ![59899184560, 182622649252, 825426960, 2476268172], 880366451051364⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle2

namespace Lower6960.Stock6971Transfer.Saved2
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle2.price Lower6960.Stock6971RescueData.Middle2.price :=
  ⟨342, 4195, 143, 1403, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle2.plan Lower6960.Stock6971RescueData.Middle2.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 4 1 1 :=
  ⟨Lower6960.Stock6971MainCases.Middle2.plan, Lower6960.Stock6971MainCases.Middle2.price, Lower6960.Stock6971MainCases.Middle2.valid, Lower6960.Stock6971MainCases.Middle2.priced, Lower6960.Stock6971MainCases.Middle2.sources,
   Lower6960.Stock6971RescueData.Middle2.plan, Lower6960.Stock6971RescueData.Middle2.price, Lower6960.Stock6971RescueData.Middle2.sources, Lower6960.Stock6971RescueData.Middle2.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved2


namespace Lower6960.Stock6971MainCases.Middle3
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 7, 10, 15, 13, 21, 21, 65, 65, 75] i
  bank i := ![bank3 1102, bank10 1206, bank24 1404, bank33 1655, bank42 1886, bank52 2212, bank65 2772, bank83 2285, bank83 3955, bank123 3043, bank198 7884, bank158 18445, bank171 27879] i
  head := src3038
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15074, 129346, 601444, 2264931],
    ![24861/2, 104058, 1899087/4, 3537801/2],
    ![29433/8, 490961/16, 2222086/9, 915252],
    ![5468/3, 281483/18, 636233/4, 9709885/16],
    ![36739/32, 318719/32, 909052/9, 3556996/9],
    ![86036/121, 745661/121, 3368025/49, 1853972/7],
    ![86036/121, 745661/121, 3368025/49, 1853972/7],
    ![86036/121, 745661/121, 3368025/49, 1853972/7],
    ![254619/484, 2590993/484, 771225/16, 3314855/14],
    ![254619/484, 628933/121, 771225/16, 35706562/225],
    ![658228/1323, 5520188/1323, 24833882/675, 3426328/25],
    ![480716/1323, 5520188/1323, 24833882/675, 3426328/25],
    ![1826342/5329, 5520188/1323, 24833882/675, 3426328/25]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 8, 0, 0, 0, 7, 3, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 4 2 513967 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5867, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3038⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_33_1655
    · exact Checkpoint.MidJoinStockFreeRows.free_7_42_1886
    · exact Checkpoint.MidJoinStockFreeRows.free_10_52_2212
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_13_83_2285
    · exact Checkpoint.MidJoinStockFreeRows.free_21_83_3955
    · exact Checkpoint.MidJoinStockFreeRows.free_21_123_3043
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_65_158_18445
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [268550930, 348141080, 348124473, 347963134, 348170671, 142394489, 139839785, 137715773, 135693494, 86458822, 107701110, 100000000, 228735607], [1353285, 993880, 993925, 994368, 993799, 2721613, 2777710, 2824350, 2868756, 4605515, 3663438, 3960723, 1625521],
  ![121417434907740, 1613640353648, 205862046300, 4711149310], 151080594318080305⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 8, 8, 8, 8, 13, 10, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle3

namespace Lower6960.Stock6971RescueData.Middle3
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,4,1,3⟩
  bank i := ![bank196 13406, bank195 14303, bank192 16104, bank222 22243, bank236 29947, bank242 37414, bank242 52158, bank312 79211, bank342 121105, bank379 202852] i
  reserve i := ![0, 1, 3, 8, 13, 20, 32, 50, 85, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 513967
  seedFloor := 2

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank196 13406
    · exact Checkpoint.Stock6971Ranks.rank195 14303
    · exact Checkpoint.Stock6971Ranks.rank192 16104
    · exact Checkpoint.Stock6971Ranks.rank222 22243
    · exact Checkpoint.Stock6971Ranks.rank236 29947
    · exact Checkpoint.Stock6971Ranks.rank242 37414
    · exact Checkpoint.Stock6971Ranks.rank242 52158
    · exact Checkpoint.Stock6971Ranks.rank312 79211
    · exact Checkpoint.Stock6971Ranks.rank342 121105
    · exact Checkpoint.Stock6971Ranks.rank379 202852
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2796⟩
    · exact ⟨_, cover2797⟩
    · exact ⟨_, cover2798⟩
    · exact ⟨_, cover2799⟩
    · exact ⟨_, cover2800⟩
    · exact ⟨_, cover2801⟩
    · exact ⟨_, cover2802⟩
    · exact ⟨_, cover2803⟩
    · exact ⟨_, cover2804⟩
    · exact ⟨_, cover2805⟩

def price : EarlyPrice := ⟨4, 3, 9, 95/100, 80/100, ![237164821504, 249958088392, 3519147520, 3519153540], 1120685323209657⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle3

namespace Lower6960.Stock6971Transfer.Saved3
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle3.price Lower6960.Stock6971RescueData.Middle3.price :=
  ⟨342, 4172, 122, 1451, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle3.plan Lower6960.Stock6971RescueData.Middle3.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 4 2 3 :=
  ⟨Lower6960.Stock6971MainCases.Middle3.plan, Lower6960.Stock6971MainCases.Middle3.price, Lower6960.Stock6971MainCases.Middle3.valid, Lower6960.Stock6971MainCases.Middle3.priced, Lower6960.Stock6971MainCases.Middle3.sources,
   Lower6960.Stock6971RescueData.Middle3.plan, Lower6960.Stock6971RescueData.Middle3.price, Lower6960.Stock6971RescueData.Middle3.sources, Lower6960.Stock6971RescueData.Middle3.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved3


namespace Lower6960.Stock6971MainCases.Middle4
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 7, 10, 15, 15, 21, 30, 65, 65, 75] i
  bank i := ![bank3 1102, bank10 1206, bank24 1404, bank33 1655, bank42 1886, bank52 2212, bank65 2772, bank93 2467, bank83 3955, bank139 4010, bank158 18445, bank198 7884, bank171 27879] i
  head := src3039
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15147, 128949, 598708, 2219665],
    ![24861/2, 102915, 469533, 1730610],
    ![29433/8, 121375/4, 2197448/9, 895440],
    ![5468/3, 278435/18, 629375/4, 2374925/4],
    ![36739/32, 157645/16, 909052/9, 3556996/9],
    ![86036/121, 67060/11, 476012/7, 259120],
    ![86036/121, 67060/11, 476012/7, 259120],
    ![86036/121, 67060/11, 476012/7, 28321160/121],
    ![254619/484, 2568895/484, 771225/16, 231650],
    ![254619/484, 74839/15, 6711920/147, 3288200/21],
    ![480716/1323, 74839/15, 6711920/147, 3288200/21],
    ![480716/1323, 5458720/1323, 24559816/675, 670432/5],
    ![1826342/5329, 5458720/1323, 24559816/675, 670432/5]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 7, 8, 0, 1, 10, 10, 3, 0, 0, 0, 0, 3, 21, 21, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 4 4 513967 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5740, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3039⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_33_1655
    · exact Checkpoint.MidJoinStockFreeRows.free_7_42_1886
    · exact Checkpoint.MidJoinStockFreeRows.free_10_52_2212
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_15_93_2467
    · exact Checkpoint.MidJoinStockFreeRows.free_21_83_3955
    · exact Checkpoint.MidJoinStockFreeRows.free_30_139_4010
    · exact Checkpoint.MidJoinStockFreeRows.free_65_158_18445
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [266351438, 345270877, 345430546, 345152583, 345873125, 149155329, 147762750, 95114114, 116412957, 82711668, 106989428, 88770659, 228217608], [1364554, 1001758, 1001320, 1002083, 1000105, 2584884, 2608073, 4167249, 3368942, 4828361, 3688181, 4484195, 1629786],
  ![121142470678560, 1614202130592, 205395847200, 5333802530], 149434045896532890⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 7, 7, 11, 9, 13, 10, 12, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle4

namespace Lower6960.Stock6971RescueData.Middle4
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,4,1,8⟩
  bank i := ![bank155 11700, bank156 12556, bank193 14864, bank222 22682, bank241 35446, bank249 47404, bank329 89927, bank249 79015, bank297 131523, bank377 225181] i
  reserve i := ![0, 1, 3, 10, 20, 32, 65, 50, 85, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 513967
  seedFloor := 4

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank155 11700
    · exact Checkpoint.Stock6971Ranks.rank156 12556
    · exact Checkpoint.Stock6971Ranks.rank193 14864
    · exact Checkpoint.Stock6971Ranks.rank222 22682
    · exact Checkpoint.Stock6971Ranks.rank241 35446
    · exact Checkpoint.Stock6971Ranks.rank249 47404
    · exact Checkpoint.Stock6971Ranks.rank329 89927
    · exact Checkpoint.Stock6971Ranks.rank249 79015
    · exact Checkpoint.Stock6971Ranks.rank297 131523
    · exact Checkpoint.Stock6971Ranks.rank377 225181
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2806⟩
    · exact ⟨_, cover2807⟩
    · exact ⟨_, cover2808⟩
    · exact ⟨_, cover2809⟩
    · exact ⟨_, cover2810⟩
    · exact ⟨_, cover2811⟩
    · exact ⟨_, cover2813⟩
    · exact ⟨_, cover2812⟩
    · exact ⟨_, cover2814⟩
    · exact ⟨_, cover2815⟩

def price : EarlyPrice := ⟨4, 8, 9, 95/100, 80/100, ![702053559130, 297192169274, 9571431100, 3589302780], 1286553814519538⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle4

namespace Lower6960.Stock6971Transfer.Saved4
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle4.price Lower6960.Stock6971RescueData.Middle4.price :=
  ⟨342, 4126, 86, 1307, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle4.plan Lower6960.Stock6971RescueData.Middle4.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 4 4 8 :=
  ⟨Lower6960.Stock6971MainCases.Middle4.plan, Lower6960.Stock6971MainCases.Middle4.price, Lower6960.Stock6971MainCases.Middle4.valid, Lower6960.Stock6971MainCases.Middle4.priced, Lower6960.Stock6971MainCases.Middle4.sources,
   Lower6960.Stock6971RescueData.Middle4.plan, Lower6960.Stock6971RescueData.Middle4.price, Lower6960.Stock6971RescueData.Middle4.sources, Lower6960.Stock6971RescueData.Middle4.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved4


namespace Lower6960.Stock6971MainCases.Middle5
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 7, 10, 15, 15, 21, 30, 65, 65, 75] i
  bank i := ![bank3 1102, bank10 1206, bank24 1404, bank36 1602, bank42 1886, bank52 2212, bank65 2772, bank93 2467, bank83 3955, bank139 4010, bank158 18445, bank199 7608, bank171 27879] i
  head := src3040
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15193, 128036, 593827, 2173504],
    ![24861/2, 100134, 1827147/4, 3274893/2],
    ![29433/8, 472213/16, 2137502/9, 847236],
    ![34345/18, 271945/18, 2469581/16, 4350231/8],
    ![36739/32, 306947/32, 909052/9, 3556996/9],
    ![86036/121, 718193/121, 3244637/49, 1716196/7],
    ![86036/121, 718193/121, 3244637/49, 1716196/7],
    ![86036/121, 718193/121, 3244637/49, 26796554/121],
    ![254619/484, 2289694/441, 771225/16, 3068515/14],
    ![254619/484, 726451/150, 6517250/147, 21778310/147],
    ![480716/1323, 726451/150, 6517250/147, 21778310/147],
    ![480716/1323, 198390/49, 4332756/121, 27546032/225],
    ![1826342/5329, 198390/49, 4332756/121, 27546032/225]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 1, 7, 8, 0, 1, 10, 10, 3, 0, 0, 0, 0, 3, 21, 21, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 4 9 513967 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5431, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3040⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_36_1602
    · exact Checkpoint.MidJoinStockFreeRows.free_7_42_1886
    · exact Checkpoint.MidJoinStockFreeRows.free_10_52_2212
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_15_93_2467
    · exact Checkpoint.MidJoinStockFreeRows.free_21_83_3955
    · exact Checkpoint.MidJoinStockFreeRows.free_30_139_4010
    · exact Checkpoint.MidJoinStockFreeRows.free_65_158_18445
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [260541445, 337465849, 338217296, 337844960, 337161346, 133117717, 130741945, 83927935, 115491119, 79857268, 104683599, 89193065, 227444637], [1394323, 1023181, 1021119, 1022141, 1024017, 2925316, 2977485, 4756029, 3394751, 5003417, 3768349, 4462862, 1636151],
  ![120732162212340, 1615041301488, 204700173300, 5308426970], 145004713641808859⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 8, 8, 13, 9, 14, 10, 12, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle5

namespace Lower6960.Stock6971RescueData.Middle5
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,4,1,15⟩
  bank i := ![bank156 9560, bank195 11088, bank192 11702, bank203 13851, bank192 13310, bank221 17468, bank228 24285, bank253 33919, bank326 88345, bank297 107914, bank368 145313] i
  reserve i := ![0, 1, 2, 4, 4, 8, 16, 25, 85, 85, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 513967
  seedFloor := 9

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank156 9560
    · exact Checkpoint.Stock6971Ranks.rank195 11088
    · exact Checkpoint.Stock6971Ranks.rank192 11702
    · exact Checkpoint.Stock6971Ranks.rank203 13851
    · exact Checkpoint.Stock6971Ranks.rank192 13310
    · exact Checkpoint.Stock6971Ranks.rank221 17468
    · exact Checkpoint.Stock6971Ranks.rank228 24285
    · exact Checkpoint.Stock6971Ranks.rank253 33919
    · exact Checkpoint.Stock6971Ranks.rank326 88345
    · exact Checkpoint.Stock6971Ranks.rank297 107914
    · exact Checkpoint.Stock6971Ranks.rank368 145313
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2816⟩
    · exact ⟨_, cover2817⟩
    · exact ⟨_, cover2818⟩
    · exact ⟨_, cover2820⟩
    · exact ⟨_, cover2819⟩
    · exact ⟨_, cover2821⟩
    · exact ⟨_, cover2822⟩
    · exact ⟨_, cover2823⟩
    · exact ⟨_, cover2825⟩
    · exact ⟨_, cover2824⟩
    · exact ⟨_, cover2826⟩

def price : EarlyPrice := ⟨4, 15, 10, 90/100, 80/100, ![849462016620, 222686153142, 14894945520, 2979004392], 1222583803411625⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle5

namespace Lower6960.Stock6971Transfer.Saved5
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle5.price Lower6960.Stock6971RescueData.Middle5.price :=
  ⟨342, 4048, 86, 1257, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle5.plan Lower6960.Stock6971RescueData.Middle5.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 4 9 15 :=
  ⟨Lower6960.Stock6971MainCases.Middle5.plan, Lower6960.Stock6971MainCases.Middle5.price, Lower6960.Stock6971MainCases.Middle5.valid, Lower6960.Stock6971MainCases.Middle5.priced, Lower6960.Stock6971MainCases.Middle5.sources,
   Lower6960.Stock6971RescueData.Middle5.plan, Lower6960.Stock6971RescueData.Middle5.price, Lower6960.Stock6971RescueData.Middle5.sources, Lower6960.Stock6971RescueData.Middle5.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved5


namespace Lower6960.Stock6971MainCases.Middle6
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 11
  reserve i := ![0, 1, 2, 3, 5, 8, 12, 21, 21, 65, 65, 75] i
  bank i := ![bank3 1102, bank10 1206, bank19 1276, bank24 1404, bank37 1587, bank50 1914, bank63 2304, bank108 3149, bank83 3955, bank167 13649, bank199 7608, bank171 27879] i
  head := src3041
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8]
  historyValues := [![15589, 126877, 586864, 2096859],
    ![24861/2, 96462, 1759827/4, 3028869/2],
    ![6218, 422863/9, 1759827/4, 3028869/2],
    ![29433/8, 454669/16, 2058350/9, 783588],
    ![17323/9, 175321/12, 2365385/16, 7971501/16],
    ![81680/81, 69640/9, 705943/9, 1602337/6],
    ![81680/81, 69640/9, 705943/9, 1602337/6],
    ![76938/121, 4688, 1520967/32, 9916201/64],
    ![254619/484, 4688, 1520967/32, 9916201/64],
    ![55840/147, 4688, 44012871/968, 9916201/64],
    ![55840/147, 572050/147, 4332756/121, 14330619/121],
    ![1826342/5329, 572050/147, 4332756/121, 14330619/121]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 3, 0, 22, 0, 0, 3, 21, 22, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 4 16 513967 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5023, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3041⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_2_19_1276
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_8_50_1914
    · exact Checkpoint.MidJoinStockFreeRows.free_12_63_2304
    · exact Checkpoint.MidJoinStockFreeRows.free_21_108_3149
    · exact Checkpoint.MidJoinStockFreeRows.free_21_83_3955
    · exact Checkpoint.MidJoinStockFreeRows.free_65_167_13649
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [254450381, 328312998, 329167890, 329505374, 328628561, 167229663, 167341177, 155408013, 81268647, 100222282, 116067134, 226928134], [1425531, 1048304, 1045958, 1045031, 1047438, 2283913, 2282056, 2480765, 4914179, 3951327, 3378624, 1640405],
  ![120457992089880, 1615601621456, 204235320600, 5010217560], 140501060939156312⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 7, 7, 7, 13, 11, 9, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle6

namespace Lower6960.Stock6971RescueData.Middle6
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,4,1,25⟩
  bank i := ![bank196 7629, bank195 8232, bank203 10268, bank222 12530, bank237 20342, bank300 41190, bank249 46136, bank368 106382, bank351 155860, bank362 216345] i
  reserve i := ![0, 1, 4, 8, 20, 50, 50, 145, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 4
  slopeFloor := 1
  physicalFloor := 513967
  seedFloor := 16

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank196 7629
    · exact Checkpoint.Stock6971Ranks.rank195 8232
    · exact Checkpoint.Stock6971Ranks.rank203 10268
    · exact Checkpoint.Stock6971Ranks.rank222 12530
    · exact Checkpoint.Stock6971Ranks.rank237 20342
    · exact Checkpoint.Stock6971Ranks.rank300 41190
    · exact Checkpoint.Stock6971Ranks.rank249 46136
    · exact Checkpoint.Stock6971Ranks.rank368 106382
    · exact Checkpoint.Stock6971Ranks.rank351 155860
    · exact Checkpoint.Stock6971Ranks.rank362 216345
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2827⟩
    · exact ⟨_, cover2828⟩
    · exact ⟨_, cover2829⟩
    · exact ⟨_, cover2830⟩
    · exact ⟨_, cover2831⟩
    · exact ⟨_, cover2833⟩
    · exact ⟨_, cover2832⟩
    · exact ⟨_, cover2834⟩
    · exact ⟨_, cover2835⟩
    · exact ⟨_, cover2836⟩

def price : EarlyPrice := ⟨4, 25, 9, 80/100, 70/100, ![2107827051465, 340889753349, 24824901556, 2979004392], 1620158780035893⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle6

namespace Lower6960.Stock6971Transfer.Saved6
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle6.price Lower6960.Stock6971RescueData.Middle6.price :=
  ⟨342, 3891, 78, 1093, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle6.plan Lower6960.Stock6971RescueData.Middle6.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 4 16 25 :=
  ⟨Lower6960.Stock6971MainCases.Middle6.plan, Lower6960.Stock6971MainCases.Middle6.price, Lower6960.Stock6971MainCases.Middle6.valid, Lower6960.Stock6971MainCases.Middle6.priced, Lower6960.Stock6971MainCases.Middle6.sources,
   Lower6960.Stock6971RescueData.Middle6.plan, Lower6960.Stock6971RescueData.Middle6.price, Lower6960.Stock6971RescueData.Middle6.sources, Lower6960.Stock6971RescueData.Middle6.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved6


namespace Lower6960.Stock6971MainCases.Middle7
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 8, 12, 18, 21, 21, 40, 65, 65, 75] i
  bank i := ![bank3 1102, bank10 1206, bank24 1404, bank37 1587, bank50 1914, bank63 2304, bank89 2959, bank123 3043, bank83 3955, bank147 5174, bank198 7884, bank158 18445, bank171 27879] i
  head := src3127
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15640, 128855, 597087, 2172720],
    ![24861/2, 101547, 463263, 1684782],
    ![29433/8, 119741/4, 2167960/9, 871728],
    ![17323/9, 30821/2, 311705/2, 2217039/4],
    ![81680/81, 220220/27, 743798/9, 891286/3],
    ![81680/81, 220220/27, 743798/9, 891286/3],
    ![250508/361, 2034252/361, 9162032/169, 33069784/169],
    ![250508/361, 612193/121, 203881/4, 34008568/225],
    ![254619/484, 612193/121, 771225/16, 34008568/225],
    ![254619/484, 451797/100, 2032362/49, 7228078/49],
    ![658228/1323, 5385152/1323, 969272/27, 3263392/25],
    ![480716/1323, 5385152/1323, 969272/27, 3263392/25],
    ![1826342/5329, 5385152/1323, 969272/27, 3263392/25]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 7, 7, 0, 0, 7, 0, 0, 1, 13, 13, 3, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 5 1 642459 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5588, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3127⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_8_50_1914
    · exact Checkpoint.MidJoinStockFreeRows.free_12_63_2304
    · exact Checkpoint.MidJoinStockFreeRows.free_18_89_2959
    · exact Checkpoint.MidJoinStockFreeRows.free_21_123_3043
    · exact Checkpoint.MidJoinStockFreeRows.free_21_83_3955
    · exact Checkpoint.MidJoinStockFreeRows.free_40_147_5174
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_65_158_18445
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [266471820, 342336983, 342095259, 341651499, 148981215, 148821790, 148605402, 94646905, 69731375, 76263372, 94574267, 90490397, 227597640], [1363937, 1009811, 1010474, 1011692, 2587783, 2590438, 2594041, 4187419, 5757709, 5252004, 4191088, 4397341, 1634892],
  ![120813379264800, 1614874930140, 204837876000, 5354644020], 147782133668687544⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 7, 7, 7, 12, 16, 14, 12, 12, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle7

namespace Lower6960.Stock6971RescueData.Middle7
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,5,1,1⟩
  bank i := ![bank134 7489, bank141 8551, bank141 9210, bank155 10669, bank193 13347, bank221 17883, bank233 26175, bank232 32318, bank249 37466, bank364 153796] i
  reserve i := ![0, 1, 2, 4, 8, 13, 25, 32, 40, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 642459
  seedFloor := 1

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank134 7489
    · exact Checkpoint.Stock6971Ranks.rank141 8551
    · exact Checkpoint.Stock6971Ranks.rank141 9210
    · exact Checkpoint.Stock6971Ranks.rank155 10669
    · exact Checkpoint.Stock6971Ranks.rank193 13347
    · exact Checkpoint.Stock6971Ranks.rank221 17883
    · exact Checkpoint.Stock6971Ranks.rank233 26175
    · exact Checkpoint.Stock6971Ranks.rank232 32318
    · exact Checkpoint.Stock6971Ranks.rank249 37466
    · exact Checkpoint.Stock6971Ranks.rank364 153796
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2964⟩
    · exact ⟨_, cover2965⟩
    · exact ⟨_, cover2966⟩
    · exact ⟨_, cover2967⟩
    · exact ⟨_, cover2968⟩
    · exact ⟨_, cover2969⟩
    · exact ⟨_, cover2970⟩
    · exact ⟨_, cover2971⟩
    · exact ⟨_, cover2972⟩
    · exact ⟨_, cover2973⟩

def price : EarlyPrice := ⟨5, 1, 9, 95/100, 80/100, ![59937377120, 243286238400, 973520560, 3894057260], 517927142743091⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle7

namespace Lower6960.Stock6971Transfer.Saved7
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle7.price Lower6960.Stock6971RescueData.Middle7.price :=
  ⟨342, 4070, 112, 818, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle7.plan Lower6960.Stock6971RescueData.Middle7.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 5 1 1 :=
  ⟨Lower6960.Stock6971MainCases.Middle7.plan, Lower6960.Stock6971MainCases.Middle7.price, Lower6960.Stock6971MainCases.Middle7.valid, Lower6960.Stock6971MainCases.Middle7.priced, Lower6960.Stock6971MainCases.Middle7.sources,
   Lower6960.Stock6971RescueData.Middle7.plan, Lower6960.Stock6971RescueData.Middle7.price, Lower6960.Stock6971RescueData.Middle7.sources, Lower6960.Stock6971RescueData.Middle7.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved7

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockVariants1. -/
section PackedOriginalSource

















































set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Lower6960.Stock6971MainCases.Middle8
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 7, 10, 15, 15, 21, 30, 65, 65, 75] i
  bank i := ![bank3 1102, bank10 1206, bank24 1404, bank36 1602, bank42 1886, bank52 2212, bank65 2772, bank93 2467, bank83 3955, bank139 4010, bank198 7884, bank158 18445, bank171 27879] i
  head := src3128
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15193, 128342, 595561, 2186662],
    ![24861/2, 101052, 1843977/4, 3336399/2],
    ![29433/8, 476599/16, 2157290/9, 863148],
    ![34345/18, 274495/18, 2492735/16, 4431933/8],
    ![36739/32, 309701/32, 909052/9, 3556996/9],
    ![86036/121, 724619/121, 3273503/49, 1748428/7],
    ![86036/121, 724619/121, 3273503/49, 1748428/7],
    ![86036/121, 724619/121, 3273503/49, 2481802/11],
    ![254619/484, 2307442/441, 771225/16, 3126145/14],
    ![254619/484, 733693/150, 6581510/147, 22187330/147],
    ![658228/1323, 5358532/1323, 4822622/135, 3231272/25],
    ![480716/1323, 5358532/1323, 4822622/135, 3231272/25],
    ![1826342/5329, 5358532/1323, 4822622/135, 3231272/25]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 1, 7, 8, 0, 1, 10, 10, 3, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 5 2 642459 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5533, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3128⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_36_1602
    · exact Checkpoint.MidJoinStockFreeRows.free_7_42_1886
    · exact Checkpoint.MidJoinStockFreeRows.free_10_52_2212
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_15_93_2467
    · exact Checkpoint.MidJoinStockFreeRows.free_21_83_3955
    · exact Checkpoint.MidJoinStockFreeRows.free_30_139_4010
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_65_158_18445
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [262570123, 337487812, 337985126, 338058650, 336708622, 140380645, 138248320, 72503796, 106860691, 80799497, 99340597, 106349669, 227373309], [1383928, 1023121, 1021756, 1021554, 1025260, 2765834, 2812656, 5535600, 3692657, 4942080, 3988596, 3710424, 1636739],
  ![120694299883380, 1615118651676, 204635978100, 5038663320], 145656011534705401⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 8, 8, 15, 10, 13, 11, 10, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle8

namespace Lower6960.Stock6971RescueData.Middle8
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,5,1,3⟩
  bank i := ![bank133 7522, bank134 7986, bank155 9239, bank155 9785, bank155 10399, bank192 13330, bank222 15486, bank233 25505, bank249 36507, bank247 60108, bank340 90765] i
  reserve i := ![0, 1, 2, 3, 4, 8, 10, 25, 40, 65, 110] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 642459
  seedFloor := 2

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank133 7522
    · exact Checkpoint.Stock6971Ranks.rank134 7986
    · exact Checkpoint.Stock6971Ranks.rank155 9239
    · exact Checkpoint.Stock6971Ranks.rank155 9785
    · exact Checkpoint.Stock6971Ranks.rank155 10399
    · exact Checkpoint.Stock6971Ranks.rank192 13330
    · exact Checkpoint.Stock6971Ranks.rank222 15486
    · exact Checkpoint.Stock6971Ranks.rank233 25505
    · exact Checkpoint.Stock6971Ranks.rank249 36507
    · exact Checkpoint.Stock6971Ranks.rank247 60108
    · exact Checkpoint.Stock6971Ranks.rank340 90765
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2974⟩
    · exact ⟨_, cover2975⟩
    · exact ⟨_, cover2976⟩
    · exact ⟨_, cover2977⟩
    · exact ⟨_, cover2978⟩
    · exact ⟨_, cover2979⟩
    · exact ⟨_, cover2980⟩
    · exact ⟨_, cover2981⟩
    · exact ⟨_, cover2982⟩
    · exact ⟨_, cover2983⟩
    · exact ⟨_, cover2984⟩

def price : EarlyPrice := ⟨5, 3, 10, 95/100, 80/100, ![106118081280, 148740747102, 2046016000, 2728022500], 475252351973539⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle8

namespace Lower6960.Stock6971Transfer.Saved8
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle8.price Lower6960.Stock6971RescueData.Middle8.price :=
  ⟨342, 4050, 83, 865, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle8.plan Lower6960.Stock6971RescueData.Middle8.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 5 2 3 :=
  ⟨Lower6960.Stock6971MainCases.Middle8.plan, Lower6960.Stock6971MainCases.Middle8.price, Lower6960.Stock6971MainCases.Middle8.valid, Lower6960.Stock6971MainCases.Middle8.priced, Lower6960.Stock6971MainCases.Middle8.sources,
   Lower6960.Stock6971RescueData.Middle8.plan, Lower6960.Stock6971RescueData.Middle8.price, Lower6960.Stock6971RescueData.Middle8.sources, Lower6960.Stock6971RescueData.Middle8.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved8


namespace Lower6960.Stock6971MainCases.Middle9
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 8, 12, 18, 21, 21, 40, 65, 75, 75] i
  bank i := ![bank3 1102, bank10 1206, bank24 1404, bank37 1587, bank50 1914, bank63 2304, bank89 2959, bank123 3043, bank83 3955, bank147 5174, bank158 18445, bank211 8704, bank171 27879] i
  head := src3129
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15640, 128360, 594282, 2151930],
    ![24861/2, 100062, 1825827/4, 3270069/2],
    ![29433/8, 471869/16, 2135950/9, 845988],
    ![17323/9, 60707/4, 2456185/16, 8606301/16],
    ![81680/81, 216920/27, 732743/9, 1729937/6],
    ![81680/81, 216920/27, 732743/9, 1729937/6],
    ![250508/361, 105468/19, 9026402/169, 32093314/169],
    ![250508/361, 602293/121, 203881/4, 33004378/225],
    ![254619/484, 602293/121, 771225/16, 33004378/225],
    ![254619/484, 889899/200, 2001837/49, 14029301/98],
    ![480716/1323, 889899/200, 2001837/49, 14029301/98],
    ![480716/1323, 21138684/5329, 22055936/625, 20650784/169],
    ![1826342/5329, 21138684/5329, 22055936/625, 20650784/169]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 7, 7, 0, 0, 7, 0, 0, 1, 13, 13, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 5 4 642459 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5423, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3129⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_8_50_1914
    · exact Checkpoint.MidJoinStockFreeRows.free_12_63_2304
    · exact Checkpoint.MidJoinStockFreeRows.free_18_89_2959
    · exact Checkpoint.MidJoinStockFreeRows.free_21_123_3043
    · exact Checkpoint.MidJoinStockFreeRows.free_21_83_3955
    · exact Checkpoint.MidJoinStockFreeRows.free_40_147_5174
    · exact Checkpoint.MidJoinStockFreeRows.free_65_158_18445
    · exact Checkpoint.MidJoinStockFreeRows.free_75_211_8704
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [263116380, 338734367, 337918107, 337290004, 148971301, 149070477, 149092363, 40779823, 70080973, 74859810, 103493640, 86377217, 226708625], [1381130, 1019699, 1021940, 1023664, 2587948, 2586297, 2585932, 9989619, 5728455, 5349087, 3813047, 4610368, 1642212],
  ![120341472322500, 1615839414820, 204037762500, 5483880570], 145499555887299169⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 7, 7, 7, 26, 15, 14, 11, 13, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle9

namespace Lower6960.Stock6971RescueData.Middle9
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,5,1,8⟩
  bank i := ![bank142 7181, bank142 7680, bank142 8255, bank142 8923, bank142 9708, bank193 12325, bank228 18530, bank242 29066, bank309 67606, bank296 96179, bank365 137972] i
  reserve i := ![0, 1, 2, 3, 4, 8, 16, 32, 85, 110, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 642459
  seedFloor := 4

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank142 7181
    · exact Checkpoint.Stock6971Ranks.rank142 7680
    · exact Checkpoint.Stock6971Ranks.rank142 8255
    · exact Checkpoint.Stock6971Ranks.rank142 8923
    · exact Checkpoint.Stock6971Ranks.rank142 9708
    · exact Checkpoint.Stock6971Ranks.rank193 12325
    · exact Checkpoint.Stock6971Ranks.rank228 18530
    · exact Checkpoint.Stock6971Ranks.rank242 29066
    · exact Checkpoint.Stock6971Ranks.rank309 67606
    · exact Checkpoint.Stock6971Ranks.rank296 96179
    · exact Checkpoint.Stock6971Ranks.rank365 137972
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2985⟩
    · exact ⟨_, cover2986⟩
    · exact ⟨_, cover2987⟩
    · exact ⟨_, cover2988⟩
    · exact ⟨_, cover2989⟩
    · exact ⟨_, cover2990⟩
    · exact ⟨_, cover2991⟩
    · exact ⟨_, cover2992⟩
    · exact ⟨_, cover2993⟩
    · exact ⟨_, cover2994⟩
    · exact ⟨_, cover2995⟩

def price : EarlyPrice := ⟨5, 8, 10, 90/100, 80/100, ![430159443560, 243230395810, 7943976040, 3972000760], 704338787371527⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle9

namespace Lower6960.Stock6971Transfer.Saved9
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle9.price Lower6960.Stock6971RescueData.Middle9.price :=
  ⟨342, 3966, 75, 829, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle9.plan Lower6960.Stock6971RescueData.Middle9.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 5 4 8 :=
  ⟨Lower6960.Stock6971MainCases.Middle9.plan, Lower6960.Stock6971MainCases.Middle9.price, Lower6960.Stock6971MainCases.Middle9.valid, Lower6960.Stock6971MainCases.Middle9.priced, Lower6960.Stock6971MainCases.Middle9.sources,
   Lower6960.Stock6971RescueData.Middle9.plan, Lower6960.Stock6971RescueData.Middle9.price, Lower6960.Stock6971RescueData.Middle9.sources, Lower6960.Stock6971RescueData.Middle9.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved9


namespace Lower6960.Stock6971MainCases.Middle10
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 8, 12, 18, 21, 21, 40, 65, 75, 75] i
  bank i := ![bank3 1102, bank10 1206, bank24 1404, bank37 1587, bank50 1914, bank63 2304, bank89 2959, bank123 3043, bank83 3955, bank147 5174, bank158 18445, bank211 8704, bank171 27879] i
  head := src3130
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15640, 127613, 590049, 2120556],
    ![24861/2, 97659, 445443, 1554534],
    ![29433/8, 115097/4, 2084152/9, 804336],
    ![17323/9, 29597/2, 299447/2, 2045643/4],
    ![81680/81, 211580/27, 714854/9, 822382/3],
    ![81680/81, 211580/27, 714854/9, 822382/3],
    ![250508/361, 1954764/361, 52112, 30513208/169],
    ![250508/361, 586273/121, 203881/4, 9259849/64],
    ![254619/484, 586273/121, 771225/16, 9259849/64],
    ![254619/484, 433869/100, 1952442/49, 6692569/49],
    ![480716/1323, 433869/100, 1952442/49, 6692569/49],
    ![480716/1323, 20607888/5329, 22055936/625, 18479104/153],
    ![1826342/5329, 20607888/5329, 22055936/625, 18479104/153]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 7, 7, 0, 0, 7, 0, 0, 1, 13, 13, 3, 0, 0, 0, 0, 3, 24, 25, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 5 9 642459 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5156, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3130⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_8_50_1914
    · exact Checkpoint.MidJoinStockFreeRows.free_12_63_2304
    · exact Checkpoint.MidJoinStockFreeRows.free_18_89_2959
    · exact Checkpoint.MidJoinStockFreeRows.free_21_123_3043
    · exact Checkpoint.MidJoinStockFreeRows.free_21_83_3955
    · exact Checkpoint.MidJoinStockFreeRows.free_40_147_5174
    · exact Checkpoint.MidJoinStockFreeRows.free_65_158_18445
    · exact Checkpoint.MidJoinStockFreeRows.free_75_211_8704
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [257771196, 331517077, 330499655, 330435805, 148383232, 148366630, 148490619, 36646026, 68969432, 72588592, 103853873, 86922526, 226381521], [1408516, 1039510, 1042302, 1042477, 2597740, 2598017, 2595952, 11139216, 5826864, 5528850, 3797820, 4577938, 1644906],
  ![120167838977220, 1616194703544, 203743368900, 5636900460], 141693065979204865⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 7, 7, 7, 29, 16, 15, 11, 13, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle10

namespace Lower6960.Stock6971RescueData.Middle10
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,5,1,15⟩
  bank i := ![bank134 5994, bank141 6874, bank141 8011, bank193 10681, bank224 20843, bank249 30028, bank262 63834, bank375 151223, bank319 165879, bank375 151223] i
  reserve i := ![0, 1, 3, 8, 25, 40, 85, 245, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 642459
  seedFloor := 9

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank134 5994
    · exact Checkpoint.Stock6971Ranks.rank141 6874
    · exact Checkpoint.Stock6971Ranks.rank141 8011
    · exact Checkpoint.Stock6971Ranks.rank193 10681
    · exact Checkpoint.Stock6971Ranks.rank224 20843
    · exact Checkpoint.Stock6971Ranks.rank249 30028
    · exact Checkpoint.Stock6971Ranks.rank262 63834
    · exact Checkpoint.Stock6971Ranks.rank375 151223
    · exact Checkpoint.Stock6971Ranks.rank319 165879
    · exact Checkpoint.Stock6971Ranks.rank375 151223
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2996⟩
    · exact ⟨_, cover2997⟩
    · exact ⟨_, cover2998⟩
    · exact ⟨_, cover2999⟩
    · exact ⟨_, cover3000⟩
    · exact ⟨_, cover3001⟩
    · exact ⟨_, cover3002⟩
    · exact ⟨_, cover3004⟩
    · exact ⟨_, cover3003⟩
    · exact ⟨_, cover3004⟩

def price : EarlyPrice := ⟨5, 15, 9, 85/100, 70/100, ![969685505460, 299326957730, 17946421800, 4785730900], 855720984309481⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle10

namespace Lower6960.Stock6971Transfer.Saved10
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle10.price Lower6960.Stock6971RescueData.Middle10.price :=
  ⟨342, 3867, 65, 801, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle10.plan Lower6960.Stock6971RescueData.Middle10.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 5 9 15 :=
  ⟨Lower6960.Stock6971MainCases.Middle10.plan, Lower6960.Stock6971MainCases.Middle10.price, Lower6960.Stock6971MainCases.Middle10.valid, Lower6960.Stock6971MainCases.Middle10.priced, Lower6960.Stock6971MainCases.Middle10.sources,
   Lower6960.Stock6971RescueData.Middle10.plan, Lower6960.Stock6971RescueData.Middle10.price, Lower6960.Stock6971RescueData.Middle10.sources, Lower6960.Stock6971RescueData.Middle10.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved10


namespace Lower6960.Stock6971MainCases.Middle11
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 13, 21, 40, 40, 65, 75, 105, 75, 75] i
  bank i := ![bank3 1102, bank10 1206, bank19 1276, bank24 1404, bank28 1523, bank37 1587, bank42 1886, bank52 2212, bank65 2772, bank83 3955, bank83 2285, bank123 3043, bank122 10626, bank159 5020, bank199 7608, bank187 16602, bank230 11634, bank172 23613, bank171 27879] i
  head := src3131
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14995, 124927, 577622, 2096094],
    ![24861/2, 94509, 862011/2, 1454436],
    ![6218, 413966/9, 862011/2, 1454436],
    ![29433/8, 222669/8, 224028, 749736],
    ![62542/25, 479986/25, 312215/2, 2319529/4],
    ![17323/9, 42908/3, 1158063/8, 3813561/8],
    ![36739/32, 36259/4, 909052/9, 9064116/25],
    ![86036/121, 678818/121, 3067762/49, 1518696/7],
    ![86036/121, 678818/121, 3067762/49, 1518696/7],
    ![254619/484, 2180944/441, 771225/16, 1357695/7],
    ![254619/484, 2180944/441, 771225/16, 1357695/7],
    ![254619/484, 565273/121, 771225/16, 9259849/64],
    ![41249/100, 565273/121, 771225/16, 9259849/64],
    ![41249/100, 33889/8, 1960310/49, 6300100/49],
    ![41249/100, 1679260/441, 17021115/484, 13711518/121],
    ![1960504/5329, 1679260/441, 17021115/484, 13711518/121],
    ![1960504/5329, 189065/51, 14489285/432, 2762244/25],
    ![1872696/5329, 189065/51, 14489285/432, 2762244/25],
    ![1826342/5329, 189065/51, 14489285/432, 2762244/25]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 8, 0, 0, 0, 0, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 34, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 5 16 642459 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4806, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3131⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_2_19_1276
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_28_1523
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_7_42_1886
    · exact Checkpoint.MidJoinStockFreeRows.free_10_52_2212
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_21_83_3955
    · exact Checkpoint.MidJoinStockFreeRows.free_13_83_2285
    · exact Checkpoint.MidJoinStockFreeRows.free_21_123_3043
    · exact Checkpoint.MidJoinStockFreeRows.free_40_122_10626
    · exact Checkpoint.MidJoinStockFreeRows.free_40_159_5020
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_75_187_16602
    · exact Checkpoint.MidJoinStockFreeRows.free_105_230_11634
    · exact Checkpoint.MidJoinStockFreeRows.free_75_172_23613
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [245467764, 316345251, 315656929, 315717926, 315387921, 314963438, 316103421, 147449300, 147453511, 147289335, 147337548, 71621464, 71628157, 68001899, 80083973, 123470196, 100323696, 100000000, 224281661], [1487742, 1108404, 1111931, 1111618, 1113309, 1115484, 1109643, 2613292, 2613222, 2615956, 2615153, 5605833, 5605300, 5914679, 4987736, 3171360, 3947040, 3960723, 1662197],
  ![119053191292020, 1618472925364, 209899333200, 6030270600], 133965728413221540⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 15, 16, 14, 9, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle11

namespace Lower6960.Stock6971RescueData.Middle11
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,5,1,25⟩
  bank i := ![bank134 4812, bank141 5549, bank141 5956, bank155 6902, bank193 8565, bank222 12404, bank242 23768, bank262 50533, bank338 73417, bank319 130391, bank375 121502] i
  reserve i := ![0, 1, 2, 4, 8, 16, 40, 85, 145, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 5
  slopeFloor := 1
  physicalFloor := 642459
  seedFloor := 16

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank134 4812
    · exact Checkpoint.Stock6971Ranks.rank141 5549
    · exact Checkpoint.Stock6971Ranks.rank141 5956
    · exact Checkpoint.Stock6971Ranks.rank155 6902
    · exact Checkpoint.Stock6971Ranks.rank193 8565
    · exact Checkpoint.Stock6971Ranks.rank222 12404
    · exact Checkpoint.Stock6971Ranks.rank242 23768
    · exact Checkpoint.Stock6971Ranks.rank262 50533
    · exact Checkpoint.Stock6971Ranks.rank338 73417
    · exact Checkpoint.Stock6971Ranks.rank319 130391
    · exact Checkpoint.Stock6971Ranks.rank375 121502
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover3005⟩
    · exact ⟨_, cover3006⟩
    · exact ⟨_, cover3007⟩
    · exact ⟨_, cover3008⟩
    · exact ⟨_, cover3009⟩
    · exact ⟨_, cover3010⟩
    · exact ⟨_, cover3011⟩
    · exact ⟨_, cover3012⟩
    · exact ⟨_, cover3013⟩
    · exact ⟨_, cover3014⟩
    · exact ⟨_, cover3015⟩

def price : EarlyPrice := ⟨5, 25, 10, 80/100, 70/100, ![1270386082727, 295389056306, 29910693790, 4785730900], 949068576855087⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle11

namespace Lower6960.Stock6971Transfer.Saved11
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle11.price Lower6960.Stock6971RescueData.Middle11.price :=
  ⟨342, 3707, 65, 802, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle11.plan Lower6960.Stock6971RescueData.Middle11.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 5 16 25 :=
  ⟨Lower6960.Stock6971MainCases.Middle11.plan, Lower6960.Stock6971MainCases.Middle11.price, Lower6960.Stock6971MainCases.Middle11.valid, Lower6960.Stock6971MainCases.Middle11.priced, Lower6960.Stock6971MainCases.Middle11.sources,
   Lower6960.Stock6971RescueData.Middle11.plan, Lower6960.Stock6971RescueData.Middle11.price, Lower6960.Stock6971RescueData.Middle11.sources, Lower6960.Stock6971RescueData.Middle11.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved11


namespace Lower6960.Stock6971MainCases.Middle12
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 8, 12, 18, 21, 21, 40, 65, 75, 75] i
  bank i := ![bank3 1102, bank10 1206, bank24 1404, bank37 1587, bank50 1914, bank63 2304, bank89 2959, bank123 3043, bank83 3955, bank147 5174, bank158 18445, bank211 8704, bank171 27879] i
  head := src3209
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15640, 127940, 591902, 2134290],
    ![24861/2, 98802, 1802727/4, 3185649/2],
    ![29433/8, 465849/16, 234310, 824148],
    ![17323/9, 179741/12, 2424405/16, 8384121/16],
    ![81680/81, 214120/27, 241121/3, 561759/2],
    ![81680/81, 214120/27, 241121/3, 561759/2],
    ![250508/361, 1978132/361, 8911322/169, 31264794/169],
    ![250508/361, 593893/121, 203881/4, 9259849/64],
    ![254619/484, 593893/121, 771225/16, 9259849/64],
    ![254619/484, 878279/200, 1975937/49, 13667121/98],
    ![480716/1323, 878279/200, 1975937/49, 13667121/98],
    ![480716/1323, 20860364/5329, 22055936/625, 75759616/625],
    ![1826342/5329, 20860364/5329, 22055936/625, 75759616/625]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 7, 7, 0, 0, 7, 0, 0, 1, 13, 13, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 6 1 770951 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5283, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3209⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_8_50_1914
    · exact Checkpoint.MidJoinStockFreeRows.free_12_63_2304
    · exact Checkpoint.MidJoinStockFreeRows.free_18_89_2959
    · exact Checkpoint.MidJoinStockFreeRows.free_21_123_3043
    · exact Checkpoint.MidJoinStockFreeRows.free_21_83_3955
    · exact Checkpoint.MidJoinStockFreeRows.free_40_147_5174
    · exact Checkpoint.MidJoinStockFreeRows.free_65_158_18445
    · exact Checkpoint.MidJoinStockFreeRows.free_75_211_8704
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [260269340, 333448103, 332721037, 331689630, 148946676, 148798054, 148733031, 36788937, 69206913, 73668909, 104018099, 88458518, 226537110], [1395717, 1034209, 1036205, 1039036, 2588358, 2590833, 2591916, 11095989, 5805310, 5442857, 3791487, 4499960, 1643624],
  ![120250428730200, 1616025677400, 203883399000, 5549227380], 143175419085649776⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 7, 7, 7, 29, 16, 15, 10, 12, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle12

namespace Lower6960.Stock6971RescueData.Middle12
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,1⟩
  bank i := ![bank101 5097, bank101 5593, bank133 6366, bank141 7411, bank156 9150, bank193 11665, bank222 15341, bank224 17962, bank242 25782, bank322 78453, bank362 129545] i
  reserve i := ![0, 1, 2, 4, 8, 13, 20, 25, 40, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 770951
  seedFloor := 1

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank101 5097
    · exact Checkpoint.Stock6971Ranks.rank101 5593
    · exact Checkpoint.Stock6971Ranks.rank133 6366
    · exact Checkpoint.Stock6971Ranks.rank141 7411
    · exact Checkpoint.Stock6971Ranks.rank156 9150
    · exact Checkpoint.Stock6971Ranks.rank193 11665
    · exact Checkpoint.Stock6971Ranks.rank222 15341
    · exact Checkpoint.Stock6971Ranks.rank224 17962
    · exact Checkpoint.Stock6971Ranks.rank242 25782
    · exact Checkpoint.Stock6971Ranks.rank322 78453
    · exact Checkpoint.Stock6971Ranks.rank362 129545
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover3050⟩
    · exact ⟨_, cover3051⟩
    · exact ⟨_, cover3052⟩
    · exact ⟨_, cover3053⟩
    · exact ⟨_, cover3054⟩
    · exact ⟨_, cover3055⟩
    · exact ⟨_, cover3056⟩
    · exact ⟨_, cover3057⟩
    · exact ⟨_, cover3058⟩
    · exact ⟨_, cover3059⟩
    · exact ⟨_, cover3060⟩

def price : EarlyPrice := ⟨6, 1, 10, 95/100, 80/100, ![50486277400, 255947575810, 993006560, 4964997128], 343189794041869⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle12

namespace Lower6960.Stock6971Transfer.Saved12
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle12.price Lower6960.Stock6971RescueData.Middle12.price :=
  ⟨342, 3914, 96, 536, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle12.plan Lower6960.Stock6971RescueData.Middle12.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 6 1 1 :=
  ⟨Lower6960.Stock6971MainCases.Middle12.plan, Lower6960.Stock6971MainCases.Middle12.price, Lower6960.Stock6971MainCases.Middle12.valid, Lower6960.Stock6971MainCases.Middle12.priced, Lower6960.Stock6971MainCases.Middle12.sources,
   Lower6960.Stock6971RescueData.Middle12.plan, Lower6960.Stock6971RescueData.Middle12.price, Lower6960.Stock6971RescueData.Middle12.sources, Lower6960.Stock6971RescueData.Middle12.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved12


namespace Lower6960.Stock6971MainCases.Middle13
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 12
  reserve i := ![0, 1, 3, 5, 7, 10, 15, 15, 21, 30, 65, 65, 75] i
  bank i := ![bank3 1102, bank10 1206, bank24 1404, bank36 1602, bank42 1886, bank52 2212, bank65 2772, bank93 2467, bank83 3955, bank139 4010, bank199 7608, bank158 18445, bank171 27879] i
  head := src3210
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15193, 127451, 590512, 2148349],
    ![24861/2, 98379, 448743, 1578654],
    ![29433/8, 115957/4, 2099672/9, 816816],
    ![34345/18, 133535/9, 606329/4, 1048509/2],
    ![36739/32, 150841/16, 909052/9, 9875096/25],
    ![86036/121, 705908/121, 455636/7, 236368],
    ![86036/121, 705908/121, 455636/7, 236368],
    ![86036/121, 705908/121, 455636/7, 2348584/11],
    ![254619/484, 46036/9, 771225/16, 211310],
    ![254619/484, 356303/75, 6394400/147, 2999480/21],
    ![694280/1323, 584120/147, 4332756/121, 14470416/121],
    ![480716/1323, 584120/147, 4332756/121, 14470416/121],
    ![1826342/5329, 584120/147, 4332756/121, 14470416/121]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 1, 7, 8, 0, 1, 10, 10, 3, 3, 21, 21, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 6 2 770951 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5236, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3210⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_36_1602
    · exact Checkpoint.MidJoinStockFreeRows.free_7_42_1886
    · exact Checkpoint.MidJoinStockFreeRows.free_10_52_2212
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_15_93_2467
    · exact Checkpoint.MidJoinStockFreeRows.free_21_83_3955
    · exact Checkpoint.MidJoinStockFreeRows.free_30_139_4010
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_65_158_18445
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [256663090, 329157230, 329090072, 328302980, 329492083, 115460038, 113571836, 58791969, 86878009, 78055947, 94443752, 105891780, 227197779], [1414194, 1045987, 1046171, 1048332, 1045068, 3395621, 3459327, 6868558, 4580586, 5128013, 4197679, 3726344, 1638184],
  ![120601125048780, 1615308715236, 204478001100, 5228230320], 141485236426336530⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 9, 10, 18, 13, 14, 12, 10, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle13

namespace Lower6960.Stock6971RescueData.Middle13
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,3⟩
  bank i := ![bank100 5118, bank101 5483, bank134 6487, bank142 7989, bank157 9999, bank200 13386, bank224 17611, bank247 37514, bank224 41393, bank321 79638, bank362 127011] i
  reserve i := ![0, 1, 3, 6, 10, 16, 25, 65, 50, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 770951
  seedFloor := 2

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank100 5118
    · exact Checkpoint.Stock6971Ranks.rank101 5483
    · exact Checkpoint.Stock6971Ranks.rank134 6487
    · exact Checkpoint.Stock6971Ranks.rank142 7989
    · exact Checkpoint.Stock6971Ranks.rank157 9999
    · exact Checkpoint.Stock6971Ranks.rank200 13386
    · exact Checkpoint.Stock6971Ranks.rank224 17611
    · exact Checkpoint.Stock6971Ranks.rank247 37514
    · exact Checkpoint.Stock6971Ranks.rank224 41393
    · exact Checkpoint.Stock6971Ranks.rank321 79638
    · exact Checkpoint.Stock6971Ranks.rank362 127011
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover3061⟩
    · exact ⟨_, cover3062⟩
    · exact ⟨_, cover3063⟩
    · exact ⟨_, cover3064⟩
    · exact ⟨_, cover3065⟩
    · exact ⟨_, cover3066⟩
    · exact ⟨_, cover3067⟩
    · exact ⟨_, cover3069⟩
    · exact ⟨_, cover3068⟩
    · exact ⟨_, cover3070⟩
    · exact ⟨_, cover3071⟩

def price : EarlyPrice := ⟨6, 3, 10, 95/100, 80/100, ![148495164672, 258045791550, 2978999296, 4964997128], 383644435568444⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle13

namespace Lower6960.Stock6971Transfer.Saved13
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle13.price Lower6960.Stock6971RescueData.Middle13.price :=
  ⟨342, 3973, 68, 547, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle13.plan Lower6960.Stock6971RescueData.Middle13.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 6 2 3 :=
  ⟨Lower6960.Stock6971MainCases.Middle13.plan, Lower6960.Stock6971MainCases.Middle13.price, Lower6960.Stock6971MainCases.Middle13.valid, Lower6960.Stock6971MainCases.Middle13.priced, Lower6960.Stock6971MainCases.Middle13.sources,
   Lower6960.Stock6971RescueData.Middle13.plan, Lower6960.Stock6971RescueData.Middle13.price, Lower6960.Stock6971RescueData.Middle13.sources, Lower6960.Stock6971RescueData.Middle13.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved13


namespace Lower6960.Stock6971MainCases.Middle14
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 11
  reserve i := ![0, 1, 2, 3, 5, 8, 12, 21, 21, 65, 65, 75] i
  bank i := ![bank3 1102, bank10 1206, bank19 1276, bank24 1404, bank37 1587, bank50 1914, bank63 2304, bank108 3149, bank83 3955, bank167 13649, bank199 7608, bank171 27879] i
  head := src3211
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8]
  historyValues := [![15589, 127234, 588887, 2113876],
    ![24861/2, 97533, 889731/2, 1550313],
    ![6218, 427742/9, 889731/2, 1550313],
    ![29433/8, 229893/8, 693812/3, 802152],
    ![17323/9, 44336/3, 1196199/8, 4080177/8],
    ![81680/81, 211300/27, 79324, 273383],
    ![81680/81, 211300/27, 79324, 273383],
    ![76938/121, 573674/121, 1520967/32, 9916201/64],
    ![254619/484, 573674/121, 1520967/32, 9916201/64],
    ![55840/147, 573674/121, 22153341/484, 9916201/64],
    ![55840/147, 1736380/441, 4332756/121, 14470416/121],
    ![1826342/5329, 1736380/441, 4332756/121, 14470416/121]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 3, 0, 22, 0, 0, 3, 21, 21, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 6 4 770951 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5142, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3211⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_2_19_1276
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_8_50_1914
    · exact Checkpoint.MidJoinStockFreeRows.free_12_63_2304
    · exact Checkpoint.MidJoinStockFreeRows.free_21_108_3149
    · exact Checkpoint.MidJoinStockFreeRows.free_21_83_3955
    · exact Checkpoint.MidJoinStockFreeRows.free_65_167_13649
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [256864296, 327494607, 327459844, 328865926, 328125342, 166871313, 166979956, 155436578, 81836087, 100127842, 116028284, 227078780], [1413163, 1051279, 1051457, 1046786, 1048819, 2289880, 2288071, 2480289, 4880433, 3955319, 3379712, 1639164],
  ![120537957999600, 1615438126120, 204370902000, 4975811940], 141362085882116439⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 4, 4, 3, 3, 7, 7, 7, 13, 11, 9, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle14

namespace Lower6960.Stock6971RescueData.Middle14
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,8⟩
  bank i := ![bank100 4917, bank100 5407, bank101 5832, bank134 6741, bank142 7672, bank193 9675, bank222 12984, bank233 23937, bank297 45731, bank231 53870, bank338 76096] i
  reserve i := ![0, 1, 2, 4, 6, 10, 16, 40, 85, 65, 145] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 770951
  seedFloor := 4

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank100 4917
    · exact Checkpoint.Stock6971Ranks.rank100 5407
    · exact Checkpoint.Stock6971Ranks.rank101 5832
    · exact Checkpoint.Stock6971Ranks.rank134 6741
    · exact Checkpoint.Stock6971Ranks.rank142 7672
    · exact Checkpoint.Stock6971Ranks.rank193 9675
    · exact Checkpoint.Stock6971Ranks.rank222 12984
    · exact Checkpoint.Stock6971Ranks.rank233 23937
    · exact Checkpoint.Stock6971Ranks.rank297 45731
    · exact Checkpoint.Stock6971Ranks.rank231 53870
    · exact Checkpoint.Stock6971Ranks.rank338 76096
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover3072⟩
    · exact ⟨_, cover3073⟩
    · exact ⟨_, cover3074⟩
    · exact ⟨_, cover3075⟩
    · exact ⟨_, cover3076⟩
    · exact ⟨_, cover3077⟩
    · exact ⟨_, cover3078⟩
    · exact ⟨_, cover3079⟩
    · exact ⟨_, cover3081⟩
    · exact ⟨_, cover3080⟩
    · exact ⟨_, cover3082⟩

def price : EarlyPrice := ⟨6, 8, 10, 90/100, 80/100, ![237246782080, 167609526256, 5456027500, 3410025500], 397131270001806⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle14

namespace Lower6960.Stock6971Transfer.Saved14
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle14.price Lower6960.Stock6971RescueData.Middle14.price :=
  ⟨342, 3937, 64, 617, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle14.plan Lower6960.Stock6971RescueData.Middle14.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 6 4 8 :=
  ⟨Lower6960.Stock6971MainCases.Middle14.plan, Lower6960.Stock6971MainCases.Middle14.price, Lower6960.Stock6971MainCases.Middle14.valid, Lower6960.Stock6971MainCases.Middle14.priced, Lower6960.Stock6971MainCases.Middle14.sources,
   Lower6960.Stock6971RescueData.Middle14.plan, Lower6960.Stock6971RescueData.Middle14.price, Lower6960.Stock6971RescueData.Middle14.sources, Lower6960.Stock6971RescueData.Middle14.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved14


namespace Lower6960.Stock6971MainCases.Middle15
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 13, 21, 40, 40, 65, 65, 105, 75, 75] i
  bank i := ![bank3 1102, bank10 1206, bank19 1276, bank24 1404, bank28 1523, bank37 1587, bank42 1886, bank52 2212, bank65 2772, bank83 3955, bank83 2285, bank123 3043, bank122 10626, bank159 5020, bank199 7608, bank158 18445, bank230 11634, bank172 23613, bank171 27879] i
  head := src3212
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14995, 125248, 579441, 2110860],
    ![24861/2, 95472, 1741677/4, 2962539/2],
    ![6218, 139451/3, 1741677/4, 2962539/2],
    ![29433/8, 449939/16, 2037010/9, 766428],
    ![62542/25, 484908/25, 312215/2, 2319529/4],
    ![17323/9, 57817/4, 2340415/16, 7796931/16],
    ![36739/32, 292961/32, 909052/9, 9265918/25],
    ![86036/121, 685559/121, 3098043/49, 1552508/7],
    ![86036/121, 685559/121, 3098043/49, 1552508/7],
    ![254619/484, 2199562/441, 771225/16, 2775845/14],
    ![254619/484, 2199562/441, 771225/16, 2775845/14],
    ![254619/484, 571693/121, 771225/16, 9259849/64],
    ![41249/100, 571693/121, 771225/16, 9259849/64],
    ![41249/100, 68527/16, 1960310/49, 6300100/49],
    ![41249/100, 1697450/441, 34407849/968, 14016789/121],
    ![480716/1323, 1697450/441, 34407849/968, 14016789/121],
    ![480716/1323, 1146695/306, 29290475/864, 2762244/25],
    ![1872696/5329, 1146695/306, 29290475/864, 2762244/25],
    ![1826342/5329, 1146695/306, 29290475/864, 2762244/25]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 8, 0, 0, 0, 0, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 34, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 6 9 770951 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4913, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3212⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_2_19_1276
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_28_1523
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_7_42_1886
    · exact Checkpoint.MidJoinStockFreeRows.free_10_52_2212
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_21_83_3955
    · exact Checkpoint.MidJoinStockFreeRows.free_13_83_2285
    · exact Checkpoint.MidJoinStockFreeRows.free_21_123_3043
    · exact Checkpoint.MidJoinStockFreeRows.free_40_122_10626
    · exact Checkpoint.MidJoinStockFreeRows.free_40_159_5020
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_65_158_18445
    · exact Checkpoint.MidJoinStockFreeRows.free_105_230_11634
    · exact Checkpoint.MidJoinStockFreeRows.free_75_172_23613
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [247574701, 317578016, 316838168, 316974592, 316355098, 316779987, 317322018, 146948332, 147088938, 147177836, 146986348, 69950410, 69987922, 68435804, 79582066, 124211412, 100670807, 100000000, 224738620], [1470392, 1102088, 1105879, 1105180, 1108354, 1106177, 1103399, 2621634, 2619293, 2617812, 2621001, 5738847, 5735861, 5875297, 5022453, 3150608, 3932368, 3960723, 1658434],
  ![119295754268400, 1617977164700, 211159400400, 5990119320], 135180097326158944⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 15, 16, 14, 9, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle15

namespace Lower6960.Stock6971RescueData.Middle15
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,15⟩
  bank i := ![bank100 4429, bank100 4867, bank134 5606, bank142 6901, bank156 8679, bank221 13432, bank234 21321, bank225 35081, bank297 41180, bank339 67845, bank318 173646] i
  reserve i := ![0, 1, 3, 6, 10, 20, 40, 50, 85, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 770951
  seedFloor := 9

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank100 4429
    · exact Checkpoint.Stock6971Ranks.rank100 4867
    · exact Checkpoint.Stock6971Ranks.rank134 5606
    · exact Checkpoint.Stock6971Ranks.rank142 6901
    · exact Checkpoint.Stock6971Ranks.rank156 8679
    · exact Checkpoint.Stock6971Ranks.rank221 13432
    · exact Checkpoint.Stock6971Ranks.rank234 21321
    · exact Checkpoint.Stock6971Ranks.rank225 35081
    · exact Checkpoint.Stock6971Ranks.rank297 41180
    · exact Checkpoint.Stock6971Ranks.rank339 67845
    · exact Checkpoint.Stock6971Ranks.rank318 173646
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover3083⟩
    · exact ⟨_, cover3084⟩
    · exact ⟨_, cover3085⟩
    · exact ⟨_, cover3086⟩
    · exact ⟨_, cover3087⟩
    · exact ⟨_, cover3088⟩
    · exact ⟨_, cover3089⟩
    · exact ⟨_, cover3090⟩
    · exact ⟨_, cover3091⟩
    · exact ⟨_, cover3092⟩
    · exact ⟨_, cover3093⟩

def price : EarlyPrice := ⟨6, 15, 10, 85/100, 80/100, ![1015089368040, 368633406276, 10498949040, 3499660456], 642127230244147⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle15

namespace Lower6960.Stock6971Transfer.Saved15
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle15.price Lower6960.Stock6971RescueData.Middle15.price :=
  ⟨342, 3747, 57, 649, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle15.plan Lower6960.Stock6971RescueData.Middle15.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 6 9 15 :=
  ⟨Lower6960.Stock6971MainCases.Middle15.plan, Lower6960.Stock6971MainCases.Middle15.price, Lower6960.Stock6971MainCases.Middle15.valid, Lower6960.Stock6971MainCases.Middle15.priced, Lower6960.Stock6971MainCases.Middle15.sources,
   Lower6960.Stock6971RescueData.Middle15.plan, Lower6960.Stock6971RescueData.Middle15.price, Lower6960.Stock6971RescueData.Middle15.sources, Lower6960.Stock6971RescueData.Middle15.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved15

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockVariants2. -/
section PackedOriginalSource

















































set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Lower6960.Stock6971MainCases.Middle16
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 16
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 13, 21, 25, 40, 40, 65, 75, 105, 75, 75] i
  bank i := ![bank3 1102, bank10 1206, bank19 1276, bank24 1404, bank33 1472, bank42 1693, bank55 1948, bank72 2320, bank108 3149, bank103 4148, bank124 10359, bank159 5020, bank199 7608, bank187 16602, bank230 11634, bank172 23613, bank171 27879] i
  head := src3213
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  historyValues := [![15703, 125368, 579801, 2014530],
    ![24861/2, 92763, 423003, 1454436],
    ![6218, 406012/9, 423003, 1454436],
    ![29433/8, 109249/4, 1978616/9, 719472],
    ![65616/25, 471616/25, 158976, 541696],
    ![73478/49, 76694/7, 2418488/25, 2866249/9],
    ![45497/50, 160041/25, 72563, 237169],
    ![45497/50, 160041/25, 1746434/25, 215296],
    ![76938/121, 545054/121, 1520967/32, 7261594/49],
    ![76938/121, 545054/121, 1520967/32, 7261594/49],
    ![20667/50, 545054/121, 1520967/32, 7261594/49],
    ![20667/50, 16605/4, 1960310/49, 92608960/729],
    ![20667/50, 182920/49, 8344833/242, 57881664/529],
    ![1960504/5329, 182920/49, 8344833/242, 57881664/529],
    ![1960504/5329, 556040/153, 5813676/175, 536560080/5041],
    ![1872696/5329, 556040/153, 5813676/175, 536560080/5041],
    ![1826342/5329, 556040/153, 5813676/175, 536560080/5041]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 7, 8, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 13, 14, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 35, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 6 16 770951 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4612, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3213⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_2_19_1276
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_33_1472
    · exact Checkpoint.MidJoinStockFreeRows.free_6_42_1693
    · exact Checkpoint.MidJoinStockFreeRows.free_9_55_1948
    · exact Checkpoint.MidJoinStockFreeRows.free_13_72_2320
    · exact Checkpoint.MidJoinStockFreeRows.free_21_108_3149
    · exact Checkpoint.MidJoinStockFreeRows.free_25_103_4148
    · exact Checkpoint.MidJoinStockFreeRows.free_40_124_10359
    · exact Checkpoint.MidJoinStockFreeRows.free_40_159_5020
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_75_187_16602
    · exact Checkpoint.MidJoinStockFreeRows.free_105_230_11634
    · exact Checkpoint.MidJoinStockFreeRows.free_75_172_23613
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [246459942, 314531187, 314435749, 314573787, 315124664, 313078545, 160002366, 159978211, 56282923, 72574561, 72387183, 67238713, 76637417, 119925918, 99052906, 100000000, 223755125], [1479572, 1117699, 1118188, 1117480, 1114658, 1125141, 2404261, 2404663, 7185758, 5529967, 5544882, 5983947, 5226131, 3270589, 4000756, 3960723, 1666532],
  ![118773695452500, 1619044355020, 203874060600, 6216310100], 133263001844188923⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 7, 7, 19, 15, 15, 16, 14, 9, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle16

namespace Lower6960.Stock6971RescueData.Middle16
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,25⟩
  bank i := ![bank101 3691, bank133 4635, bank142 5204, bank156 6628, bank201 11125, bank233 18387, bank261 36629, bank231 40774, bank363 92759, bank317 149537, bank349 94697] i
  reserve i := ![0, 2, 4, 8, 20, 40, 85, 65, 245, 245, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 770951
  seedFloor := 16

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank101 3691
    · exact Checkpoint.Stock6971Ranks.rank133 4635
    · exact Checkpoint.Stock6971Ranks.rank142 5204
    · exact Checkpoint.Stock6971Ranks.rank156 6628
    · exact Checkpoint.Stock6971Ranks.rank201 11125
    · exact Checkpoint.Stock6971Ranks.rank233 18387
    · exact Checkpoint.Stock6971Ranks.rank261 36629
    · exact Checkpoint.Stock6971Ranks.rank231 40774
    · exact Checkpoint.Stock6971Ranks.rank363 92759
    · exact Checkpoint.Stock6971Ranks.rank317 149537
    · exact Checkpoint.Stock6971Ranks.rank349 94697
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover3094⟩
    · exact ⟨_, cover3095⟩
    · exact ⟨_, cover3096⟩
    · exact ⟨_, cover3097⟩
    · exact ⟨_, cover3098⟩
    · exact ⟨_, cover3099⟩
    · exact ⟨_, cover3101⟩
    · exact ⟨_, cover3100⟩
    · exact ⟨_, cover3104⟩
    · exact ⟨_, cover3102⟩
    · exact ⟨_, cover3103⟩

def price : EarlyPrice := ⟨6, 25, 10, 75/100, 70/100, ![1456923588689, 342204655434, 25477675655, 5095552390], 778413970991838⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle16

namespace Lower6960.Stock6971Transfer.Saved16
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle16.price Lower6960.Stock6971RescueData.Middle16.price :=
  ⟨342, 3634, 57, 600, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle16.plan Lower6960.Stock6971RescueData.Middle16.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 6 16 25 :=
  ⟨Lower6960.Stock6971MainCases.Middle16.plan, Lower6960.Stock6971MainCases.Middle16.price, Lower6960.Stock6971MainCases.Middle16.valid, Lower6960.Stock6971MainCases.Middle16.priced, Lower6960.Stock6971MainCases.Middle16.sources,
   Lower6960.Stock6971RescueData.Middle16.plan, Lower6960.Stock6971RescueData.Middle16.price, Lower6960.Stock6971RescueData.Middle16.sources, Lower6960.Stock6971RescueData.Middle16.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved16


namespace Lower6960.Stock6971MainCases.Middle17
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 13, 21, 40, 40, 65, 65, 105, 75, 75] i
  bank i := ![bank3 1102, bank10 1206, bank19 1276, bank24 1404, bank28 1523, bank37 1587, bank42 1886, bank52 2212, bank65 2772, bank83 3955, bank83 2285, bank123 3043, bank122 10626, bank159 5020, bank199 7608, bank158 18445, bank230 11634, bank172 23613, bank171 27879] i
  head := src3216
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14995, 125542, 581107, 2124384],
    ![24861/2, 96354, 1757847/4, 3021633/2],
    ![6218, 422371/9, 1757847/4, 3021633/2],
    ![29433/8, 454153/16, 2056022/9, 781716],
    ![62542/25, 489416/25, 312215/2, 2319529/4],
    ![17323/9, 175117/12, 2362661/16, 7952457/16],
    ![36739/32, 295607/32, 909052/9, 9450746/25],
    ![86036/121, 691733/121, 3125777/49, 1583476/7],
    ![86036/121, 691733/121, 3125777/49, 1583476/7],
    ![254619/484, 2216614/441, 771225/16, 2831215/14],
    ![254619/484, 2216614/441, 771225/16, 2831215/14],
    ![254619/484, 577573/121, 771225/16, 9259849/64],
    ![41249/100, 577573/121, 771225/16, 9259849/64],
    ![41249/100, 69213/16, 1960310/49, 6300100/49],
    ![41249/100, 571370/147, 4332756/121, 14296383/121],
    ![480716/1323, 571370/147, 4332756/121, 14296383/121],
    ![480716/1323, 1157965/306, 9858715/288, 48581645/432],
    ![1872696/5329, 1157965/306, 9858715/288, 48581645/432],
    ![1826342/5329, 1157965/306, 9858715/288, 48581645/432]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 8, 0, 0, 0, 0, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 22, 3, 0, 0, 0, 0, 4, 34, 34, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 7 1 899443 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5011, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3216⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_2_19_1276
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_28_1523
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_7_42_1886
    · exact Checkpoint.MidJoinStockFreeRows.free_10_52_2212
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_21_83_3955
    · exact Checkpoint.MidJoinStockFreeRows.free_13_83_2285
    · exact Checkpoint.MidJoinStockFreeRows.free_21_123_3043
    · exact Checkpoint.MidJoinStockFreeRows.free_40_122_10626
    · exact Checkpoint.MidJoinStockFreeRows.free_40_159_5020
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_65_158_18445
    · exact Checkpoint.MidJoinStockFreeRows.free_105_230_11634
    · exact Checkpoint.MidJoinStockFreeRows.free_75_172_23613
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [249504419, 317806646, 317701600, 318163221, 318555395, 317436444, 318846090, 146729087, 147237758, 146834290, 146774223, 70117426, 70138108, 68833213, 80536997, 124550565, 100945136, 100000000, 225157143], [1454502, 1100916, 1101455, 1099089, 1097080, 1102813, 1095591, 2626432, 2616815, 2624122, 2625441, 5725553, 5723907, 5839228, 4957691, 3141113, 3920772, 3960723, 1654988],
  ![119517914647260, 1617522919332, 211735960500, 5953344240], 136178080847101756⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 8, 7, 8, 8, 15, 15, 16, 13, 9, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle17

namespace Lower6960.Stock6971RescueData.Middle17
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,7,1,1⟩
  bank i := ![bank101 4013, bank101 4313, bank100 4784, bank134 5475, bank156 7147, bank193 9040, bank223 12039, bank224 16391, bank240 23463, bank296 46573, bank363 101037] i
  reserve i := ![0, 1, 2, 4, 8, 13, 20, 32, 50, 110, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 899443
  seedFloor := 1

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank101 4013
    · exact Checkpoint.Stock6971Ranks.rank101 4313
    · exact Checkpoint.Stock6971Ranks.rank100 4784
    · exact Checkpoint.Stock6971Ranks.rank134 5475
    · exact Checkpoint.Stock6971Ranks.rank156 7147
    · exact Checkpoint.Stock6971Ranks.rank193 9040
    · exact Checkpoint.Stock6971Ranks.rank223 12039
    · exact Checkpoint.Stock6971Ranks.rank224 16391
    · exact Checkpoint.Stock6971Ranks.rank240 23463
    · exact Checkpoint.Stock6971Ranks.rank296 46573
    · exact Checkpoint.Stock6971Ranks.rank363 101037
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover3134⟩
    · exact ⟨_, cover3135⟩
    · exact ⟨_, cover3136⟩
    · exact ⟨_, cover3137⟩
    · exact ⟨_, cover3138⟩
    · exact ⟨_, cover3139⟩
    · exact ⟨_, cover3140⟩
    · exact ⟨_, cover3141⟩
    · exact ⟨_, cover3142⟩
    · exact ⟨_, cover3143⟩
    · exact ⟨_, cover3144⟩

def price : EarlyPrice := ⟨7, 1, 10, 95/100, 80/100, ![39376139640, 239746809337, 1019117800, 6114657115], 261331633533598⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle17

namespace Lower6960.Stock6971Transfer.Saved17
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle17.price Lower6960.Stock6971RescueData.Middle17.price :=
  ⟨342, 3784, 93, 421, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle17.plan Lower6960.Stock6971RescueData.Middle17.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 7 1 1 :=
  ⟨Lower6960.Stock6971MainCases.Middle17.plan, Lower6960.Stock6971MainCases.Middle17.price, Lower6960.Stock6971MainCases.Middle17.valid, Lower6960.Stock6971MainCases.Middle17.priced, Lower6960.Stock6971MainCases.Middle17.sources,
   Lower6960.Stock6971RescueData.Middle17.plan, Lower6960.Stock6971RescueData.Middle17.price, Lower6960.Stock6971RescueData.Middle17.sources, Lower6960.Stock6971RescueData.Middle17.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved17


namespace Lower6960.Stock6971MainCases.Middle18
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 13, 21, 40, 40, 65, 65, 105, 75, 75] i
  bank i := ![bank3 1102, bank10 1206, bank19 1276, bank24 1404, bank28 1523, bank37 1587, bank42 1886, bank52 2212, bank65 2772, bank83 3955, bank83 2285, bank123 3043, bank122 10626, bank159 5020, bank199 7608, bank158 18445, bank230 11634, bank172 23613, bank171 27879] i
  head := src3217
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14995, 125419, 580410, 2118726],
    ![24861/2, 95985, 875541/2, 1498455],
    ![6218, 140230/3, 875541/2, 1498455],
    ![29433/8, 226195/8, 2048068/9, 775320],
    ![62542/25, 97506/5, 312215/2, 2319529/4],
    ![17323/9, 14535, 1176677/8, 3943695/8],
    ![36739/32, 73625/8, 909052/9, 1874684/5],
    ![86036/121, 62650/11, 444882/7, 224360],
    ![86036/121, 62650/11, 444882/7, 224360],
    ![254619/484, 315640/63, 771225/16, 200575],
    ![254619/484, 315640/63, 771225/16, 200575],
    ![254619/484, 4753, 771225/16, 9259849/64],
    ![41249/100, 4753, 771225/16, 9259849/64],
    ![41249/100, 34463/8, 1960310/49, 6300100/49],
    ![41249/100, 1707140/441, 17301309/484, 14179410/121],
    ![480716/1323, 1707140/441, 17301309/484, 14179410/121],
    ![480716/1323, 576625/153, 14728315/432, 24092075/216],
    ![1872696/5329, 576625/153, 14728315/432, 24092075/216],
    ![1826342/5329, 576625/153, 14728315/432, 24092075/216]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 8, 0, 0, 0, 0, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 34, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 7 2 899443 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4970, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3217⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_2_19_1276
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_28_1523
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_7_42_1886
    · exact Checkpoint.MidJoinStockFreeRows.free_10_52_2212
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_21_83_3955
    · exact Checkpoint.MidJoinStockFreeRows.free_13_83_2285
    · exact Checkpoint.MidJoinStockFreeRows.free_21_123_3043
    · exact Checkpoint.MidJoinStockFreeRows.free_40_122_10626
    · exact Checkpoint.MidJoinStockFreeRows.free_40_159_5020
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_65_158_18445
    · exact Checkpoint.MidJoinStockFreeRows.free_105_230_11634
    · exact Checkpoint.MidJoinStockFreeRows.free_75_172_23613
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [248697088, 317545660, 316822379, 316869119, 316271261, 317493267, 316333535, 154922504, 154901323, 154945124, 154574555, 69947002, 69984857, 68666950, 81497660, 124199456, 100665208, 100000000, 224982047], [1461150, 1102254, 1105959, 1105720, 1108783, 1102522, 1108464, 2488850, 2489202, 2488473, 2494644, 5739119, 5736105, 5854318, 4900559, 3150943, 3932604, 3960723, 1656429],
  ![119424970188540, 1617712815688, 211139075200, 5968729920], 135706449386724969⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 15, 15, 16, 13, 9, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle18

namespace Lower6960.Stock6971RescueData.Middle18
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,7,1,3⟩
  bank i := ![bank101 3952, bank100 4351, bank100 5136, bank143 6836, bank192 9144, bank202 11365, bank240 23105, bank239 45432, bank307 58495, bank350 96095] i
  reserve i := ![0, 1, 3, 8, 13, 20, 50, 85, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 899443
  seedFloor := 2

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank101 3952
    · exact Checkpoint.Stock6971Ranks.rank100 4351
    · exact Checkpoint.Stock6971Ranks.rank100 5136
    · exact Checkpoint.Stock6971Ranks.rank143 6836
    · exact Checkpoint.Stock6971Ranks.rank192 9144
    · exact Checkpoint.Stock6971Ranks.rank202 11365
    · exact Checkpoint.Stock6971Ranks.rank240 23105
    · exact Checkpoint.Stock6971Ranks.rank239 45432
    · exact Checkpoint.Stock6971Ranks.rank307 58495
    · exact Checkpoint.Stock6971Ranks.rank350 96095
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover3145⟩
    · exact ⟨_, cover3146⟩
    · exact ⟨_, cover3147⟩
    · exact ⟨_, cover3148⟩
    · exact ⟨_, cover3149⟩
    · exact ⟨_, cover3150⟩
    · exact ⟨_, cover3151⟩
    · exact ⟨_, cover3152⟩
    · exact ⟨_, cover3153⟩
    · exact ⟨_, cover3154⟩

def price : EarlyPrice := ⟨7, 3, 9, 95/100, 80/100, ![112349661440, 233405709539, 2541736448, 5083466374], 288410059624408⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle18

namespace Lower6960.Stock6971Transfer.Saved18
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle18.price Lower6960.Stock6971RescueData.Middle18.price :=
  ⟨342, 3768, 65, 417, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle18.plan Lower6960.Stock6971RescueData.Middle18.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 7 2 3 :=
  ⟨Lower6960.Stock6971MainCases.Middle18.plan, Lower6960.Stock6971MainCases.Middle18.price, Lower6960.Stock6971MainCases.Middle18.valid, Lower6960.Stock6971MainCases.Middle18.priced, Lower6960.Stock6971MainCases.Middle18.sources,
   Lower6960.Stock6971RescueData.Middle18.plan, Lower6960.Stock6971RescueData.Middle18.price, Lower6960.Stock6971RescueData.Middle18.sources, Lower6960.Stock6971RescueData.Middle18.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved18


namespace Lower6960.Stock6971MainCases.Middle19
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 13, 21, 40, 40, 65, 65, 105, 75] i
  bank i := ![bank3 1102, bank10 1206, bank19 1276, bank24 1404, bank28 1523, bank37 1587, bank42 1886, bank52 2212, bank65 2772, bank83 3955, bank83 2285, bank123 3043, bank122 10626, bank159 5020, bank199 7608, bank158 18445, bank230 11634, bank171 27879] i
  head := src3218
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14995, 125179, 579050, 2107686],
    ![24861/2, 95265, 868941/2, 1474335],
    ![6218, 417410/9, 868941/2, 1474335],
    ![29433/8, 224475/8, 677516/3, 762840],
    ![62542/25, 19354, 312215/2, 2319529/4],
    ![17323/9, 43265/3, 1167597/8, 3880215/8],
    ![36739/32, 73085/8, 909052/9, 1844508/5],
    ![86036/121, 684110/121, 3091534/49, 1545240/7],
    ![86036/121, 684110/121, 3091534/49, 1545240/7],
    ![254619/484, 2195560/441, 771225/16, 1381425/7],
    ![254619/484, 2195560/441, 771225/16, 1381425/7],
    ![254619/484, 570313/121, 771225/16, 9259849/64],
    ![41249/100, 570313/121, 771225/16, 9259849/64],
    ![41249/100, 34183/8, 1960310/49, 6300100/49],
    ![41249/100, 1693540/441, 17164629/484, 13951170/121],
    ![480716/1323, 1693540/441, 17164629/484, 13951170/121],
    ![480716/1323, 190675/51, 14611715/432, 2762244/25],
    ![1826342/5329, 190675/51, 14611715/432, 2762244/25]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 8, 0, 0, 0, 0, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 34, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 7 4 899443 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4890, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3218⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_2_19_1276
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_28_1523
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_7_42_1886
    · exact Checkpoint.MidJoinStockFreeRows.free_10_52_2212
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_21_83_3955
    · exact Checkpoint.MidJoinStockFreeRows.free_13_83_2285
    · exact Checkpoint.MidJoinStockFreeRows.free_21_123_3043
    · exact Checkpoint.MidJoinStockFreeRows.free_40_122_10626
    · exact Checkpoint.MidJoinStockFreeRows.free_40_159_5020
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_65_158_18445
    · exact Checkpoint.MidJoinStockFreeRows.free_105_230_11634
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [247121808, 315520695, 315559081, 315472880, 315329532, 314654369, 314515481, 147162387, 147055704, 147087099, 147071052, 69753772, 69847566, 68342535, 78924057, 123027857, 124089738, 224640395], [1474121, 1112629, 1112432, 1112874, 1113608, 1117068, 1117779, 2618070, 2619846, 2619323, 2619591, 5755677, 5747164, 5883763, 5067966, 3183744, 3154015, 1659243],
  ![119243614473900, 1618084027180, 209147356900, 5998749540], 134528693312974125⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 16, 16, 16, 14, 9, 9, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle19

namespace Lower6960.Stock6971RescueData.Middle19
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,7,1,8⟩
  bank i := ![bank79 3725, bank100 4219, bank100 4568, bank100 5473, bank142 6690, bank201 11139, bank201 17888, bank233 18660, bank306 57467, bank258 88020, bank349 94423] i
  reserve i := ![0, 1, 2, 4, 8, 20, 32, 40, 145, 145, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 899443
  seedFloor := 4

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank79 3725
    · exact Checkpoint.Stock6971Ranks.rank100 4219
    · exact Checkpoint.Stock6971Ranks.rank100 4568
    · exact Checkpoint.Stock6971Ranks.rank100 5473
    · exact Checkpoint.Stock6971Ranks.rank142 6690
    · exact Checkpoint.Stock6971Ranks.rank201 11139
    · exact Checkpoint.Stock6971Ranks.rank201 17888
    · exact Checkpoint.Stock6971Ranks.rank233 18660
    · exact Checkpoint.Stock6971Ranks.rank306 57467
    · exact Checkpoint.Stock6971Ranks.rank258 88020
    · exact Checkpoint.Stock6971Ranks.rank349 94423
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover3155⟩
    · exact ⟨_, cover3156⟩
    · exact ⟨_, cover3157⟩
    · exact ⟨_, cover3158⟩
    · exact ⟨_, cover3159⟩
    · exact ⟨_, cover3160⟩
    · exact ⟨_, cover3161⟩
    · exact ⟨_, cover3162⟩
    · exact ⟨_, cover3164⟩
    · exact ⟨_, cover3163⟩
    · exact ⟨_, cover3165⟩

def price : EarlyPrice := ⟨7, 8, 10, 90/100, 80/100, ![294385419790, 244181723513, 6603352140, 4952521518], 359932367994241⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle19

namespace Lower6960.Stock6971Transfer.Saved19
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle19.price Lower6960.Stock6971RescueData.Middle19.price :=
  ⟨342, 3738, 57, 452, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle19.plan Lower6960.Stock6971RescueData.Middle19.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 7 4 8 :=
  ⟨Lower6960.Stock6971MainCases.Middle19.plan, Lower6960.Stock6971MainCases.Middle19.price, Lower6960.Stock6971MainCases.Middle19.valid, Lower6960.Stock6971MainCases.Middle19.priced, Lower6960.Stock6971MainCases.Middle19.sources,
   Lower6960.Stock6971RescueData.Middle19.plan, Lower6960.Stock6971RescueData.Middle19.price, Lower6960.Stock6971RescueData.Middle19.sources, Lower6960.Stock6971RescueData.Middle19.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved19


namespace Lower6960.Stock6971MainCases.Middle20
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 13, 21, 40, 40, 65, 75, 105, 75, 75] i
  bank i := ![bank3 1102, bank10 1206, bank19 1276, bank24 1404, bank33 1472, bank37 1587, bank42 1886, bank52 2212, bank65 2772, bank83 3955, bank83 2285, bank123 3043, bank124 10359, bank159 5020, bank199 7608, bank187 16602, bank230 11634, bank172 23613, bank171 27879] i
  head := src3219
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![15024, 124607, 576015, 2077229],
    ![24861/2, 93510, 1705707/4, 1454436],
    ![6218, 409415/9, 1705707/4, 1454436],
    ![29433/8, 440565/16, 664906/3, 732420],
    ![65616/25, 19024, 158976, 541696],
    ![17323/9, 169745/12, 2290929/16, 7450965/16],
    ![36739/32, 287075/32, 909052/9, 1770954/5],
    ![86036/121, 61075/11, 3036349/49, 1483620/7],
    ![86036/121, 61075/11, 3036349/49, 1483620/7],
    ![254619/484, 2161630/441, 771225/16, 15642025/81],
    ![254619/484, 2161630/441, 771225/16, 15642025/81],
    ![254619/484, 50783/11, 771225/16, 9259849/64],
    ![20667/50, 50783/11, 771225/16, 9259849/64],
    ![20667/50, 67001/16, 1960310/49, 6300100/49],
    ![20667/50, 1660390/441, 33662943/968, 13394835/121],
    ![1960504/5329, 1660390/441, 33662943/968, 13394835/121],
    ![1960504/5329, 124625/34, 5813676/175, 546216300/5041],
    ![1872696/5329, 124625/34, 5813676/175, 546216300/5041],
    ![1826342/5329, 124625/34, 5813676/175, 546216300/5041]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 1, 7, 8, 0, 0, 0, 0, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 22, 22, 3, 0, 0, 0, 0, 4, 34, 35, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 7 9 899443 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4695, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3219⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_2_19_1276
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_33_1472
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_7_42_1886
    · exact Checkpoint.MidJoinStockFreeRows.free_10_52_2212
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_21_83_3955
    · exact Checkpoint.MidJoinStockFreeRows.free_13_83_2285
    · exact Checkpoint.MidJoinStockFreeRows.free_21_123_3043
    · exact Checkpoint.MidJoinStockFreeRows.free_40_124_10359
    · exact Checkpoint.MidJoinStockFreeRows.free_40_159_5020
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_75_187_16602
    · exact Checkpoint.MidJoinStockFreeRows.free_105_230_11634
    · exact Checkpoint.MidJoinStockFreeRows.free_75_172_23613
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [243473644, 310450673, 311054673, 311326176, 311029889, 311279506, 310729566, 145484831, 145516678, 145802952, 145648733, 69979938, 69998712, 67575717, 87879174, 122892878, 99175070, 100000000, 223857562], [1504162, 1138606, 1135511, 1134120, 1135638, 1134359, 1137177, 2653754, 2653055, 2646768, 2650155, 5736497, 5735002, 5953360, 4529219, 3187523, 3995593, 3960723, 1665689],
  ![118828071060840, 1618933276868, 208917892600, 6069706860], 133015971240120916⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 15, 15, 16, 12, 9, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle20

namespace Lower6960.Stock6971RescueData.Middle20
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,7,1,15⟩
  bank i := ![bank101 3537, bank100 3896, bank100 4596, bank143 6108, bank202 10158, bank247 25686, bank217 31947, bank336 68638, bank294 118544, bank305 174005] i
  reserve i := ![0, 1, 3, 8, 20, 65, 50, 190, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 899443
  seedFloor := 9

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank101 3537
    · exact Checkpoint.Stock6971Ranks.rank100 3896
    · exact Checkpoint.Stock6971Ranks.rank100 4596
    · exact Checkpoint.Stock6971Ranks.rank143 6108
    · exact Checkpoint.Stock6971Ranks.rank202 10158
    · exact Checkpoint.Stock6971Ranks.rank247 25686
    · exact Checkpoint.Stock6971Ranks.rank217 31947
    · exact Checkpoint.Stock6971Ranks.rank336 68638
    · exact Checkpoint.Stock6971Ranks.rank294 118544
    · exact Checkpoint.Stock6971Ranks.rank305 174005
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover3166⟩
    · exact ⟨_, cover3167⟩
    · exact ⟨_, cover3168⟩
    · exact ⟨_, cover3169⟩
    · exact ⟨_, cover3170⟩
    · exact ⟨_, cover3172⟩
    · exact ⟨_, cover3171⟩
    · exact ⟨_, cover3174⟩
    · exact ⟨_, cover3173⟩
    · exact ⟨_, cover3175⟩

def price : EarlyPrice := ⟨7, 15, 9, 85/100, 70/100, ![1017187988700, 431778917905, 10230045000, 4092026750], 579624419717271⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle20

namespace Lower6960.Stock6971Transfer.Saved20
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle20.price Lower6960.Stock6971RescueData.Middle20.price :=
  ⟨342, 3665, 52, 496, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle20.plan Lower6960.Stock6971RescueData.Middle20.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 7 9 15 :=
  ⟨Lower6960.Stock6971MainCases.Middle20.plan, Lower6960.Stock6971MainCases.Middle20.price, Lower6960.Stock6971MainCases.Middle20.valid, Lower6960.Stock6971MainCases.Middle20.priced, Lower6960.Stock6971MainCases.Middle20.sources,
   Lower6960.Stock6971RescueData.Middle20.plan, Lower6960.Stock6971RescueData.Middle20.price, Lower6960.Stock6971RescueData.Middle20.sources, Lower6960.Stock6971RescueData.Middle20.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved20


namespace Lower6960.Stock6971MainCases.Middle21
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 13, 15, 21, 21, 30, 40, 40, 65, 75, 75, 75, 75] i
  bank i := ![bank3 1102, bank10 1206, bank19 1276, bank24 1404, bank33 1472, bank42 1693, bank55 1948, bank72 2320, bank65 2772, bank123 3043, bank89 3630, bank168 3916, bank124 10359, bank147 5174, bank199 7608, bank211 8704, bank187 16602, bank172 23613, bank171 27879] i
  head := src3220
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![15815, 124768, 573786, 1978936],
    ![24861/2, 91197, 831651/2, 1454436],
    ![6218, 398878/9, 831651/2, 1415722],
    ![29433/8, 214757/8, 1944860/9, 692328],
    ![65616/25, 463264/25, 158976, 541696],
    ![73478/49, 527462/49, 2376554/25, 2866249/9],
    ![45497/50, 314253/50, 72563, 237169],
    ![45497/50, 314253/50, 1714331/25, 215296],
    ![13307/16, 314253/50, 7386568/121, 213444],
    ![84176/121, 543193/121, 2363982/49, 964631/7],
    ![66774/121, 543193/121, 745965/16, 964631/7],
    ![66774/121, 543193/121, 745965/16, 126736],
    ![20667/50, 543193/121, 745965/16, 126736],
    ![20667/50, 101018/25, 1914380/49, 91848848/729],
    ![20667/50, 538900/147, 1490217/44, 57881664/529],
    ![20667/50, 19180504/5329, 86397038/2601, 67599616/625],
    ![1960504/5329, 19180504/5329, 86397038/2601, 67599616/625],
    ![1872696/5329, 19180504/5329, 86397038/2601, 67599616/625],
    ![1826342/5329, 19180504/5329, 86397038/2601, 67599616/625]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 5, 5, 0, 0, 8, 8, 0, 0, 7, 0, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 13, 14, 0, 3, 22, 22, 0, 3, 25, 26, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 7 16 899443 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4438, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3220⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_2_19_1276
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_33_1472
    · exact Checkpoint.MidJoinStockFreeRows.free_6_42_1693
    · exact Checkpoint.MidJoinStockFreeRows.free_9_55_1948
    · exact Checkpoint.MidJoinStockFreeRows.free_13_72_2320
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_21_123_3043
    · exact Checkpoint.MidJoinStockFreeRows.free_21_89_3630
    · exact Checkpoint.MidJoinStockFreeRows.free_30_168_3916
    · exact Checkpoint.MidJoinStockFreeRows.free_40_124_10359
    · exact Checkpoint.MidJoinStockFreeRows.free_40_147_5174
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_75_211_8704
    · exact Checkpoint.MidJoinStockFreeRows.free_75_187_16602
    · exact Checkpoint.MidJoinStockFreeRows.free_75_172_23613
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [242840926, 308003674, 307513234, 308609987, 308814805, 308803959, 147057977, 147136234, 147113516, 71548375, 102929134, 62660865, 55000000, 65451858, 93577248, 93965627, 98114393, 100000000, 223636516], [1509372, 1151143, 1153656, 1148037, 1146987, 1147043, 2619808, 2618505, 2618883, 5611650, 3836908, 6433925, 7355627, 6147413, 4241442, 4221827, 4040427, 3960723, 1667509],
  ![118710735423120, 1619172923384, 201272864400, 6267553200], 131236312842967765⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 7, 7, 7, 15, 11, 17, 20, 17, 12, 12, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle21

namespace Lower6960.Stock6971RescueData.Middle21
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,7,1,25⟩
  bank i := ![bank101 3154, bank100 3473, bank100 3755, bank134 4298, bank143 5427, bank193 7913, bank224 15403, bank239 35878, bank307 46448, bank294 104380, bank350 76395] i
  reserve i := ![0, 1, 2, 4, 8, 16, 40, 85, 145, 190, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 899443
  seedFloor := 16

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank101 3154
    · exact Checkpoint.Stock6971Ranks.rank100 3473
    · exact Checkpoint.Stock6971Ranks.rank100 3755
    · exact Checkpoint.Stock6971Ranks.rank134 4298
    · exact Checkpoint.Stock6971Ranks.rank143 5427
    · exact Checkpoint.Stock6971Ranks.rank193 7913
    · exact Checkpoint.Stock6971Ranks.rank224 15403
    · exact Checkpoint.Stock6971Ranks.rank239 35878
    · exact Checkpoint.Stock6971Ranks.rank307 46448
    · exact Checkpoint.Stock6971Ranks.rank294 104380
    · exact Checkpoint.Stock6971Ranks.rank350 76395
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover3176⟩
    · exact ⟨_, cover3177⟩
    · exact ⟨_, cover3178⟩
    · exact ⟨_, cover3179⟩
    · exact ⟨_, cover3180⟩
    · exact ⟨_, cover3181⟩
    · exact ⟨_, cover3182⟩
    · exact ⟨_, cover3183⟩
    · exact ⟨_, cover3184⟩
    · exact ⟨_, cover3185⟩
    · exact ⟨_, cover3186⟩

def price : EarlyPrice := ⟨7, 25, 10, 75/100, 70/100, ![1016963588860, 277694595927, 21181058078, 5083466374], 619649185461582⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle21

namespace Lower6960.Stock6971Transfer.Saved21
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle21.price Lower6960.Stock6971RescueData.Middle21.price :=
  ⟨342, 3599, 55, 531, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle21.plan Lower6960.Stock6971RescueData.Middle21.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 7 16 25 :=
  ⟨Lower6960.Stock6971MainCases.Middle21.plan, Lower6960.Stock6971MainCases.Middle21.price, Lower6960.Stock6971MainCases.Middle21.valid, Lower6960.Stock6971MainCases.Middle21.priced, Lower6960.Stock6971MainCases.Middle21.sources,
   Lower6960.Stock6971RescueData.Middle21.plan, Lower6960.Stock6971RescueData.Middle21.price, Lower6960.Stock6971RescueData.Middle21.sources, Lower6960.Stock6971RescueData.Middle21.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved21


namespace Lower6960.Stock6971MainCases.Middle22
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 19
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 13, 15, 21, 18, 21, 25, 30, 40, 40, 65, 75, 75] i
  bank i := ![bank3 1102, bank11 1192, bank19 1276, bank24 1404, bank33 1472, bank37 1587, bank45 1806, bank61 2044, bank72 2320, bank65 2772, bank89 3630, bank103 2789, bank123 3043, bank140 3403, bank168 3916, bank122 10626, bank159 5020, bank199 7608, bank172 23613, bank171 27879] i
  head := src3221
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  historyValues := [![15751, 123092, 562300, 1933342],
    ![12581, 88659, 399511, 1420864],
    ![6218, 385348/9, 399511, 1310452],
    ![29433/8, 103831/4, 1880840/9, 640848],
    ![65616/25, 447424/25, 158976, 541696],
    ![17323/9, 79883/6, 134855, 1629849/4],
    ![38747/32, 67647/8, 2437664/25, 7419048/25],
    ![96292/121, 639148/121, 58612, 1199536/7],
    ![96292/121, 639148/121, 58612, 1199536/7],
    ![96292/121, 639148/121, 58612, 1199536/7],
    ![66774/121, 544708/121, 2245374/49, 1464100/9],
    ![66774/121, 544708/121, 2245374/49, 7778521/49],
    ![66774/121, 523393/121, 2245374/49, 6250322/49],
    ![66774/121, 523393/121, 2245374/49, 6250322/49],
    ![66774/121, 523393/121, 2245374/49, 3016299/25],
    ![41249/100, 523393/121, 2245374/49, 3016299/25],
    ![41249/100, 15723/4, 28335152/729, 82488640/729],
    ![41249/100, 173400/49, 17331024/529, 187521984/1849],
    ![1872696/5329, 173400/49, 17331024/529, 187521984/1849],
    ![1826342/5329, 173400/49, 17331024/529, 187521984/1849]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 6, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 11, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 22, 23, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 7 26 899443 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4108, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3221⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_11_1192
    · exact Checkpoint.MidJoinStockFreeRows.free_2_19_1276
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_33_1472
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_7_45_1806
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_13_72_2320
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_21_89_3630
    · exact Checkpoint.MidJoinStockFreeRows.free_18_103_2789
    · exact Checkpoint.MidJoinStockFreeRows.free_21_123_3043
    · exact Checkpoint.MidJoinStockFreeRows.free_25_140_3403
    · exact Checkpoint.MidJoinStockFreeRows.free_30_168_3916
    · exact Checkpoint.MidJoinStockFreeRows.free_40_122_10626
    · exact Checkpoint.MidJoinStockFreeRows.free_40_159_5020
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_75_172_23613
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [234397492, 296797354, 296738057, 297292253, 297416183, 297094483, 296447619, 107111453, 96432914, 89438481, 88432020, 88287915, 103734583, 103691750, 64285048, 67236324, 94030305, 109182758, 136276803, 223028361], [1578899, 1208560, 1208864, 1206025, 1205390, 1207038, 1210352, 3683939, 4111504, 4450468, 4501298, 4508576, 3802862, 3804673, 6267193, 5984164, 4218560, 3611925, 2855948, 1672517],
  ![118387914586020, 1619833027284, 200725524900, 4301004420], 125914035690626957⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 10, 11, 12, 12, 12, 11, 11, 17, 16, 12, 10, 8, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle22

namespace Lower6960.Stock6971RescueData.Middle22
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,7,1,40⟩
  bank i := ![bank60 2653, bank78 2891, bank101 3339, bank134 4125, bank156 5942, bank218 10864, bank260 32048, bank259 56773, bank320 50693, bank305 124298, bank294 85010] i
  reserve i := ![0, 1, 3, 6, 13, 32, 110, 145, 190, 245, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 7
  slopeFloor := 1
  physicalFloor := 899443
  seedFloor := 26

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank60 2653
    · exact Checkpoint.Stock6971Ranks.rank78 2891
    · exact Checkpoint.Stock6971Ranks.rank101 3339
    · exact Checkpoint.Stock6971Ranks.rank134 4125
    · exact Checkpoint.Stock6971Ranks.rank156 5942
    · exact Checkpoint.Stock6971Ranks.rank218 10864
    · exact Checkpoint.Stock6971Ranks.rank260 32048
    · exact Checkpoint.Stock6971Ranks.rank259 56773
    · exact Checkpoint.Stock6971Ranks.rank320 50693
    · exact Checkpoint.Stock6971Ranks.rank305 124298
    · exact Checkpoint.Stock6971Ranks.rank294 85010
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover3187⟩
    · exact ⟨_, cover3188⟩
    · exact ⟨_, cover3189⟩
    · exact ⟨_, cover3190⟩
    · exact ⟨_, cover3191⟩
    · exact ⟨_, cover3192⟩
    · exact ⟨_, cover3193⟩
    · exact ⟨_, cover3194⟩
    · exact ⟨_, cover3196⟩
    · exact ⟨_, cover3197⟩
    · exact ⟨_, cover3195⟩

def price : EarlyPrice := ⟨7, 40, 10, 70/100, 70/100, ![1937635780336, 357053710018, 23570011584, 3535511112], 748445410910938⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle22

namespace Lower6960.Stock6971Transfer.Saved22
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle22.price Lower6960.Stock6971RescueData.Middle22.price :=
  ⟨342, 3538, 52, 576, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle22.plan Lower6960.Stock6971RescueData.Middle22.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 7 26 40 :=
  ⟨Lower6960.Stock6971MainCases.Middle22.plan, Lower6960.Stock6971MainCases.Middle22.price, Lower6960.Stock6971MainCases.Middle22.valid, Lower6960.Stock6971MainCases.Middle22.priced, Lower6960.Stock6971MainCases.Middle22.sources,
   Lower6960.Stock6971RescueData.Middle22.plan, Lower6960.Stock6971RescueData.Middle22.price, Lower6960.Stock6971RescueData.Middle22.sources, Lower6960.Stock6971RescueData.Middle22.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved22


namespace Lower6960.Stock6971MainCases.Middle23
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 11
  reserve i := ![0, 1, 2, 3, 5, 8, 12, 21, 30, 65, 65, 75] i
  bank i := ![bank3 1102, bank10 1206, bank19 1276, bank24 1404, bank37 1587, bank50 1914, bank63 2304, bank108 3149, bank139 4010, bank167 13649, bank199 7608, bank171 27879] i
  head := src3214
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8]
  historyValues := [![16039, 124355, 572513, 1976185],
    ![24861/2, 89298, 1628487/4, 1454436],
    ![6218, 390227/9, 1628487/4, 1348413],
    ![29433/8, 420441/16, 634642/3, 659412],
    ![17323/9, 161789/12, 2184693/16, 6708249/16],
    ![81680/81, 193000/27, 217537/3, 915849/4],
    ![81680/81, 193000/27, 217537/3, 915849/4],
    ![76938/121, 524264/121, 4472669/98, 13310823/98],
    ![76938/121, 640967/150, 5052600/121, 5085081/40],
    ![55840/147, 640967/150, 5052600/121, 5085081/40],
    ![55840/147, 1580830/441, 32063787/968, 192954096/1849],
    ![1826342/5329, 1580830/441, 32063787/968, 192954096/1849]]

theorem valid : plan.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · intro i; fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 8, 8, 0, 1, 10, 11, 3, 0, 0, 0, 0, 3, 22, 23, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 6 26 770951 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4227, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover3214⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_3_1102
    · exact Checkpoint.MidJoinStockFreeRows.free_1_10_1206
    · exact Checkpoint.MidJoinStockFreeRows.free_2_19_1276
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_37_1587
    · exact Checkpoint.MidJoinStockFreeRows.free_8_50_1914
    · exact Checkpoint.MidJoinStockFreeRows.free_12_63_2304
    · exact Checkpoint.MidJoinStockFreeRows.free_21_108_3149
    · exact Checkpoint.MidJoinStockFreeRows.free_30_139_4010
    · exact Checkpoint.MidJoinStockFreeRows.free_65_167_13649
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_75_171_27879
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [239985773, 305437027, 305531502, 305284595, 306197049, 147285048, 147271224, 111053365, 74153110, 90096752, 99178429, 223504706], [1532883, 1164294, 1163810, 1165075, 1160400, 2616027, 2616257, 3546888, 5404315, 4417222, 3995451, 1668594],
  ![118640768038920, 1619315999044, 201154235400, 5509931880], 128944864080400366⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 7, 7, 10, 15, 12, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle23

namespace Lower6960.Stock6971RescueData.Middle23
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,6,1,40⟩
  bank i := ![bank78 2987, bank101 3195, bank133 4267, bank142 5315, bank193 7625, bank218 12883, bank240 17437, bank231 30737, bank263 27218, bank349 74442, bank318 109110] i
  reserve i := ![0, 1, 4, 8, 16, 32, 50, 65, 85, 245, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 6
  slopeFloor := 1
  physicalFloor := 770951
  seedFloor := 26

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank78 2987
    · exact Checkpoint.Stock6971Ranks.rank101 3195
    · exact Checkpoint.Stock6971Ranks.rank133 4267
    · exact Checkpoint.Stock6971Ranks.rank142 5315
    · exact Checkpoint.Stock6971Ranks.rank193 7625
    · exact Checkpoint.Stock6971Ranks.rank218 12883
    · exact Checkpoint.Stock6971Ranks.rank240 17437
    · exact Checkpoint.Stock6971Ranks.rank231 30737
    · exact Checkpoint.Stock6971Ranks.rank263 27218
    · exact Checkpoint.Stock6971Ranks.rank349 74442
    · exact Checkpoint.Stock6971Ranks.rank318 109110
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover3105⟩
    · exact ⟨_, cover3106⟩
    · exact ⟨_, cover3107⟩
    · exact ⟨_, cover3108⟩
    · exact ⟨_, cover3109⟩
    · exact ⟨_, cover3110⟩
    · exact ⟨_, cover3111⟩
    · exact ⟨_, cover3112⟩
    · exact ⟨_, cover3113⟩
    · exact ⟨_, cover3115⟩
    · exact ⟨_, cover3114⟩

def price : EarlyPrice := ⟨6, 40, 10, 70/100, 60/100, ![1700875637520, 293328154956, 33016722576, 4127105148], 811181587160723⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle23

namespace Lower6960.Stock6971Transfer.Saved23
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle23.price Lower6960.Stock6971RescueData.Middle23.price :=
  ⟨342, 3584, 57, 647, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle23.plan Lower6960.Stock6971RescueData.Middle23.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v0, speedOrdWeight_v0]
    decide +kernel

def data : Case 6 26 40 :=
  ⟨Lower6960.Stock6971MainCases.Middle23.plan, Lower6960.Stock6971MainCases.Middle23.price, Lower6960.Stock6971MainCases.Middle23.valid, Lower6960.Stock6971MainCases.Middle23.priced, Lower6960.Stock6971MainCases.Middle23.sources,
   Lower6960.Stock6971RescueData.Middle23.plan, Lower6960.Stock6971RescueData.Middle23.price, Lower6960.Stock6971RescueData.Middle23.sources, Lower6960.Stock6971RescueData.Middle23.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved23

end PackedOriginalSource
