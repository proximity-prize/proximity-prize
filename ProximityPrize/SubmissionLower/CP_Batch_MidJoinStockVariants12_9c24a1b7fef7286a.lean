import ProximityPrize.SubmissionLower.CP_MidJoinStockFast
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockFreeRows0_b4ef5cc009453c8a
import ProximityPrize.SubmissionLower.CP_Batch_MidJoinStockPhysical32_a582b04017a8037b
set_option Elab.async false
theorem speedCardI_v12 : Fintype.card K1.I = 2^18 := Fintype.card_fin _
theorem speedSeedWeight_v12 (d U : ℕ) : Checkpoint.MidJoinStockWords.Rates.seedWeight d U =
    ⌈Research6969.MarkedAdaptive.price (2^18) d 179720 * (U:ℚ)⌉₊ + 4 := by
  unfold Checkpoint.MidJoinStockWords.Rates.seedWeight; rw [speedCardI_v12]
theorem speedOrdWeight_v12 (d r : ℕ) : Checkpoint.MidJoinStockWords.Rates.ordWeight d r =
    ⌈Research6969.MarkedAdaptive.price (2^18) d 179720 * (r:ℚ) + ((2^18-d:ℕ):ℚ)/(179720-d:ℕ)⌉₊ + 4 := by
  unfold Checkpoint.MidJoinStockWords.Rates.ordWeight; rw [speedCardI_v12]

/- Transported from Checkpoint.MidJoinStockVariants12. -/
section PackedOriginalSource

















































set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Lower6960.Stock6971MainCases.Middle96
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 20, 23, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank35 1600, bank44 1848, bank53 2196, bank42 2862, bank61 2044, bank69 3442, bank72 2320, bank95 2576, bank112 2964, bank138 3222, bank144 3940, bank126 11206, bank165 5082, bank214 8650, bank183 20877, bank174 26788, bank169 29097] i
  head := src2781
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15734, 122868, 565077, 1946412],
    ![25417/2, 354475/4, 402409, 1399489],
    ![54680/9, 128650/3, 402409, 5367775/4],
    ![29433/8, 416915/16, 1888018/9, 646620],
    ![5710/3, 26625/2, 1085985/8, 414500],
    ![18775/16, 542135/64, 2450471/25, 1531992/5],
    ![86808/121, 638600/121, 410356/7, 4822416/25],
    ![73478/121, 638600/121, 410356/7, 4822416/25],
    ![73478/121, 638600/121, 410356/7, 1210340/7],
    ![73478/121, 1850060/361, 2478240/49, 1210340/7],
    ![73478/121, 1850060/361, 2478240/49, 1210340/7],
    ![73478/121, 1850060/361, 2478240/49, 1210340/7],
    ![73478/121, 277790/63, 187473/4, 549081/4],
    ![73478/121, 277790/63, 187473/4, 549081/4],
    ![73478/121, 85827/20, 5240200/121, 489939/4],
    ![1355575/3362, 85827/20, 5240200/121, 489939/4],
    ![1355575/3362, 6473320/1681, 1813971/49, 2869636/25],
    ![1355575/3362, 4720485/1369, 84957355/2601, 1003919/10],
    ![954471/2738, 4720485/1369, 84957355/2601, 1003919/10],
    ![462882/1369, 4720485/1369, 84957355/2601, 1003919/10],
    ![459151/1369, 4720485/1369, 84957355/2601, 1003919/10]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 10, 11, 1, 0, 0, 0, 0, 1, 14, 14, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 39 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4145, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2781⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_35_1600
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_53_2196
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_18_69_3442
    · exact Checkpoint.MidJoinStockFreeRows.free_13_72_2320
    · exact Checkpoint.MidJoinStockFreeRows.free_16_95_2576
    · exact Checkpoint.MidJoinStockFreeRows.free_20_112_2964
    · exact Checkpoint.MidJoinStockFreeRows.free_23_138_3222
    · exact Checkpoint.MidJoinStockFreeRows.free_30_144_3940
    · exact Checkpoint.MidJoinStockFreeRows.free_41_126_11206
    · exact Checkpoint.MidJoinStockFreeRows.free_41_165_5082
    · exact Checkpoint.MidJoinStockFreeRows.free_76_214_8650
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [235247056, 302213394, 301778032, 301687162, 303032913, 303021817, 302850678, 303316099, 164106333, 163824266, 164154650, 163965209, 82853478, 82815457, 64618140, 78338597, 92139058, 92139228, 117636314, 100000000, 218753186], [1571903, 1180811, 1183041, 1183507, 1176612, 1176669, 1177545, 1175161, 2335922, 2340619, 2335118, 2338272, 4819928, 4822189, 6232999, 5108462, 4314077, 4314068, 3334691, 3960723, 1707720],
  ![116118566192520, 1624471846744, 196877867400, 5131451360], 125398963028638106⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 13, 17, 14, 12, 12, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle96

namespace Lower6960.Stock6971RescueData.Middle96
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,39⟩
  bank i := ![bank142 3162, bank157 3599, bank156 3784, bank156 3948, bank193 4536, bank193 4847, bank205 5893, bank233 10451, bank250 14755, bank310 28414, bank365 59758] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 25, 40, 85, 190] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 39

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank142 3162
    · exact Checkpoint.Stock6971Ranks.rank157 3599
    · exact Checkpoint.Stock6971Ranks.rank156 3784
    · exact Checkpoint.Stock6971Ranks.rank156 3948
    · exact Checkpoint.Stock6971Ranks.rank193 4536
    · exact Checkpoint.Stock6971Ranks.rank193 4847
    · exact Checkpoint.Stock6971Ranks.rank205 5893
    · exact Checkpoint.Stock6971Ranks.rank233 10451
    · exact Checkpoint.Stock6971Ranks.rank250 14755
    · exact Checkpoint.Stock6971Ranks.rank310 28414
    · exact Checkpoint.Stock6971Ranks.rank365 59758
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2273⟩
    · exact ⟨_, cover2274⟩
    · exact ⟨_, cover2275⟩
    · exact ⟨_, cover2276⟩
    · exact ⟨_, cover2277⟩
    · exact ⟨_, cover2278⟩
    · exact ⟨_, cover2279⟩
    · exact ⟨_, cover2280⟩
    · exact ⟨_, cover2281⟩
    · exact ⟨_, cover2282⟩
    · exact ⟨_, cover2283⟩

def price : EarlyPrice := ⟨2, 39, 10, 65/100, 70/100, ![908256822328, 160520079598, 38726837968, 993014204], 693797331769603⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle96

namespace Lower6960.Stock6971Transfer.Saved96
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle96.price Lower6960.Stock6971RescueData.Middle96.price :=
  ⟨335, 3448, 73, 833, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle96.plan Lower6960.Stock6971RescueData.Middle96.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v12, speedOrdWeight_v12]
    decide +kernel

def data : Case 2 39 39 :=
  ⟨Lower6960.Stock6971MainCases.Middle96.plan, Lower6960.Stock6971MainCases.Middle96.price, Lower6960.Stock6971MainCases.Middle96.valid, Lower6960.Stock6971MainCases.Middle96.priced, Lower6960.Stock6971MainCases.Middle96.sources,
   Lower6960.Stock6971RescueData.Middle96.plan, Lower6960.Stock6971RescueData.Middle96.price, Lower6960.Stock6971RescueData.Middle96.sources, Lower6960.Stock6971RescueData.Middle96.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved96


namespace Lower6960.Stock6971MainCases.Middle97
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 10, 10, 18, 13, 16, 20, 23, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank6 1073, bank13 1183, bank18 1295, bank24 1404, bank35 1600, bank44 1848, bank53 2196, bank42 2862, bank61 2044, bank69 3442, bank72 2320, bank95 2576, bank112 2964, bank138 3222, bank144 3940, bank131 10228, bank164 5088, bank214 8650, bank186 19684, bank174 26788, bank169 29097] i
  head := src2782
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![15734, 122692, 564285, 1940824],
    ![25417/2, 352847/4, 400561, 1399489],
    ![54680/9, 384190/9, 400561, 5310795/4],
    ![29433/8, 415023/16, 626494/3, 639756],
    ![5710/3, 238525/18, 1081013/8, 410100],
    ![18775/16, 539715/64, 2439603/25, 7578648/25],
    ![86808/121, 635784/121, 2859996/49, 4822416/25],
    ![73478/121, 635784/121, 2859996/49, 4822416/25],
    ![73478/121, 635784/121, 2859996/49, 1197492/7],
    ![73478/121, 1842844/361, 2478240/49, 1197492/7],
    ![73478/121, 1842844/361, 2478240/49, 1197492/7],
    ![73478/121, 1842844/361, 2478240/49, 1197492/7],
    ![73478/121, 214954/49, 187473/4, 549081/4],
    ![73478/121, 214954/49, 187473/4, 549081/4],
    ![73478/121, 1280849/300, 3461307/80, 2423691/20],
    ![688141/1681, 1280849/300, 3461307/80, 2423691/20],
    ![688141/1681, 156804/41, 1806285/49, 9273728/81],
    ![688141/1681, 4697693/1369, 84551719/2601, 4966311/50],
    ![481425/1369, 4697693/1369, 84551719/2601, 4966311/50],
    ![462882/1369, 4697693/1369, 84551719/2601, 4966311/50],
    ![459151/1369, 4697693/1369, 84551719/2601, 4966311/50]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 1, 11, 11, 1, 0, 0, 0, 0, 1, 14, 15, 0, 3, 26, 27, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 40 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 4101, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2782⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_6_1073
    · exact Checkpoint.MidJoinStockFreeRows.free_1_13_1183
    · exact Checkpoint.MidJoinStockFreeRows.free_2_18_1295
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_35_1600
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_53_2196
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_18_69_3442
    · exact Checkpoint.MidJoinStockFreeRows.free_13_72_2320
    · exact Checkpoint.MidJoinStockFreeRows.free_16_95_2576
    · exact Checkpoint.MidJoinStockFreeRows.free_20_112_2964
    · exact Checkpoint.MidJoinStockFreeRows.free_23_138_3222
    · exact Checkpoint.MidJoinStockFreeRows.free_30_144_3940
    · exact Checkpoint.MidJoinStockFreeRows.free_41_131_10228
    · exact Checkpoint.MidJoinStockFreeRows.free_41_164_5088
    · exact Checkpoint.MidJoinStockFreeRows.free_76_214_8650
    · exact Checkpoint.MidJoinStockFreeRows.free_76_186_19684
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 100/100, [234314168, 300489820, 300942965, 300261180, 300261602, 299745169, 299600734, 303654353, 163068495, 163004800, 162716422, 163030870, 82910620, 82917016, 70700813, 70711883, 91245417, 91205570, 117258513, 100000000, 218558154], [1579585, 1189642, 1187320, 1190813, 1190811, 1193457, 1194197, 1173428, 2353204, 2354265, 2359067, 2353831, 4816530, 4816149, 5679116, 5678235, 4359209, 4361222, 3345269, 3960723, 1709326],
  ![116015039306280, 1624683327756, 196702338600, 5187528920], 124702644178373620⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [5, 4, 4, 4, 4, 4, 4, 4, 7, 7, 7, 7, 13, 13, 15, 15, 12, 12, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle97

namespace Lower6960.Stock6971RescueData.Middle97
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,40⟩
  bank i := ![bank142 3098, bank142 3249, bank155 3801, bank157 3810, bank156 4030, bank193 4737, bank205 5750, bank228 8655, bank267 17855, bank325 33870, bank375 72807] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 20, 50, 110, 245] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 40

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank142 3098
    · exact Checkpoint.Stock6971Ranks.rank142 3249
    · exact Checkpoint.Stock6971Ranks.rank155 3801
    · exact Checkpoint.Stock6971Ranks.rank157 3810
    · exact Checkpoint.Stock6971Ranks.rank156 4030
    · exact Checkpoint.Stock6971Ranks.rank193 4737
    · exact Checkpoint.Stock6971Ranks.rank205 5750
    · exact Checkpoint.Stock6971Ranks.rank228 8655
    · exact Checkpoint.Stock6971Ranks.rank267 17855
    · exact Checkpoint.Stock6971Ranks.rank325 33870
    · exact Checkpoint.Stock6971Ranks.rank375 72807
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2284⟩
    · exact ⟨_, cover2285⟩
    · exact ⟨_, cover2286⟩
    · exact ⟨_, cover2287⟩
    · exact ⟨_, cover2288⟩
    · exact ⟨_, cover2289⟩
    · exact ⟨_, cover2290⟩
    · exact ⟨_, cover2291⟩
    · exact ⟨_, cover2292⟩
    · exact ⟨_, cover2293⟩
    · exact ⟨_, cover2294⟩

def price : EarlyPrice := ⟨2, 40, 10, 65/100, 70/100, ![1134961530024, 197947701357, 47857100240, 1196449610], 769018366091585⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle97

namespace Lower6960.Stock6971Transfer.Saved97
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle97.price Lower6960.Stock6971RescueData.Middle97.price :=
  ⟨335, 3431, 69, 795, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle97.plan Lower6960.Stock6971RescueData.Middle97.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v12, speedOrdWeight_v12]
    decide +kernel

def data : Case 2 40 40 :=
  ⟨Lower6960.Stock6971MainCases.Middle97.plan, Lower6960.Stock6971MainCases.Middle97.price, Lower6960.Stock6971MainCases.Middle97.valid, Lower6960.Stock6971MainCases.Middle97.priced, Lower6960.Stock6971MainCases.Middle97.sources,
   Lower6960.Stock6971RescueData.Middle97.plan, Lower6960.Stock6971RescueData.Middle97.price, Lower6960.Stock6971RescueData.Middle97.sources, Lower6960.Stock6971RescueData.Middle97.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved97


namespace Lower6960.Stock6971MainCases.Middle98
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 20, 14, 21, 20, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank1 1128, bank8 1238, bank14 1349, bank21 1459, bank30 1706, bank41 2155, bank42 2862, bank48 1930, bank58 2054, bank73 3927, bank82 2422, bank74 4330, bank111 2977, bank140 3403, bank145 5985, bank119 12995, bank198 7884, bank208 9103, bank181 21723, bank174 26788, bank169 29097] i
  head := src2744
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![13905, 129998, 603681, 2486593],
    ![23965/2, 222165/2, 502873, 2068079],
    ![17372/3, 53694, 464056, 1819801],
    ![7059/2, 65249/2, 2375882/9, 9749038/9],
    ![15956/9, 100679/6, 1356785/8, 2849873/4],
    ![24292/27, 720496/81, 1637011/18, 7199855/18],
    ![73478/121, 847368/121, 3819826/49, 19123884/49],
    ![73478/121, 847368/121, 3819826/49, 3224065/9],
    ![73478/121, 816920/121, 3670472/49, 1054729/4],
    ![77324/147, 2515078/441, 2762015/49, 1054729/4],
    ![77324/147, 2515078/441, 2762015/49, 1054729/4],
    ![61324/121, 2515078/441, 11670292/225, 1054729/4],
    ![61324/121, 356512/63, 11670292/225, 8862529/49],
    ![61324/121, 356512/63, 11670292/225, 8862529/49],
    ![1640767/3362, 16242199/3362, 36389440/841, 8862529/49],
    ![1330489/3362, 16242199/3362, 36389440/841, 8862529/49],
    ![1330489/3362, 5914648/1323, 1890408/49, 79021332/529],
    ![1330489/3362, 11824323/2738, 106677858/2809, 212891861/1458],
    ![474397/1369, 11824323/2738, 106677858/2809, 212891861/1458],
    ![462882/1369, 11824323/2738, 106677858/2809, 212891861/1458],
    ![459151/1369, 11824323/2738, 106677858/2809, 212891861/1458]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 3, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1, 1, 13, 0, 1, 0, 0, 0, 0, 3, 20, 20, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 2 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 6682, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2744⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_1_1128
    · exact Checkpoint.MidJoinStockFreeRows.free_1_8_1238
    · exact Checkpoint.MidJoinStockFreeRows.free_2_14_1349
    · exact Checkpoint.MidJoinStockFreeRows.free_3_21_1459
    · exact Checkpoint.MidJoinStockFreeRows.free_5_30_1706
    · exact Checkpoint.MidJoinStockFreeRows.free_8_41_2155
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_8_48_1930
    · exact Checkpoint.MidJoinStockFreeRows.free_10_58_2054
    · exact Checkpoint.MidJoinStockFreeRows.free_20_73_3927
    · exact Checkpoint.MidJoinStockFreeRows.free_14_82_2422
    · exact Checkpoint.MidJoinStockFreeRows.free_21_74_4330
    · exact Checkpoint.MidJoinStockFreeRows.free_20_111_2977
    · exact Checkpoint.MidJoinStockFreeRows.free_25_140_3403
    · exact Checkpoint.MidJoinStockFreeRows.free_41_145_5985
    · exact Checkpoint.MidJoinStockFreeRows.free_41_119_12995
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_76_208_9103
    · exact Checkpoint.MidJoinStockFreeRows.free_76_181_21723
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [273797776, 361774598, 361252498, 362222808, 361525171, 362313791, 362219968, 360452931, 159996443, 160297803, 160575178, 160052944, 70418531, 83022269, 73845132, 77450754, 112601354, 112501521, 131501682, 100000000, 226394258], [1326402, 956458, 957892, 955228, 957143, 954978, 955236, 960086, 2404359, 2399341, 2394722, 2403419, 5701585, 4809890, 5428830, 5169873, 3493069, 3496540, 2960802, 3960723, 1644801],
  ![120174600031560, 1616180795752, 203754832200, 5270909160], 155965010342387421⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 15, 13, 15, 14, 10, 10, 8, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle98

namespace Lower6960.Stock6971RescueData.Middle98
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,2⟩
  bank i := ![bank244 80507, bank244 84897, bank244 89793, bank245 95498, bank245 101769, bank251 116384, bank270 133992, bank302 154190, bank303 168969, bank314 196413, bank331 230893] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 10, 13, 16, 20] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 2

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank244 80507
    · exact Checkpoint.Stock6971Ranks.rank244 84897
    · exact Checkpoint.Stock6971Ranks.rank244 89793
    · exact Checkpoint.Stock6971Ranks.rank245 95498
    · exact Checkpoint.Stock6971Ranks.rank245 101769
    · exact Checkpoint.Stock6971Ranks.rank251 116384
    · exact Checkpoint.Stock6971Ranks.rank270 133992
    · exact Checkpoint.Stock6971Ranks.rank302 154190
    · exact Checkpoint.Stock6971Ranks.rank303 168969
    · exact Checkpoint.Stock6971Ranks.rank314 196413
    · exact Checkpoint.Stock6971Ranks.rank331 230893
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1873⟩
    · exact ⟨_, cover1874⟩
    · exact ⟨_, cover1875⟩
    · exact ⟨_, cover1876⟩
    · exact ⟨_, cover1877⟩
    · exact ⟨_, cover1878⟩
    · exact ⟨_, cover1879⟩
    · exact ⟨_, cover1880⟩
    · exact ⟨_, cover1881⟩
    · exact ⟨_, cover1882⟩
    · exact ⟨_, cover1883⟩

def price : EarlyPrice := ⟨2, 2, 10, 100/100, 80/100, ![179966316348, 94097396411, 1107578556, 553796383], 8983116045556679⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle98

namespace Lower6960.Stock6971Transfer.Saved98
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle98.price Lower6960.Stock6971RescueData.Middle98.price :=
  ⟨335, 4318, 386, 11130, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle98.plan Lower6960.Stock6971RescueData.Middle98.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v12, speedOrdWeight_v12]
    decide +kernel

def data : Case 2 2 2 :=
  ⟨Lower6960.Stock6971MainCases.Middle98.plan, Lower6960.Stock6971MainCases.Middle98.price, Lower6960.Stock6971MainCases.Middle98.valid, Lower6960.Stock6971MainCases.Middle98.priced, Lower6960.Stock6971MainCases.Middle98.sources,
   Lower6960.Stock6971RescueData.Middle98.plan, Lower6960.Stock6971RescueData.Middle98.price, Lower6960.Stock6971RescueData.Middle98.sources, Lower6960.Stock6971RescueData.Middle98.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved98


namespace Lower6960.Stock6971MainCases.Middle99
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 20, 14, 21, 20, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank1 1128, bank8 1238, bank14 1349, bank21 1459, bank31 1686, bank41 2155, bank42 2862, bank48 1930, bank58 2054, bank73 3927, bank82 2422, bank74 4330, bank111 2977, bank140 3403, bank145 5985, bank119 12995, bank199 7608, bank209 9062, bank181 21723, bank174 26788, bank169 29097] i
  head := src2745
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![13920, 129662, 602773, 2472406],
    ![23965/2, 110330, 499476, 2041462],
    ![17372/3, 479978/9, 464056, 1819801],
    ![7059/2, 259233/8, 262200, 9623564/9],
    ![32167/18, 149158/9, 337493/2, 1390107/2],
    ![24292/27, 238646/27, 271108/3, 3553595/9],
    ![73478/121, 842724/121, 3799100/49, 18877752/49],
    ![73478/121, 842724/121, 3799100/49, 3182570/9],
    ![73478/121, 810900/121, 74360, 1054729/4],
    ![77324/147, 2500802/441, 2745976/49, 1054729/4],
    ![77324/147, 2500802/441, 2745976/49, 1054729/4],
    ![61324/121, 2500802/441, 3868712/75, 1054729/4],
    ![61324/121, 2476492/441, 3868712/75, 8862529/49],
    ![61324/121, 2476492/441, 3868712/75, 8862529/49],
    ![1640767/3362, 16139687/3362, 36158960/841, 8862529/49],
    ![1330489/3362, 16139687/3362, 36158960/841, 8862529/49],
    ![1330489/3362, 1983560/441, 5777008/147, 75273552/529],
    ![1330489/3362, 5881813/1369, 105716436/2809, 75273552/529],
    ![474397/1369, 5881813/1369, 105716436/2809, 75273552/529],
    ![462882/1369, 5881813/1369, 105716436/2809, 75273552/529],
    ![459151/1369, 5881813/1369, 105716436/2809, 75273552/529]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 3, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1, 1, 13, 0, 1, 0, 0, 0, 0, 3, 20, 20, 0, 3, 24, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 3 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 6596, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2745⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_1_1128
    · exact Checkpoint.MidJoinStockFreeRows.free_1_8_1238
    · exact Checkpoint.MidJoinStockFreeRows.free_2_14_1349
    · exact Checkpoint.MidJoinStockFreeRows.free_3_21_1459
    · exact Checkpoint.MidJoinStockFreeRows.free_5_31_1686
    · exact Checkpoint.MidJoinStockFreeRows.free_8_41_2155
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_8_48_1930
    · exact Checkpoint.MidJoinStockFreeRows.free_10_58_2054
    · exact Checkpoint.MidJoinStockFreeRows.free_20_73_3927
    · exact Checkpoint.MidJoinStockFreeRows.free_14_82_2422
    · exact Checkpoint.MidJoinStockFreeRows.free_21_74_4330
    · exact Checkpoint.MidJoinStockFreeRows.free_20_111_2977
    · exact Checkpoint.MidJoinStockFreeRows.free_25_140_3403
    · exact Checkpoint.MidJoinStockFreeRows.free_41_145_5985
    · exact Checkpoint.MidJoinStockFreeRows.free_41_119_12995
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_209_9062
    · exact Checkpoint.MidJoinStockFreeRows.free_76_181_21723
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [272344254, 358725311, 359813645, 359184664, 359711941, 359170423, 360245536, 358607008, 163842506, 164274426, 164256911, 164260305, 61731104, 82308138, 73521917, 77178426, 112154437, 112061691, 131014171, 100000000, 226013418], [1333849, 964828, 961841, 963567, 962120, 963606, 960655, 965153, 2340315, 2333123, 2333415, 2333358, 6529730, 4852360, 5454558, 5188710, 3508607, 3511831, 2971507, 3960723, 1647937],
  ![119972442542760, 1616594237892, 203412076200, 5290113720], 154657008879880228⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 18, 13, 15, 14, 10, 10, 8, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle99

namespace Lower6960.Stock6971RescueData.Middle99
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,3⟩
  bank i := ![bank236 71151, bank235 76671, bank236 82785, bank245 96810, bank251 110901, bank270 138308, bank269 127531, bank251 110901, bank303 146435, bank315 173616, bank331 220056] i
  reserve i := ![0, 1, 2, 4, 6, 10, 8, 6, 10, 13, 20] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 3

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank236 71151
    · exact Checkpoint.Stock6971Ranks.rank235 76671
    · exact Checkpoint.Stock6971Ranks.rank236 82785
    · exact Checkpoint.Stock6971Ranks.rank245 96810
    · exact Checkpoint.Stock6971Ranks.rank251 110901
    · exact Checkpoint.Stock6971Ranks.rank270 138308
    · exact Checkpoint.Stock6971Ranks.rank269 127531
    · exact Checkpoint.Stock6971Ranks.rank251 110901
    · exact Checkpoint.Stock6971Ranks.rank303 146435
    · exact Checkpoint.Stock6971Ranks.rank315 173616
    · exact Checkpoint.Stock6971Ranks.rank331 220056
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1884⟩
    · exact ⟨_, cover1885⟩
    · exact ⟨_, cover1886⟩
    · exact ⟨_, cover1887⟩
    · exact ⟨_, cover1888⟩
    · exact ⟨_, cover1890⟩
    · exact ⟨_, cover1889⟩
    · exact ⟨_, cover1888⟩
    · exact ⟨_, cover1891⟩
    · exact ⟨_, cover1892⟩
    · exact ⟨_, cover1893⟩

def price : EarlyPrice := ⟨2, 3, 10, 100/100, 90/100, ![257278912512, 91930499592, 1661364992, 553796383], 7489292311194455⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle99

namespace Lower6960.Stock6971Transfer.Saved99
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle99.price Lower6960.Stock6971RescueData.Middle99.price :=
  ⟨335, 4296, 386, 10681, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle99.plan Lower6960.Stock6971RescueData.Middle99.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v12, speedOrdWeight_v12]
    decide +kernel

def data : Case 2 3 3 :=
  ⟨Lower6960.Stock6971MainCases.Middle99.plan, Lower6960.Stock6971MainCases.Middle99.price, Lower6960.Stock6971MainCases.Middle99.valid, Lower6960.Stock6971MainCases.Middle99.priced, Lower6960.Stock6971MainCases.Middle99.sources,
   Lower6960.Stock6971RescueData.Middle99.plan, Lower6960.Stock6971RescueData.Middle99.price, Lower6960.Stock6971RescueData.Middle99.sources, Lower6960.Stock6971RescueData.Middle99.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved99


namespace Lower6960.Stock6971MainCases.Middle100
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 20, 14, 21, 20, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank1 1128, bank8 1238, bank14 1349, bank22 1443, bank32 1683, bank41 2155, bank42 2862, bank48 1930, bank58 2054, bank73 3927, bank82 2422, bank74 4330, bank111 2977, bank140 3403, bank145 5985, bank120 12477, bank199 7608, bank210 8954, bank181 21723, bank174 26788, bank169 29097] i
  head := src2746
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![13938, 129425, 601400, 2458315],
    ![23965/2, 438345/4, 992237/2, 4030309/2],
    ![17372/3, 52972, 464056, 1819801],
    ![28537/8, 129693/4, 2331553/9, 3131791/3],
    ![16211/9, 592127/36, 2699141/16, 10958013/16],
    ![24292/27, 711433/81, 3232811/36, 14031205/36],
    ![73478/121, 76194/11, 3778615/49, 18634482/49],
    ![73478/121, 76194/11, 3778615/49, 6283115/18],
    ![73478/121, 804950/121, 3617120/49, 1054729/4],
    ![77324/147, 2486692/441, 5460247/98, 3652671/14],
    ![77324/147, 2486692/441, 5460247/98, 31539284/121],
    ![61324/121, 2486692/441, 11542726/225, 31539284/121],
    ![61324/121, 2457622/441, 11542726/225, 8862529/49],
    ![61324/121, 2457622/441, 11542726/225, 8862529/49],
    ![1640767/3362, 16038367/3362, 35931160/841, 8862529/49],
    ![667406/1681, 16038367/3362, 35931160/841, 8862529/49],
    ![667406/1681, 218790/49, 5777008/147, 74303532/529],
    ![667406/1681, 5854205/1369, 105358666/2809, 204048229/1458],
    ![474397/1369, 5854205/1369, 105358666/2809, 204048229/1458],
    ![462882/1369, 5854205/1369, 105358666/2809, 204048229/1458],
    ![459151/1369, 5854205/1369, 105358666/2809, 204048229/1458]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 3, 0, 0, 7, 7, 0, 0, 0, 4, 0, 0, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1, 1, 13, 0, 1, 0, 0, 0, 0, 3, 20, 20, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 4 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 6511, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2746⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_1_1128
    · exact Checkpoint.MidJoinStockFreeRows.free_1_8_1238
    · exact Checkpoint.MidJoinStockFreeRows.free_2_14_1349
    · exact Checkpoint.MidJoinStockFreeRows.free_3_22_1443
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_8_41_2155
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_8_48_1930
    · exact Checkpoint.MidJoinStockFreeRows.free_10_58_2054
    · exact Checkpoint.MidJoinStockFreeRows.free_20_73_3927
    · exact Checkpoint.MidJoinStockFreeRows.free_14_82_2422
    · exact Checkpoint.MidJoinStockFreeRows.free_21_74_4330
    · exact Checkpoint.MidJoinStockFreeRows.free_20_111_2977
    · exact Checkpoint.MidJoinStockFreeRows.free_25_140_3403
    · exact Checkpoint.MidJoinStockFreeRows.free_41_145_5985
    · exact Checkpoint.MidJoinStockFreeRows.free_41_120_12477
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_210_8954
    · exact Checkpoint.MidJoinStockFreeRows.free_76_181_21723
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [270902168, 355676025, 357955892, 356172665, 356029029, 357939930, 356287998, 357713066, 166117348, 166446147, 166492495, 166390769, 70820441, 81594007, 70549171, 77178426, 110921019, 110957263, 130482600, 100000000, 225832562], [1341238, 973198, 966940, 971835, 972229, 966984, 971518, 967607, 2302435, 2296960, 2296188, 2297882, 5669593, 4894829, 5691186, 5188710, 3551490, 3550230, 2983179, 3960723, 1649426],
  ![119876440560840, 1616790166948, 203249305800, 5290113720], 153419306927568091⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 15, 13, 15, 14, 10, 10, 8, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle100

namespace Lower6960.Stock6971RescueData.Middle100
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,4⟩
  bank i := ![bank245 72776, bank245 76764, bank245 81214, bank252 90984, bank252 95283, bank269 112503, bank270 120981, bank302 139746, bank314 165716, bank332 208204, bank270 150429] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 10, 13, 20, 13] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 4

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank245 72776
    · exact Checkpoint.Stock6971Ranks.rank245 76764
    · exact Checkpoint.Stock6971Ranks.rank245 81214
    · exact Checkpoint.Stock6971Ranks.rank252 90984
    · exact Checkpoint.Stock6971Ranks.rank252 95283
    · exact Checkpoint.Stock6971Ranks.rank269 112503
    · exact Checkpoint.Stock6971Ranks.rank270 120981
    · exact Checkpoint.Stock6971Ranks.rank302 139746
    · exact Checkpoint.Stock6971Ranks.rank314 165716
    · exact Checkpoint.Stock6971Ranks.rank332 208204
    · exact Checkpoint.Stock6971Ranks.rank270 150429
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1894⟩
    · exact ⟨_, cover1895⟩
    · exact ⟨_, cover1896⟩
    · exact ⟨_, cover1897⟩
    · exact ⟨_, cover1898⟩
    · exact ⟨_, cover1899⟩
    · exact ⟨_, cover1900⟩
    · exact ⟨_, cover1901⟩
    · exact ⟨_, cover1903⟩
    · exact ⟨_, cover1904⟩
    · exact ⟨_, cover1902⟩

def price : EarlyPrice := ⟨2, 4, 10, 95/100, 80/100, ![324562344868, 89330615843, 2918541271, 563149735], 8122136636376048⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle100

namespace Lower6960.Stock6971Transfer.Saved100
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle100.price Lower6960.Stock6971RescueData.Middle100.price :=
  ⟨335, 4276, 315, 10189, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle100.plan Lower6960.Stock6971RescueData.Middle100.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v12, speedOrdWeight_v12]
    decide +kernel

def data : Case 2 4 4 :=
  ⟨Lower6960.Stock6971MainCases.Middle100.plan, Lower6960.Stock6971MainCases.Middle100.price, Lower6960.Stock6971MainCases.Middle100.valid, Lower6960.Stock6971MainCases.Middle100.priced, Lower6960.Stock6971MainCases.Middle100.sources,
   Lower6960.Stock6971RescueData.Middle100.plan, Lower6960.Stock6971RescueData.Middle100.price, Lower6960.Stock6971RescueData.Middle100.sources, Lower6960.Stock6971RescueData.Middle100.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved100


namespace Lower6960.Stock6971MainCases.Middle101
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 20, 14, 21, 20, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank1 1128, bank8 1238, bank14 1349, bank23 1429, bank32 1683, bank41 2155, bank42 2862, bank48 1930, bank58 2054, bank73 3927, bank82 2422, bank74 4330, bank111 2977, bank140 3403, bank145 5985, bank120 12477, bank199 7608, bank210 8954, bank182 21248, bank174 26788, bank169 29097] i
  head := src2747
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![13949, 129130, 600432, 2445387],
    ![23965/2, 435405/4, 985601/2, 3978313/2],
    ![17372/3, 157852/3, 464056, 1819801],
    ![3599, 32054, 2324318/9, 9184183/9],
    ![16211/9, 588179/36, 2681081/16, 10816641/16],
    ![24292/27, 706981/81, 3212567/36, 13850185/36],
    ![73478/121, 833598/121, 3758371/49, 18394074/49],
    ![73478/121, 833598/121, 3758371/49, 6202055/18],
    ![73478/121, 799070/121, 3590912/49, 1054729/4],
    ![77324/147, 2472748/441, 5428915/98, 3605547/14],
    ![77324/147, 2472748/441, 5428915/98, 31132388/121],
    ![61324/121, 2472748/441, 11480062/225, 31132388/121],
    ![61324/121, 2438974/441, 11480062/225, 8862529/49],
    ![61324/121, 2438974/441, 11480062/225, 8862529/49],
    ![1640767/3362, 15938239/3362, 35706040/841, 8862529/49],
    ![667406/1681, 15938239/3362, 35706040/841, 8862529/49],
    ![667406/1681, 651610/147, 26387458/675, 73344924/529],
    ![667406/1681, 5813045/1369, 104623666/2809, 73344924/529],
    ![476343/1369, 5813045/1369, 104623666/2809, 73344924/529],
    ![462882/1369, 5813045/1369, 104623666/2809, 73344924/529],
    ![459151/1369, 5813045/1369, 104623666/2809, 73344924/529]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 3, 0, 0, 7, 7, 0, 0, 0, 4, 0, 0, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1, 1, 13, 0, 1, 0, 0, 0, 0, 3, 21, 20, 0, 3, 24, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 5 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 6427, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2747⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_1_1128
    · exact Checkpoint.MidJoinStockFreeRows.free_1_8_1238
    · exact Checkpoint.MidJoinStockFreeRows.free_2_14_1349
    · exact Checkpoint.MidJoinStockFreeRows.free_3_23_1429
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_8_41_2155
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_8_48_1930
    · exact Checkpoint.MidJoinStockFreeRows.free_10_58_2054
    · exact Checkpoint.MidJoinStockFreeRows.free_20_73_3927
    · exact Checkpoint.MidJoinStockFreeRows.free_14_82_2422
    · exact Checkpoint.MidJoinStockFreeRows.free_21_74_4330
    · exact Checkpoint.MidJoinStockFreeRows.free_20_111_2977
    · exact Checkpoint.MidJoinStockFreeRows.free_25_140_3403
    · exact Checkpoint.MidJoinStockFreeRows.free_41_145_5985
    · exact Checkpoint.MidJoinStockFreeRows.free_41_120_12477
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_210_8954
    · exact Checkpoint.MidJoinStockFreeRows.free_76_182_21248
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [269459923, 356083778, 356387930, 356304246, 355800186, 356402962, 356114145, 354792226, 164460333, 164925175, 164956607, 164792818, 82129874, 80529768, 74108143, 77178426, 111143564, 111138776, 129929796, 100000000, 225498333], [1348628, 972079, 971244, 971474, 972857, 971203, 971995, 975624, 2330027, 2322287, 2321764, 2324491, 4862961, 4958121, 5407895, 5188710, 3543752, 3543919, 2995318, 3960723, 1652178],
  ![119699025123060, 1617152844732, 202948499700, 5290113720], 152438177413863596⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 13, 13, 15, 14, 10, 10, 8, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle101

namespace Lower6960.Stock6971RescueData.Middle101
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 9
  positive := by decide
  primeShape := ⟨0,2,1,5⟩
  bank i := ![bank236 63929, bank244 72978, bank251 86538, bank269 115018, bank303 144443, bank314 168880, bank303 160083, bank331 198523, bank347 231542] i
  reserve i := ![0, 1, 3, 8, 13, 16, 16, 20, 25] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 5

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank236 63929
    · exact Checkpoint.Stock6971Ranks.rank244 72978
    · exact Checkpoint.Stock6971Ranks.rank251 86538
    · exact Checkpoint.Stock6971Ranks.rank269 115018
    · exact Checkpoint.Stock6971Ranks.rank303 144443
    · exact Checkpoint.Stock6971Ranks.rank314 168880
    · exact Checkpoint.Stock6971Ranks.rank303 160083
    · exact Checkpoint.Stock6971Ranks.rank331 198523
    · exact Checkpoint.Stock6971Ranks.rank347 231542
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1905⟩
    · exact ⟨_, cover1906⟩
    · exact ⟨_, cover1907⟩
    · exact ⟨_, cover1908⟩
    · exact ⟨_, cover1909⟩
    · exact ⟨_, cover1911⟩
    · exact ⟨_, cover1910⟩
    · exact ⟨_, cover1912⟩
    · exact ⟨_, cover1913⟩

def price : EarlyPrice := ⟨2, 5, 8, 95/100, 80/100, ![451178804986, 102392503620, 3343768428, 668764668], 6828020253692730⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle101

namespace Lower6960.Stock6971Transfer.Saved101
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle101.price Lower6960.Stock6971RescueData.Middle101.price :=
  ⟨335, 4246, 319, 9235, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle101.plan Lower6960.Stock6971RescueData.Middle101.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v12, speedOrdWeight_v12]
    decide +kernel

def data : Case 2 5 5 :=
  ⟨Lower6960.Stock6971MainCases.Middle101.plan, Lower6960.Stock6971MainCases.Middle101.price, Lower6960.Stock6971MainCases.Middle101.valid, Lower6960.Stock6971MainCases.Middle101.priced, Lower6960.Stock6971MainCases.Middle101.sources,
   Lower6960.Stock6971RescueData.Middle101.plan, Lower6960.Stock6971RescueData.Middle101.price, Lower6960.Stock6971RescueData.Middle101.sources, Lower6960.Stock6971RescueData.Middle101.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved101


namespace Lower6960.Stock6971MainCases.Middle102
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 19
  reserve i := ![0, 1, 2, 3, 4, 6, 9, 14, 20, 14, 21, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank1 1128, bank8 1238, bank14 1349, bank23 1429, bank26 1570, bank38 1764, bank49 2130, bank62 2724, bank73 3927, bank82 2422, bank74 4330, bank116 3050, bank168 3916, bank148 5351, bank120 12477, bank199 7608, bank210 8954, bank182 21248, bank174 26788, bank169 29097] i
  head := src2748
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14197, 128911, 599143, 2410564],
    ![23965/2, 432465/4, 978965/2, 3926317/2],
    ![17372/3, 156788/3, 464056, 1819801],
    ![3599, 63667/2, 2308358/9, 9064147/9],
    ![60658/25, 545992/25, 157785, 4979255/8],
    ![69802/49, 623373/49, 2820698/25, 11189052/25],
    ![40539/50, 736337/100, 71355, 1134225/4],
    ![40539/50, 736337/100, 71355, 1134225/4],
    ![77324/147, 2458804/441, 5397583/98, 3558423/14],
    ![77324/147, 2458804/441, 5397583/98, 30725492/121],
    ![61324/121, 2458804/441, 11417398/225, 30725492/121],
    ![61324/121, 59392/11, 11356664/225, 1547692/9],
    ![61324/121, 59392/11, 11356664/225, 1693581/11],
    ![61324/121, 7850432/1681, 35324540/841, 1693581/11],
    ![667406/1681, 7850432/1681, 35324540/841, 1693581/11],
    ![667406/1681, 646850/147, 26196106/675, 72386316/529],
    ![667406/1681, 5771885/1369, 103888666/2809, 72386316/529],
    ![476343/1369, 5771885/1369, 103888666/2809, 72386316/529],
    ![462882/1369, 5771885/1369, 103888666/2809, 72386316/529],
    ![459151/1369, 5771885/1369, 103888666/2809, 72386316/529]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 4, 0, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 9, 0, 1, 13, 0, 1, 0, 0, 0, 0, 3, 21, 20, 0, 3, 24, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 6 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 6343, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2748⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_1_1128
    · exact Checkpoint.MidJoinStockFreeRows.free_1_8_1238
    · exact Checkpoint.MidJoinStockFreeRows.free_2_14_1349
    · exact Checkpoint.MidJoinStockFreeRows.free_3_23_1429
    · exact Checkpoint.MidJoinStockFreeRows.free_4_26_1570
    · exact Checkpoint.MidJoinStockFreeRows.free_6_38_1764
    · exact Checkpoint.MidJoinStockFreeRows.free_9_49_2130
    · exact Checkpoint.MidJoinStockFreeRows.free_14_62_2724
    · exact Checkpoint.MidJoinStockFreeRows.free_20_73_3927
    · exact Checkpoint.MidJoinStockFreeRows.free_14_82_2422
    · exact Checkpoint.MidJoinStockFreeRows.free_21_74_4330
    · exact Checkpoint.MidJoinStockFreeRows.free_21_116_3050
    · exact Checkpoint.MidJoinStockFreeRows.free_30_168_3916
    · exact Checkpoint.MidJoinStockFreeRows.free_41_148_5351
    · exact Checkpoint.MidJoinStockFreeRows.free_41_120_12477
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_210_8954
    · exact Checkpoint.MidJoinStockFreeRows.free_76_182_21248
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [269510303, 353033621, 354550622, 354276382, 355167953, 352599506, 160834122, 160834842, 161602193, 161438929, 161395733, 118291330, 75126879, 68734385, 74821605, 109791379, 109771412, 100000000, 100000000, 225164104], [1348369, 980451, 976287, 977040, 974592, 981642, 2390410, 2390398, 2377621, 2380339, 2381059, 3316353, 5330614, 5848198, 5351729, 3590765, 3591459, 3960723, 3960723, 1654930],
  ![119521609685280, 1617515522516, 202647693600, 5456318640], 151529598020605872⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 9, 14, 16, 14, 10, 10, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle102

namespace Lower6960.Stock6971RescueData.Middle102
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,6⟩
  bank i := ![bank245 65035, bank245 68589, bank245 72556, bank252 85142, bank270 100262, bank252 94008, bank269 108808, bank303 124232, bank315 147314, bank315 158250, bank332 186092] i
  reserve i := ![0, 1, 2, 4, 6, 6, 8, 10, 13, 16, 20] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 6

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank245 65035
    · exact Checkpoint.Stock6971Ranks.rank245 68589
    · exact Checkpoint.Stock6971Ranks.rank245 72556
    · exact Checkpoint.Stock6971Ranks.rank252 85142
    · exact Checkpoint.Stock6971Ranks.rank270 100262
    · exact Checkpoint.Stock6971Ranks.rank252 94008
    · exact Checkpoint.Stock6971Ranks.rank269 108808
    · exact Checkpoint.Stock6971Ranks.rank303 124232
    · exact Checkpoint.Stock6971Ranks.rank315 147314
    · exact Checkpoint.Stock6971Ranks.rank315 158250
    · exact Checkpoint.Stock6971Ranks.rank332 186092
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1914⟩
    · exact ⟨_, cover1915⟩
    · exact ⟨_, cover1916⟩
    · exact ⟨_, cover1917⟩
    · exact ⟨_, cover1919⟩
    · exact ⟨_, cover1918⟩
    · exact ⟨_, cover1920⟩
    · exact ⟨_, cover1921⟩
    · exact ⟨_, cover1922⟩
    · exact ⟨_, cover1923⟩
    · exact ⟨_, cover1924⟩

def price : EarlyPrice := ⟨2, 6, 10, 95/100, 80/100, ![435138737508, 84807417163, 3378842055, 563149735], 7232618122782706⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle102

namespace Lower6960.Stock6971Transfer.Saved102
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle102.price Lower6960.Stock6971RescueData.Middle102.price :=
  ⟨335, 4216, 387, 9274, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle102.plan Lower6960.Stock6971RescueData.Middle102.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v12, speedOrdWeight_v12]
    decide +kernel

def data : Case 2 6 6 :=
  ⟨Lower6960.Stock6971MainCases.Middle102.plan, Lower6960.Stock6971MainCases.Middle102.price, Lower6960.Stock6971MainCases.Middle102.valid, Lower6960.Stock6971MainCases.Middle102.priced, Lower6960.Stock6971MainCases.Middle102.sources,
   Lower6960.Stock6971RescueData.Middle102.plan, Lower6960.Stock6971RescueData.Middle102.price, Lower6960.Stock6971RescueData.Middle102.sources, Lower6960.Stock6971RescueData.Middle102.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved102


namespace Lower6960.Stock6971MainCases.Middle103
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 14, 14, 21, 20, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank1 1128, bank8 1238, bank14 1349, bank20 1460, bank25 1577, bank32 1683, bank44 1848, bank53 2196, bank62 2724, bank82 2422, bank84 3942, bank116 2935, bank121 11999, bank148 5351, bank210 8954, bank182 21248, bank174 26788, bank169 29097] i
  head := src2749
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14261, 128289, 598348, 2360527],
    ![23965/2, 429595/4, 972487/2, 3875559/2],
    ![17372/3, 467248/9, 464056, 1819801],
    ![28151/8, 504901/16, 2291666/9, 3047020/3],
    ![60148/25, 543574/25, 156123, 2486929/4],
    ![16211/9, 193459/12, 156123, 2486929/4],
    ![18775/16, 658515/64, 304304/3, 379456],
    ![86808/121, 774024/121, 3473436/49, 13749156/49],
    ![86808/121, 774024/121, 3473436/49, 13749156/49],
    ![86808/121, 774024/121, 3473436/49, 30328284/121],
    ![63754/121, 60327/11, 146434/3, 3884841/16],
    ![63754/121, 60327/11, 146434/3, 8614225/49],
    ![671521/1681, 60327/11, 146434/3, 8614225/49],
    ![671521/1681, 7795984/1681, 35081492/841, 134010444/841],
    ![671521/1681, 5731705/1369, 103171166/2809, 20043529/144],
    ![476343/1369, 5731705/1369, 103171166/2809, 20043529/144],
    ![462882/1369, 5731705/1369, 103171166/2809, 20043529/144],
    ![459151/1369, 5731705/1369, 103171166/2809, 20043529/144]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 7, 7, 0, 0, 0, 6, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 7 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 6261, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2749⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_1_1128
    · exact Checkpoint.MidJoinStockFreeRows.free_1_8_1238
    · exact Checkpoint.MidJoinStockFreeRows.free_2_14_1349
    · exact Checkpoint.MidJoinStockFreeRows.free_3_20_1460
    · exact Checkpoint.MidJoinStockFreeRows.free_4_25_1577
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_53_2196
    · exact Checkpoint.MidJoinStockFreeRows.free_14_62_2724
    · exact Checkpoint.MidJoinStockFreeRows.free_14_82_2422
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_20_116_2935
    · exact Checkpoint.MidJoinStockFreeRows.free_41_121_11999
    · exact Checkpoint.MidJoinStockFreeRows.free_41_148_5351
    · exact Checkpoint.MidJoinStockFreeRows.free_76_210_8954
    · exact Checkpoint.MidJoinStockFreeRows.free_76_182_21248
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [268237259, 352287920, 352911962, 351854640, 351964230, 352168777, 353062695, 183370907, 183338996, 182881533, 182944097, 80010096, 77453226, 86690862, 109875656, 100000000, 164898703, 224837833], [1354892, 982498, 980785, 983687, 983386, 982825, 980371, 2074211, 2074597, 2080122, 2079366, 4992846, 5169702, 4591716, 3587834, 3960723, 2322728, 1657617],
  ![119348418513060, 1617869300252, 202354049700, 5461694210], 150677763987902100⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6, 14, 14, 13, 10, 11, 7, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle103

namespace Lower6960.Stock6971RescueData.Middle103
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,7⟩
  bank i := ![bank236 56786, bank244 65138, bank252 73233, bank251 77230, bank251 80845, bank245 77183, bank270 101705, bank302 118354, bank303 128301, bank331 177233, bank347 205746] i
  reserve i := ![0, 1, 2, 3, 4, 4, 8, 10, 13, 20, 25] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 7

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank236 56786
    · exact Checkpoint.Stock6971Ranks.rank244 65138
    · exact Checkpoint.Stock6971Ranks.rank252 73233
    · exact Checkpoint.Stock6971Ranks.rank251 77230
    · exact Checkpoint.Stock6971Ranks.rank251 80845
    · exact Checkpoint.Stock6971Ranks.rank245 77183
    · exact Checkpoint.Stock6971Ranks.rank270 101705
    · exact Checkpoint.Stock6971Ranks.rank302 118354
    · exact Checkpoint.Stock6971Ranks.rank303 128301
    · exact Checkpoint.Stock6971Ranks.rank331 177233
    · exact Checkpoint.Stock6971Ranks.rank347 205746
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1925⟩
    · exact ⟨_, cover1926⟩
    · exact ⟨_, cover1927⟩
    · exact ⟨_, cover1928⟩
    · exact ⟨_, cover1930⟩
    · exact ⟨_, cover1929⟩
    · exact ⟨_, cover1931⟩
    · exact ⟨_, cover1932⟩
    · exact ⟨_, cover1933⟩
    · exact ⟨_, cover1934⟩
    · exact ⟨_, cover1935⟩

def price : EarlyPrice := ⟨2, 7, 10, 95/100, 80/100, ![561277968444, 97201299690, 4681272024, 668764668], 6083405604108327⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle103

namespace Lower6960.Stock6971Transfer.Saved103
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle103.price Lower6960.Stock6971RescueData.Middle103.price :=
  ⟨335, 4186, 371, 8375, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle103.plan Lower6960.Stock6971RescueData.Middle103.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v12, speedOrdWeight_v12]
    decide +kernel

def data : Case 2 7 7 :=
  ⟨Lower6960.Stock6971MainCases.Middle103.plan, Lower6960.Stock6971MainCases.Middle103.price, Lower6960.Stock6971MainCases.Middle103.valid, Lower6960.Stock6971MainCases.Middle103.priced, Lower6960.Stock6971MainCases.Middle103.sources,
   Lower6960.Stock6971RescueData.Middle103.plan, Lower6960.Stock6971RescueData.Middle103.price, Lower6960.Stock6971RescueData.Middle103.sources, Lower6960.Stock6971RescueData.Middle103.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved103

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockVariants13. -/
section PackedOriginalSource

















































set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Lower6960.Stock6971MainCases.Middle104
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 20, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1096, bank8 1238, bank14 1349, bank23 1429, bank32 1683, bank41 2155, bank42 2862, bank48 1930, bank61 2044, bank84 3942, bank85 2394, bank74 4330, bank115 2949, bank144 3940, bank148 5351, bank120 12477, bank198 7884, bank210 8954, bank183 20877, bank174 26788, bank169 29097] i
  head := src2750
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14337, 128594, 599709, 2365605],
    ![23965/2, 213345/2, 482965, 1912091],
    ![17372/3, 51566, 464056, 1819801],
    ![3599, 251203/8, 2277008/9, 8828362/9],
    ![16211/9, 144119/9, 1313773/8, 5198787/8],
    ![24292/27, 693784/81, 1576279/18, 6656795/18],
    ![73478/121, 820152/121, 3698362/49, 17681436/49],
    ![73478/121, 820152/121, 3698362/49, 2980885/9],
    ![73478/121, 786118/121, 503434/7, 1803976/7],
    ![63754/121, 1319973/242, 10917644/225, 3884841/16],
    ![63754/121, 1319973/242, 10917644/225, 3884841/16],
    ![61324/121, 1319973/242, 10917644/225, 3884841/16],
    ![61324/121, 1319973/242, 10917644/225, 8696601/49],
    ![61324/121, 795161/150, 10917644/225, 155236],
    ![61324/121, 7740872/1681, 34835480/841, 155236],
    ![667406/1681, 7740872/1681, 34835480/841, 155236],
    ![667406/1681, 5670712/1323, 5101004/135, 6906384/49],
    ![667406/1681, 5691035/1369, 102444916/2809, 387224684/2809],
    ![954471/2738, 5691035/1369, 102444916/2809, 387224684/2809],
    ![462882/1369, 5691035/1369, 102444916/2809, 387224684/2809],
    ![459151/1369, 5691035/1369, 102444916/2809, 387224684/2809]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 1, 0, 9, 0, 1, 13, 0, 1, 0, 0, 0, 0, 3, 21, 20, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 8 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 6178, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2750⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_4_1096
    · exact Checkpoint.MidJoinStockFreeRows.free_1_8_1238
    · exact Checkpoint.MidJoinStockFreeRows.free_2_14_1349
    · exact Checkpoint.MidJoinStockFreeRows.free_3_23_1429
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_8_41_2155
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_8_48_1930
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_14_85_2394
    · exact Checkpoint.MidJoinStockFreeRows.free_21_74_4330
    · exact Checkpoint.MidJoinStockFreeRows.free_20_115_2949
    · exact Checkpoint.MidJoinStockFreeRows.free_30_144_3940
    · exact Checkpoint.MidJoinStockFreeRows.free_41_148_5351
    · exact Checkpoint.MidJoinStockFreeRows.free_41_120_12477
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_76_210_8954
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [267938104, 350761234, 351017448, 350307991, 350891832, 351604621, 351720504, 350261632, 168561101, 169026130, 169192221, 168579809, 117248868, 74694934, 74594654, 77178426, 108370948, 108371601, 128292244, 100000000, 224507583], [1356425, 986688, 985985, 987932, 986330, 984373, 984055, 988059, 2261742, 2253999, 2251233, 2261431, 3345539, 5361186, 5369169, 5188710, 3640149, 3640127, 3036357, 3960723, 1660336],
  ![119173115208060, 1618228058832, 202056824700, 5290113720], 149666599440066252⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 9, 15, 15, 14, 10, 10, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle104

namespace Lower6960.Stock6971RescueData.Middle104
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,8⟩
  bank i := ![bank245 57407, bank245 60527, bank245 64010, bank252 75137, bank270 88494, bank252 82923, bank270 103412, bank303 109676, bank315 130082, bank315 139688, bank332 164289] i
  reserve i := ![0, 1, 2, 4, 6, 6, 10, 10, 13, 16, 20] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 8

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank245 57407
    · exact Checkpoint.Stock6971Ranks.rank245 60527
    · exact Checkpoint.Stock6971Ranks.rank245 64010
    · exact Checkpoint.Stock6971Ranks.rank252 75137
    · exact Checkpoint.Stock6971Ranks.rank270 88494
    · exact Checkpoint.Stock6971Ranks.rank252 82923
    · exact Checkpoint.Stock6971Ranks.rank270 103412
    · exact Checkpoint.Stock6971Ranks.rank303 109676
    · exact Checkpoint.Stock6971Ranks.rank315 130082
    · exact Checkpoint.Stock6971Ranks.rank315 139688
    · exact Checkpoint.Stock6971Ranks.rank332 164289
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1936⟩
    · exact ⟨_, cover1937⟩
    · exact ⟨_, cover1938⟩
    · exact ⟨_, cover1939⟩
    · exact ⟨_, cover1941⟩
    · exact ⟨_, cover1940⟩
    · exact ⟨_, cover1942⟩
    · exact ⟨_, cover1943⟩
    · exact ⟨_, cover1944⟩
    · exact ⟨_, cover1945⟩
    · exact ⟨_, cover1946⟩

def price : EarlyPrice := ⟨2, 8, 10, 95/100, 80/100, ![512208743970, 80404637637, 4505119850, 563149735], 6409676204506621⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle104

namespace Lower6960.Stock6971Transfer.Saved104
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle104.price Lower6960.Stock6971RescueData.Middle104.price :=
  ⟨335, 4157, 387, 8373, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle104.plan Lower6960.Stock6971RescueData.Middle104.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v12, speedOrdWeight_v12]
    decide +kernel

def data : Case 2 8 8 :=
  ⟨Lower6960.Stock6971MainCases.Middle104.plan, Lower6960.Stock6971MainCases.Middle104.price, Lower6960.Stock6971MainCases.Middle104.valid, Lower6960.Stock6971MainCases.Middle104.priced, Lower6960.Stock6971MainCases.Middle104.sources,
   Lower6960.Stock6971RescueData.Middle104.plan, Lower6960.Stock6971RescueData.Middle104.price, Lower6960.Stock6971RescueData.Middle104.sources, Lower6960.Stock6971RescueData.Middle104.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved104


namespace Lower6960.Stock6971MainCases.Middle105
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 20, 16, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank2 1121, bank8 1238, bank14 1349, bank23 1429, bank25 1577, bank32 1683, bank44 1848, bank53 2196, bank65 2772, bank73 3927, bank95 2576, bank137 3019, bank121 11999, bank152 5208, bank198 7884, bank183 20877, bank210 8954, bank174 26788, bank169 29097] i
  head := src2751
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14389, 127577, 598283, 2335739],
    ![23965/2, 423855/4, 959531/2, 3774043/2],
    ![17372/3, 51224, 464056, 1819801],
    ![3599, 124751/4, 2261618/9, 8712613/9],
    ![60148/25, 536358/25, 156123, 2486929/4],
    ![16211/9, 572669/36, 156123, 2486929/4],
    ![18775/16, 649495/64, 304304/3, 379456],
    ![86808/121, 763528/121, 3426860/49, 1912716/7],
    ![86808/121, 763528/121, 3426860/49, 1912716/7],
    ![77324/147, 345424/63, 757975/14, 488631/2],
    ![77324/147, 345424/63, 757975/14, 1963234/9],
    ![77324/147, 658899/121, 860415/16, 36813686/225],
    ![671521/1681, 658899/121, 860415/16, 36813686/225],
    ![671521/1681, 7760564/1681, 34836676/841, 127012704/841],
    ![671521/1681, 5631508/1323, 25330222/675, 6906384/49],
    ![954471/2738, 5631508/1323, 25330222/675, 6906384/49],
    ![954471/2738, 5651345/1369, 101736166/2809, 382147766/2809],
    ![462882/1369, 5651345/1369, 101736166/2809, 382147766/2809],
    ![459151/1369, 5651345/1369, 101736166/2809, 382147766/2809]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 20, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 9 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 6097, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2751⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_2_1121
    · exact Checkpoint.MidJoinStockFreeRows.free_1_8_1238
    · exact Checkpoint.MidJoinStockFreeRows.free_2_14_1349
    · exact Checkpoint.MidJoinStockFreeRows.free_3_23_1429
    · exact Checkpoint.MidJoinStockFreeRows.free_4_25_1577
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_53_2196
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_20_73_3927
    · exact Checkpoint.MidJoinStockFreeRows.free_16_95_2576
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_41_121_11999
    · exact Checkpoint.MidJoinStockFreeRows.free_41_152_5208
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_210_8954
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [266239197, 348895978, 349103355, 349450810, 349584877, 349677924, 349559947, 159820211, 159389321, 159548261, 159570258, 80904054, 82992655, 92827701, 103561999, 103602567, 100000000, 100000000, 224185291], [1365129, 991808, 991239, 990285, 989917, 989661, 989985, 2407294, 2414469, 2411822, 2411456, 4935862, 4811651, 4279297, 3810157, 3808442, 3960723, 3960723, 1662990],
  ![119002036168620, 1618577386544, 201766761900, 4711149310], 148335583938635156⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 13, 13, 12, 11, 11, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle105

namespace Lower6960.Stock6971RescueData.Middle105
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,9⟩
  bank i := ![bank236 49755, bank244 57422, bank252 64210, bank252 67071, bank251 71237, bank245 67554, bank270 89093, bank302 104362, bank303 112405, bank331 156282, bank303 124459] i
  reserve i := ![0, 1, 2, 3, 4, 4, 8, 10, 13, 20, 16] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 9

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank236 49755
    · exact Checkpoint.Stock6971Ranks.rank244 57422
    · exact Checkpoint.Stock6971Ranks.rank252 64210
    · exact Checkpoint.Stock6971Ranks.rank252 67071
    · exact Checkpoint.Stock6971Ranks.rank251 71237
    · exact Checkpoint.Stock6971Ranks.rank245 67554
    · exact Checkpoint.Stock6971Ranks.rank270 89093
    · exact Checkpoint.Stock6971Ranks.rank302 104362
    · exact Checkpoint.Stock6971Ranks.rank303 112405
    · exact Checkpoint.Stock6971Ranks.rank331 156282
    · exact Checkpoint.Stock6971Ranks.rank303 124459
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1947⟩
    · exact ⟨_, cover1948⟩
    · exact ⟨_, cover1949⟩
    · exact ⟨_, cover1950⟩
    · exact ⟨_, cover1952⟩
    · exact ⟨_, cover1951⟩
    · exact ⟨_, cover1953⟩
    · exact ⟨_, cover1954⟩
    · exact ⟨_, cover1955⟩
    · exact ⟨_, cover1957⟩
    · exact ⟨_, cover1956⟩

def price : EarlyPrice := ⟨2, 9, 10, 95/100, 80/100, ![548150675772, 79415482428, 4984080766, 553796383], 5217551441142738⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle105

namespace Lower6960.Stock6971Transfer.Saved105
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle105.price Lower6960.Stock6971RescueData.Middle105.price :=
  ⟨335, 4128, 319, 7830, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle105.plan Lower6960.Stock6971RescueData.Middle105.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v12, speedOrdWeight_v12]
    decide +kernel

def data : Case 2 9 9 :=
  ⟨Lower6960.Stock6971MainCases.Middle105.plan, Lower6960.Stock6971MainCases.Middle105.price, Lower6960.Stock6971MainCases.Middle105.valid, Lower6960.Stock6971MainCases.Middle105.priced, Lower6960.Stock6971MainCases.Middle105.sources,
   Lower6960.Stock6971RescueData.Middle105.plan, Lower6960.Stock6971RescueData.Middle105.price, Lower6960.Stock6971RescueData.Middle105.sources, Lower6960.Stock6971RescueData.Middle105.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved105


namespace Lower6960.Stock6971MainCases.Middle106
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 15, 21, 16, 21, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank2 1121, bank8 1238, bank14 1349, bank23 1429, bank26 1570, bank32 1683, bank44 1848, bank54 2149, bank65 2772, bank84 3942, bank95 2576, bank137 3019, bank121 11999, bank152 5208, bank198 7884, bank183 20877, bank210 8954, bank174 26788, bank169 29097] i
  head := src2752
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14455, 127265, 597619, 2320779],
    ![23965/2, 105255, 476566, 1861952],
    ![17372/3, 50882, 464056, 1819801],
    ![3599, 247801/8, 2246228/9, 8596864/9],
    ![60658/25, 531604/25, 157785, 616225],
    ![16211/9, 284431/18, 157785, 616225],
    ![18775/16, 40315/4, 304304/3, 379456],
    ![89110/121, 756370/121, 489676/7, 1846912/7],
    ![89110/121, 756370/121, 489676/7, 1846912/7],
    ![63754/121, 1305879/242, 770661/16, 11857536/49],
    ![63754/121, 1305879/242, 770661/16, 1937152/9],
    ![63754/121, 1305879/242, 770661/16, 36324608/225],
    ![671521/1681, 1305879/242, 770661/16, 36324608/225],
    ![671521/1681, 7704512/1681, 34587520/841, 125325312/841],
    ![671521/1681, 5592304/1323, 25155424/675, 3513344/25],
    ![954471/2738, 5592304/1323, 25155424/675, 3513344/25],
    ![954471/2738, 5611655/1369, 101027416/2809, 377070848/2809],
    ![462882/1369, 5611655/1369, 101027416/2809, 377070848/2809],
    ![459151/1369, 5611655/1369, 101027416/2809, 377070848/2809]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 8, 0, 0, 0, 5, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 10 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 6016, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2752⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_2_1121
    · exact Checkpoint.MidJoinStockFreeRows.free_1_8_1238
    · exact Checkpoint.MidJoinStockFreeRows.free_2_14_1349
    · exact Checkpoint.MidJoinStockFreeRows.free_3_23_1429
    · exact Checkpoint.MidJoinStockFreeRows.free_4_26_1570
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_15_65_2772
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_16_95_2576
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_41_121_11999
    · exact Checkpoint.MidJoinStockFreeRows.free_41_152_5208
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_210_8954
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [265170040, 347719013, 347551230, 348141871, 346713063, 347778152, 346748249, 150245683, 150587662, 150705137, 150447865, 80817601, 81784538, 91984148, 104780319, 104820144, 100000000, 100000000, 223862999], [1370607, 995038, 995499, 993878, 997799, 994876, 997703, 2566727, 2561033, 2559076, 2563361, 4941003, 4883498, 4321900, 3764987, 3763602, 3960723, 3960723, 1665644],
  ![118830957129180, 1618927245076, 201476699100, 4711149310], 147376531642671700⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 13, 13, 12, 10, 10, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle106

namespace Lower6960.Stock6971RescueData.Middle106
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,10⟩
  bank i := ![bank245 49942, bank245 52629, bank245 55629, bank252 65328, bank270 76968, bank252 72035, bank303 95415, bank315 113214, bank315 121491, bank270 102741, bank332 142930] i
  reserve i := ![0, 1, 2, 4, 6, 6, 10, 13, 16, 13, 20] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 10

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank245 49942
    · exact Checkpoint.Stock6971Ranks.rank245 52629
    · exact Checkpoint.Stock6971Ranks.rank245 55629
    · exact Checkpoint.Stock6971Ranks.rank252 65328
    · exact Checkpoint.Stock6971Ranks.rank270 76968
    · exact Checkpoint.Stock6971Ranks.rank252 72035
    · exact Checkpoint.Stock6971Ranks.rank303 95415
    · exact Checkpoint.Stock6971Ranks.rank315 113214
    · exact Checkpoint.Stock6971Ranks.rank315 121491
    · exact Checkpoint.Stock6971Ranks.rank270 102741
    · exact Checkpoint.Stock6971Ranks.rank332 142930
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1958⟩
    · exact ⟨_, cover1959⟩
    · exact ⟨_, cover1960⟩
    · exact ⟨_, cover1961⟩
    · exact ⟨_, cover1963⟩
    · exact ⟨_, cover1962⟩
    · exact ⟨_, cover1964⟩
    · exact ⟨_, cover1966⟩
    · exact ⟨_, cover1967⟩
    · exact ⟨_, cover1965⟩
    · exact ⟨_, cover1968⟩

def price : EarlyPrice := ⟨2, 10, 10, 95/100, 80/100, ![557021221730, 76174895123, 5631397645, 563149735], 5665981231294939⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle106

namespace Lower6960.Stock6971Transfer.Saved106
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle106.price Lower6960.Stock6971RescueData.Middle106.price :=
  ⟨335, 4099, 315, 7494, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle106.plan Lower6960.Stock6971RescueData.Middle106.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v12, speedOrdWeight_v12]
    decide +kernel

def data : Case 2 10 10 :=
  ⟨Lower6960.Stock6971MainCases.Middle106.plan, Lower6960.Stock6971MainCases.Middle106.price, Lower6960.Stock6971MainCases.Middle106.valid, Lower6960.Stock6971MainCases.Middle106.priced, Lower6960.Stock6971MainCases.Middle106.sources,
   Lower6960.Stock6971RescueData.Middle106.plan, Lower6960.Stock6971RescueData.Middle106.price, Lower6960.Stock6971RescueData.Middle106.sources, Lower6960.Stock6971RescueData.Middle106.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved106


namespace Lower6960.Stock6971MainCases.Middle107
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank24 1404, bank32 1683, bank41 2155, bank42 2862, bank48 1930, bank61 2044, bank84 3942, bank85 2394, bank74 4330, bank113 3080, bank144 3940, bank150 5281, bank120 12477, bank198 7884, bank210 8954, bank183 20877, bank174 26788, bank169 29097] i
  head := src2753
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 128024, 595801, 2308251],
    ![12303, 104849, 473938, 1795640],
    ![53398/9, 455734/9, 464288, 1739761],
    ![29433/8, 61741/2, 2235472/9, 926016],
    ![16211/9, 282551/18, 643879/4, 624393],
    ![24292/27, 75662/9, 85951, 3198020/9],
    ![73478/121, 807084/121, 3640040/49, 2426976/7],
    ![73478/121, 807084/121, 3640040/49, 2864120/9],
    ![73478/121, 768936/121, 492544/7, 247616],
    ![63754/121, 1298919/242, 770661/16, 1671408/7],
    ![63754/121, 1298919/242, 770661/16, 28421568/121],
    ![61324/121, 1298919/242, 770661/16, 28421568/121],
    ![61324/121, 623252/121, 770661/16, 7313152/45],
    ![61324/121, 623252/121, 6989120/147, 155236],
    ![61324/121, 7603816/1681, 34234448/841, 125392064/841],
    ![667406/1681, 7603816/1681, 34234448/841, 125392064/841],
    ![667406/1681, 5553584/1323, 24982784/675, 3466624/25],
    ![667406/1681, 5572455/1369, 35816, 7019936/53],
    ![954471/2738, 5572455/1369, 35816, 7019936/53],
    ![462882/1369, 5572455/1369, 35816, 7019936/53],
    ![459151/1369, 5572455/1369, 35816, 7019936/53]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 7, 8, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 10, 9, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 11 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5936, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2753⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_4_1096
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_8_41_2155
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_8_48_1930
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_14_85_2394
    · exact Checkpoint.MidJoinStockFreeRows.free_21_74_4330
    · exact Checkpoint.MidJoinStockFreeRows.free_21_113_3080
    · exact Checkpoint.MidJoinStockFreeRows.free_30_144_3940
    · exact Checkpoint.MidJoinStockFreeRows.free_41_150_5281
    · exact Checkpoint.MidJoinStockFreeRows.free_41_120_12477
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_76_210_8954
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [264713546, 345737371, 346866748, 345292806, 345345864, 346411895, 345454338, 346601321, 167393660, 167913672, 168100202, 167868382, 115705130, 74375446, 67007639, 77178426, 105978186, 105482226, 127004852, 100000000, 223634310], [1372946, 1000478, 997378, 1001698, 1001552, 998626, 1001254, 998106, 2281182, 2272523, 2269417, 2273277, 3388759, 5386617, 6004920, 5188710, 3723340, 3740583, 3072400, 3960723, 1667527],
  ![118709564434200, 1619175233640, 201270879000, 5290113720], 146908211360924115⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 9, 15, 16, 14, 10, 10, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle107

namespace Lower6960.Stock6971RescueData.Middle107
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,11⟩
  bank i := ![bank236 42887, bank244 49883, bank251 59126, bank244 55848, bank245 58125, bank270 83146, bank303 88437, bank314 115485, bank331 135816, bank303 107134, bank347 155667] i
  reserve i := ![0, 1, 3, 3, 4, 10, 10, 16, 20, 16, 25] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 11

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank236 42887
    · exact Checkpoint.Stock6971Ranks.rank244 49883
    · exact Checkpoint.Stock6971Ranks.rank251 59126
    · exact Checkpoint.Stock6971Ranks.rank244 55848
    · exact Checkpoint.Stock6971Ranks.rank245 58125
    · exact Checkpoint.Stock6971Ranks.rank270 83146
    · exact Checkpoint.Stock6971Ranks.rank303 88437
    · exact Checkpoint.Stock6971Ranks.rank314 115485
    · exact Checkpoint.Stock6971Ranks.rank331 135816
    · exact Checkpoint.Stock6971Ranks.rank303 107134
    · exact Checkpoint.Stock6971Ranks.rank347 155667
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1969⟩
    · exact ⟨_, cover1970⟩
    · exact ⟨_, cover1972⟩
    · exact ⟨_, cover1971⟩
    · exact ⟨_, cover1973⟩
    · exact ⟨_, cover1974⟩
    · exact ⟨_, cover1975⟩
    · exact ⟨_, cover1977⟩
    · exact ⟨_, cover1978⟩
    · exact ⟨_, cover1976⟩
    · exact ⟨_, cover1979⟩

def price : EarlyPrice := ⟨2, 11, 10, 95/100, 80/100, ![667325281959, 87408548967, 7356280932, 668764668], 4741414936139918⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle107

namespace Lower6960.Stock6971Transfer.Saved107
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle107.price Lower6960.Stock6971RescueData.Middle107.price :=
  ⟨335, 4070, 319, 6713, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle107.plan Lower6960.Stock6971RescueData.Middle107.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v12, speedOrdWeight_v12]
    decide +kernel

def data : Case 2 11 11 :=
  ⟨Lower6960.Stock6971MainCases.Middle107.plan, Lower6960.Stock6971MainCases.Middle107.price, Lower6960.Stock6971MainCases.Middle107.valid, Lower6960.Stock6971MainCases.Middle107.priced, Lower6960.Stock6971MainCases.Middle107.sources,
   Lower6960.Stock6971RescueData.Middle107.plan, Lower6960.Stock6971RescueData.Middle107.price, Lower6960.Stock6971RescueData.Middle107.sources, Lower6960.Stock6971RescueData.Middle107.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved107


namespace Lower6960.Stock6971MainCases.Middle108
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank23 1429, bank25 1577, bank32 1683, bank44 1848, bank54 2149, bank74 2799, bank84 3942, bank116 3050, bank168 3916, bank125 11583, bank150 5281, bank198 7884, bank183 20877, bank210 8954, bank174 26788, bank169 29097] i
  head := src2754
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![14908, 127570, 595343, 2239868],
    ![12303, 104138, 941477/2, 3543485/2],
    ![53398/9, 452653/9, 464288, 1739761],
    ![3599, 122231/4, 2216018/9, 8369653/9],
    ![60148/25, 525798/25, 156123, 2486929/4],
    ![16211/9, 561389/36, 156123, 9857331/16],
    ![18775/16, 636295/64, 304304/3, 379456],
    ![89110/121, 746035/121, 482998/7, 1798099/7],
    ![89110/121, 746035/121, 4345489/72, 1821527/8],
    ![63754/121, 646023/121, 770661/16, 1821527/8],
    ![63754/121, 624638/121, 770661/16, 1429108/9],
    ![63754/121, 624638/121, 770661/16, 3833764/25],
    ![675632/1681, 624638/121, 770661/16, 3833764/25],
    ![675632/1681, 7550412/1681, 3987155/98, 123723268/841],
    ![675632/1681, 5515348/1323, 24812302/675, 3420488/25],
    ![954471/2738, 5515348/1323, 24812302/675, 3420488/25],
    ![954471/2738, 5533745/1369, 35816, 367105046/2809],
    ![462882/1369, 5533745/1369, 35816, 367105046/2809],
    ![459151/1369, 5533745/1369, 35816, 367105046/2809]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 5, 5, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 9, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 12 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5857, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2754⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_4_1096
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_23_1429
    · exact Checkpoint.MidJoinStockFreeRows.free_4_25_1577
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_16_74_2799
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_21_116_3050
    · exact Checkpoint.MidJoinStockFreeRows.free_30_168_3916
    · exact Checkpoint.MidJoinStockFreeRows.free_41_125_11583
    · exact Checkpoint.MidJoinStockFreeRows.free_41_150_5281
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_210_8954
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [265321606, 344269577, 345619771, 344389332, 346583922, 346431214, 345948067, 148276282, 148286168, 148015580, 115204231, 72174725, 70938634, 90466687, 104163548, 103997084, 100000000, 100000000, 223541451], [1369831, 1004506, 1000800, 1004178, 998154, 998573, 999899, 2599521, 2599357, 2603862, 3402783, 5561793, 5660185, 4398539, 3786430, 3792218, 3960723, 3960723, 1668292],
  ![118660273019820, 1619276361984, 201187305900, 4711149310], 146535350378788264⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 7, 7, 7, 9, 15, 15, 12, 10, 10, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle108

namespace Lower6960.Stock6971RescueData.Middle108
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,12⟩
  bank i := ![bank245 42716, bank245 44972, bank245 47490, bank245 50317, bank245 53516, bank252 61439, bank270 70770, bank302 84025, bank303 89293, bank315 114895, bank347 143638] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 10, 13, 20, 25] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 12

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank245 42716
    · exact Checkpoint.Stock6971Ranks.rank245 44972
    · exact Checkpoint.Stock6971Ranks.rank245 47490
    · exact Checkpoint.Stock6971Ranks.rank245 50317
    · exact Checkpoint.Stock6971Ranks.rank245 53516
    · exact Checkpoint.Stock6971Ranks.rank252 61439
    · exact Checkpoint.Stock6971Ranks.rank270 70770
    · exact Checkpoint.Stock6971Ranks.rank302 84025
    · exact Checkpoint.Stock6971Ranks.rank303 89293
    · exact Checkpoint.Stock6971Ranks.rank315 114895
    · exact Checkpoint.Stock6971Ranks.rank347 143638
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1980⟩
    · exact ⟨_, cover1981⟩
    · exact ⟨_, cover1982⟩
    · exact ⟨_, cover1983⟩
    · exact ⟨_, cover1984⟩
    · exact ⟨_, cover1985⟩
    · exact ⟨_, cover1986⟩
    · exact ⟨_, cover1987⟩
    · exact ⟨_, cover1988⟩
    · exact ⟨_, cover1989⟩
    · exact ⟨_, cover1990⟩

def price : EarlyPrice := ⟨2, 12, 10, 95/100, 80/100, ![671736465334, 85151619408, 8025033588, 668764668], 5081142740870647⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle108

namespace Lower6960.Stock6971Transfer.Saved108
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle108.price Lower6960.Stock6971RescueData.Middle108.price :=
  ⟨335, 4042, 319, 6150, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle108.plan Lower6960.Stock6971RescueData.Middle108.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v12, speedOrdWeight_v12]
    decide +kernel

def data : Case 2 12 12 :=
  ⟨Lower6960.Stock6971MainCases.Middle108.plan, Lower6960.Stock6971MainCases.Middle108.price, Lower6960.Stock6971MainCases.Middle108.valid, Lower6960.Stock6971MainCases.Middle108.priced, Lower6960.Stock6971MainCases.Middle108.sources,
   Lower6960.Stock6971RescueData.Middle108.plan, Lower6960.Stock6971RescueData.Middle108.price, Lower6960.Stock6971RescueData.Middle108.sources, Lower6960.Stock6971RescueData.Middle108.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved108


namespace Lower6960.Stock6971MainCases.Middle109
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank24 1404, bank32 1683, bank41 2155, bank42 2862, bank48 1930, bank61 2044, bank84 3942, bank85 2394, bank74 4330, bank113 3080, bank140 3403, bank150 5281, bank120 12477, bank198 7884, bank210 8954, bank183 20877, bank174 26788, bank169 29097] i
  head := src2755
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 127543, 593219, 2291479],
    ![12303, 103436, 935159/2, 3496295/2],
    ![53398/9, 449611/9, 464288, 1739761],
    ![29433/8, 487177/16, 2205014/9, 901524],
    ![16211/9, 557723/36, 2541761/16, 9726057/16],
    ![24292/27, 672637/81, 3056399/36, 12453745/36],
    ![73478/121, 798606/121, 3602203/49, 16539498/49],
    ![73478/121, 798606/121, 3602203/49, 5576735/18],
    ![73478/121, 757789/121, 485479/7, 1687468/7],
    ![63754/121, 642630/121, 770661/16, 11390409/49],
    ![63754/121, 642630/121, 770661/16, 5731236/25],
    ![61324/121, 642630/121, 770661/16, 5731236/25],
    ![61324/121, 614303/121, 770661/16, 7119728/45],
    ![61324/121, 614303/121, 770661/16, 7119728/45],
    ![61324/121, 7497684/1681, 3987155/98, 122075596/841],
    ![667406/1681, 7497684/1681, 3987155/98, 122075596/841],
    ![667406/1681, 5477596/1323, 24643978/675, 3374936/25],
    ![667406/1681, 5495525/1369, 35816, 362216162/2809],
    ![954471/2738, 5495525/1369, 35816, 362216162/2809],
    ![462882/1369, 5495525/1369, 35816, 362216162/2809],
    ![459151/1369, 5495525/1369, 35816, 362216162/2809]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 7, 8, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 13 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5779, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2755⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_4_1096
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_8_41_2155
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_8_48_1930
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_14_85_2394
    · exact Checkpoint.MidJoinStockFreeRows.free_21_74_4330
    · exact Checkpoint.MidJoinStockFreeRows.free_21_113_3080
    · exact Checkpoint.MidJoinStockFreeRows.free_25_140_3403
    · exact Checkpoint.MidJoinStockFreeRows.free_41_150_5281
    · exact Checkpoint.MidJoinStockFreeRows.free_41_120_12477
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_76_210_8954
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [261701008, 341189021, 341626312, 343212877, 341490189, 341440659, 342758902, 341873686, 166176893, 166760033, 166774755, 166775386, 82086581, 85399035, 66322186, 77178426, 103422350, 103280909, 125956610, 100000000, 223449768], [1388381, 1012962, 1011762, 1007407, 1012135, 1012271, 1008653, 1011083, 2301444, 2291733, 2291488, 2291478, 4865536, 4668542, 6067133, 5188710, 3816060, 3822039, 3101748, 3960723, 1669047],
  ![118611605849760, 1619375513292, 201104791200, 5290113720], 144582885003063225⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 13, 13, 16, 14, 11, 11, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle109

namespace Lower6960.Stock6971RescueData.Middle109
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 10
  positive := by decide
  primeShape := ⟨0,2,1,13⟩
  bank i := ![bank245 39229, bank245 41270, bank245 43549, bank252 51200, bank252 56297, bank303 74910, bank315 95294, bank270 79976, bank332 112220, bank314 125722] i
  reserve i := ![0, 1, 2, 4, 6, 10, 16, 13, 20, 25] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 13

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank245 39229
    · exact Checkpoint.Stock6971Ranks.rank245 41270
    · exact Checkpoint.Stock6971Ranks.rank245 43549
    · exact Checkpoint.Stock6971Ranks.rank252 51200
    · exact Checkpoint.Stock6971Ranks.rank252 56297
    · exact Checkpoint.Stock6971Ranks.rank303 74910
    · exact Checkpoint.Stock6971Ranks.rank315 95294
    · exact Checkpoint.Stock6971Ranks.rank270 79976
    · exact Checkpoint.Stock6971Ranks.rank332 112220
    · exact Checkpoint.Stock6971Ranks.rank314 125722
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1991⟩
    · exact ⟨_, cover1992⟩
    · exact ⟨_, cover1993⟩
    · exact ⟨_, cover1994⟩
    · exact ⟨_, cover1995⟩
    · exact ⟨_, cover1996⟩
    · exact ⟨_, cover1998⟩
    · exact ⟨_, cover1997⟩
    · exact ⟨_, cover1999⟩
    · exact ⟨_, cover2000⟩

def price : EarlyPrice := ⟨2, 13, 9, 90/100, 80/100, ![636946374376, 70999730650, 7320815060, 563149735], 4612513716170956⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle109

namespace Lower6960.Stock6971Transfer.Saved109
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle109.price Lower6960.Stock6971RescueData.Middle109.price :=
  ⟨335, 4014, 256, 5419, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle109.plan Lower6960.Stock6971RescueData.Middle109.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v12, speedOrdWeight_v12]
    decide +kernel

def data : Case 2 13 13 :=
  ⟨Lower6960.Stock6971MainCases.Middle109.plan, Lower6960.Stock6971MainCases.Middle109.price, Lower6960.Stock6971MainCases.Middle109.valid, Lower6960.Stock6971MainCases.Middle109.priced, Lower6960.Stock6971MainCases.Middle109.sources,
   Lower6960.Stock6971RescueData.Middle109.plan, Lower6960.Stock6971RescueData.Middle109.price, Lower6960.Stock6971RescueData.Middle109.sources, Lower6960.Stock6971RescueData.Middle109.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved109


namespace Lower6960.Stock6971MainCases.Middle110
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 19
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 14, 13, 21, 18, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank24 1404, bank32 1683, bank44 1848, bank53 2196, bank62 2724, bank72 2320, bank84 3942, bank104 2782, bank137 3019, bank168 3916, bank125 11583, bank150 5281, bank198 7884, bank181 21723, bank212 8810, bank174 26788, bank169 29097] i
  head := src2756
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14876, 127051, 591950, 2219868],
    ![12303, 102743, 464461, 1724855],
    ![53398/9, 446608/9, 464288, 1724855],
    ![29433/8, 241933/8, 2190076/9, 889512],
    ![16211/9, 138526/9, 1262603/8, 4798233/8],
    ![18775/16, 313885/32, 304304/3, 379456],
    ![86808/121, 738248/121, 3314680/49, 12521592/49],
    ![86808/121, 738248/121, 3314680/49, 12521592/49],
    ![86808/121, 738248/121, 3314680/49, 12521592/49],
    ![63754/121, 1278561/242, 770661/16, 11238642/49],
    ![63754/121, 1278561/242, 770661/16, 2440456/13],
    ![63754/121, 633619/121, 770661/16, 34428676/225],
    ![63754/121, 633619/121, 770661/16, 22329032/147],
    ![675632/1681, 633619/121, 770661/16, 22329032/147],
    ![675632/1681, 7445632/1681, 3987155/98, 120449048/841],
    ![675632/1681, 5440328/1323, 24477812/675, 3329968/25],
    ![474397/1369, 5440328/1323, 24477812/675, 3329968/25],
    ![474397/1369, 10969609/2738, 179724/5, 351642340/2809],
    ![462882/1369, 10969609/2738, 179724/5, 351642340/2809],
    ![459151/1369, 10969609/2738, 179724/5, 351642340/2809]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 8, 0, 0, 0, 6, 0, 0, 0, 7, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 14 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5702, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2756⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_4_1096
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_53_2196
    · exact Checkpoint.MidJoinStockFreeRows.free_14_62_2724
    · exact Checkpoint.MidJoinStockFreeRows.free_13_72_2320
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_18_104_2782
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_30_168_3916
    · exact Checkpoint.MidJoinStockFreeRows.free_41_125_11583
    · exact Checkpoint.MidJoinStockFreeRows.free_41_150_5281
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_76_181_21723
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [261939154, 341116563, 341144819, 341682580, 340027131, 339521361, 147288481, 147223286, 147650649, 147775109, 147178201, 113894694, 69679481, 70300188, 89071748, 98001018, 101453735, 100000000, 100000000, 223539971], [1387161, 1013161, 1013083, 1011607, 1016151, 1017539, 2615970, 2617056, 2609939, 2607867, 2617806, 3448102, 5762419, 5711005, 4468989, 4045220, 3899273, 3960723, 3960723, 1668304],
  ![118659487406220, 1619277871504, 201185973900, 4811655520], 144243554056852101⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 10, 16, 15, 12, 11, 11, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle110

namespace Lower6960.Stock6971RescueData.Middle110
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,14⟩
  bank i := ![bank236 33087, bank255 41397, bank252 42950, bank251 46347, bank244 43607, bank269 57223, bank303 68431, bank270 63914, bank315 81362, bank347 120521, bank347 135167] i
  reserve i := ![0, 1, 2, 3, 3, 6, 10, 10, 13, 25, 32] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 14

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank236 33087
    · exact Checkpoint.Stock6971Ranks.rank255 41397
    · exact Checkpoint.Stock6971Ranks.rank252 42950
    · exact Checkpoint.Stock6971Ranks.rank251 46347
    · exact Checkpoint.Stock6971Ranks.rank244 43607
    · exact Checkpoint.Stock6971Ranks.rank269 57223
    · exact Checkpoint.Stock6971Ranks.rank303 68431
    · exact Checkpoint.Stock6971Ranks.rank270 63914
    · exact Checkpoint.Stock6971Ranks.rank315 81362
    · exact Checkpoint.Stock6971Ranks.rank347 120521
    · exact Checkpoint.Stock6971Ranks.rank347 135167
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2001⟩
    · exact ⟨_, cover2002⟩
    · exact ⟨_, cover2003⟩
    · exact ⟨_, cover2005⟩
    · exact ⟨_, cover2004⟩
    · exact ⟨_, cover2006⟩
    · exact ⟨_, cover2008⟩
    · exact ⟨_, cover2007⟩
    · exact ⟨_, cover2009⟩
    · exact ⟨_, cover2010⟩
    · exact ⟨_, cover2011⟩

def price : EarlyPrice := ⟨2, 14, 10, 90/100, 80/100, ![737474396008, 86712366453, 9362537184, 668764668], 3949697010283850⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle110

namespace Lower6960.Stock6971Transfer.Saved110
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle110.price Lower6960.Stock6971RescueData.Middle110.price :=
  ⟨335, 4006, 293, 4823, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle110.plan Lower6960.Stock6971RescueData.Middle110.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v12, speedOrdWeight_v12]
    decide +kernel

def data : Case 2 14 14 :=
  ⟨Lower6960.Stock6971MainCases.Middle110.plan, Lower6960.Stock6971MainCases.Middle110.price, Lower6960.Stock6971MainCases.Middle110.valid, Lower6960.Stock6971MainCases.Middle110.priced, Lower6960.Stock6971MainCases.Middle110.sources,
   Lower6960.Stock6971RescueData.Middle110.plan, Lower6960.Stock6971RescueData.Middle110.price, Lower6960.Stock6971RescueData.Middle110.sources, Lower6960.Stock6971RescueData.Middle110.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved110


namespace Lower6960.Stock6971MainCases.Middle111
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank24 1404, bank32 1683, bank41 2155, bank42 2862, bank48 1930, bank61 2044, bank84 3942, bank85 2394, bank74 4330, bank113 3080, bank140 3403, bank150 5281, bank121 11999, bank198 7884, bank212 8810, bank183 20877, bank174 26788, bank169 29097] i
  head := src2757
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 127081, 590755, 2272229],
    ![12303, 102050, 922685/2, 3403125/2],
    ![53398/9, 443605/9, 922685/2, 3403125/2],
    ![29433/8, 480555/16, 241682, 877500],
    ![16211/9, 61165/4, 2508651/16, 9466875/16],
    ![24292/27, 664475/81, 3019285/36, 1346875/4],
    ![73478/121, 790290/121, 3565089/49, 16098750/49],
    ![73478/121, 790290/121, 3565089/49, 603125/2],
    ![73478/121, 746855/121, 478549/7, 1642500/7],
    ![63754/121, 635931/121, 770661/16, 11086875/49],
    ![63754/121, 635931/121, 770661/16, 11086875/49],
    ![61324/121, 635931/121, 770661/16, 11086875/49],
    ![61324/121, 605525/121, 770661/16, 154000],
    ![61324/121, 605525/121, 770661/16, 154000],
    ![61324/121, 7393580/1681, 3987155/98, 27888961/196],
    ![671521/1681, 7393580/1681, 3987155/98, 27888961/196],
    ![671521/1681, 600340/147, 2701294/75, 131400],
    ![671521/1681, 21784525/5476, 179724/5, 3104644/25],
    ![954471/2738, 21784525/5476, 179724/5, 3104644/25],
    ![462882/1369, 21784525/5476, 179724/5, 3104644/25],
    ![459151/1369, 21784525/5476, 179724/5, 3104644/25]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 7, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 15 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5625, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2757⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_4_1096
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_8_41_2155
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_8_48_1930
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_14_85_2394
    · exact Checkpoint.MidJoinStockFreeRows.free_21_74_4330
    · exact Checkpoint.MidJoinStockFreeRows.free_21_113_3080
    · exact Checkpoint.MidJoinStockFreeRows.free_25_140_3403
    · exact Checkpoint.MidJoinStockFreeRows.free_41_150_5281
    · exact Checkpoint.MidJoinStockFreeRows.free_41_121_11999
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [258763612, 339238879, 338727720, 339254986, 337514555, 338518759, 338852278, 339179408, 168294376, 168699440, 168586567, 168329140, 81353571, 84522780, 72515807, 90245608, 104272541, 104306061, 125185301, 100000000, 223447201], [1403432, 1018315, 1019718, 1018270, 1023048, 1020291, 1019376, 1018478, 2266184, 2259439, 2261318, 2265605, 4909128, 4720653, 5534643, 4409704, 3782641, 3781475, 3123342, 3960723, 1669068],
  ![118610243234820, 1619378230484, 201102480900, 4711149310], 142727447794615661⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 13, 13, 15, 12, 10, 10, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle111

namespace Lower6960.Stock6971RescueData.Middle111
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,15⟩
  bank i := ![bank236 30024, bank244 35725, bank252 40676, bank245 38063, bank251 44172, bank245 40354, bank270 53712, bank302 65024, bank303 67734, bank332 93190, bank347 122556] i
  reserve i := ![0, 1, 3, 3, 4, 4, 8, 10, 13, 20, 32] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 15

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank236 30024
    · exact Checkpoint.Stock6971Ranks.rank244 35725
    · exact Checkpoint.Stock6971Ranks.rank252 40676
    · exact Checkpoint.Stock6971Ranks.rank245 38063
    · exact Checkpoint.Stock6971Ranks.rank251 44172
    · exact Checkpoint.Stock6971Ranks.rank245 40354
    · exact Checkpoint.Stock6971Ranks.rank270 53712
    · exact Checkpoint.Stock6971Ranks.rank302 65024
    · exact Checkpoint.Stock6971Ranks.rank303 67734
    · exact Checkpoint.Stock6971Ranks.rank332 93190
    · exact Checkpoint.Stock6971Ranks.rank347 122556
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2012⟩
    · exact ⟨_, cover2013⟩
    · exact ⟨_, cover2015⟩
    · exact ⟨_, cover2014⟩
    · exact ⟨_, cover2017⟩
    · exact ⟨_, cover2016⟩
    · exact ⟨_, cover2018⟩
    · exact ⟨_, cover2019⟩
    · exact ⟨_, cover2020⟩
    · exact ⟨_, cover2021⟩
    · exact ⟨_, cover2022⟩

def price : EarlyPrice := ⟨2, 15, 10, 90/100, 80/100, ![716430511440, 84228618108, 10031289840, 668764668], 3588224696972433⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle111

namespace Lower6960.Stock6971Transfer.Saved111
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle111.price Lower6960.Stock6971RescueData.Middle111.price :=
  ⟨335, 3978, 293, 4493, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle111.plan Lower6960.Stock6971RescueData.Middle111.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v12, speedOrdWeight_v12]
    decide +kernel

def data : Case 2 15 15 :=
  ⟨Lower6960.Stock6971MainCases.Middle111.plan, Lower6960.Stock6971MainCases.Middle111.price, Lower6960.Stock6971MainCases.Middle111.valid, Lower6960.Stock6971MainCases.Middle111.priced, Lower6960.Stock6971MainCases.Middle111.sources,
   Lower6960.Stock6971RescueData.Middle111.plan, Lower6960.Stock6971RescueData.Middle111.price, Lower6960.Stock6971RescueData.Middle111.sources, Lower6960.Stock6971RescueData.Middle111.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved111

end PackedOriginalSource

/- Transported from Checkpoint.MidJoinStockVariants14. -/
section PackedOriginalSource

















































set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Lower6960.Stock6971MainCases.Middle112
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 20
  reserve i := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 21, 14, 21, 21, 25, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank24 1404, bank32 1683, bank41 2155, bank42 2862, bank48 1930, bank61 2044, bank84 3942, bank85 2394, bank74 4330, bank113 3080, bank140 3403, bank150 5281, bank121 11999, bank198 7884, bank212 8810, bank183 20877, bank174 26788, bank169 29097] i
  head := src2758
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  historyValues := [![14548, 126856, 589555, 2262854],
    ![12303, 101375, 458305, 1678875],
    ![53398/9, 440680/9, 458305, 1678875],
    ![29433/8, 238665/8, 720196/3, 865800],
    ![16211/9, 45580/3, 1246263/8, 4670325/8],
    ![24292/27, 660500/81, 1500605/18, 1993375/6],
    ![73478/121, 786240/121, 3547014/49, 8191044/25],
    ![73478/121, 786240/121, 3547014/49, 892625/3],
    ![73478/121, 741530/121, 67882, 1620600/7],
    ![63754/121, 1265337/242, 770661/16, 10939050/49],
    ![63754/121, 1265337/242, 770661/16, 10939050/49],
    ![61324/121, 1265337/242, 770661/16, 10939050/49],
    ![61324/121, 601250/121, 770661/16, 455840/3],
    ![61324/121, 601250/121, 770661/16, 455840/3],
    ![61324/121, 7342880/1681, 3987155/98, 27888961/196],
    ![671521/1681, 7342880/1681, 3987155/98, 27888961/196],
    ![671521/1681, 255560/63, 8049932/225, 129648],
    ![671521/1681, 10816925/2738, 8049932/225, 3104644/25],
    ![954471/2738, 10816925/2738, 8049932/225, 3104644/25],
    ![462882/1369, 10816925/2738, 8049932/225, 3104644/25],
    ![459151/1369, 10816925/2738, 8049932/225, 3104644/25]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 7, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 0, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 16 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5550, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2758⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_4_1096
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_8_41_2155
    · exact Checkpoint.MidJoinStockFreeRows.free_10_42_2862
    · exact Checkpoint.MidJoinStockFreeRows.free_8_48_1930
    · exact Checkpoint.MidJoinStockFreeRows.free_10_61_2044
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_14_85_2394
    · exact Checkpoint.MidJoinStockFreeRows.free_21_74_4330
    · exact Checkpoint.MidJoinStockFreeRows.free_21_113_3080
    · exact Checkpoint.MidJoinStockFreeRows.free_25_140_3403
    · exact Checkpoint.MidJoinStockFreeRows.free_41_150_5281
    · exact Checkpoint.MidJoinStockFreeRows.free_41_121_11999
    · exact Checkpoint.MidJoinStockFreeRows.free_65_198_7884
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_183_20877
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [257333062, 337181060, 336004369, 336741499, 336916566, 336411906, 336906862, 335970315, 166673743, 166697715, 167188636, 167139984, 70496896, 83794317, 72423544, 77178426, 102348147, 102432460, 125035338, 100000000, 223206248], [1410761, 1023963, 1027193, 1025169, 1024689, 1026074, 1024716, 1027286, 2293170, 2292771, 2284596, 2285406, 5695347, 4763975, 5541988, 5188710, 3861467, 3857903, 3127541, 3960723, 1671052],
  ![118482340563360, 1619640087712, 200885623200, 5290113720], 141642812263509745⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 15, 13, 15, 14, 11, 11, 9, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle112

namespace Lower6960.Stock6971RescueData.Middle112
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,16⟩
  bank i := ![bank236 27107, bank245 30952, bank252 35406, bank252 36802, bank252 38329, bank245 36291, bank270 48484, bank302 59160, bank303 61113, bank332 84326, bank347 110524] i
  reserve i := ![0, 1, 2, 3, 4, 4, 8, 10, 13, 20, 32] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 16

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank236 27107
    · exact Checkpoint.Stock6971Ranks.rank245 30952
    · exact Checkpoint.Stock6971Ranks.rank252 35406
    · exact Checkpoint.Stock6971Ranks.rank252 36802
    · exact Checkpoint.Stock6971Ranks.rank252 38329
    · exact Checkpoint.Stock6971Ranks.rank245 36291
    · exact Checkpoint.Stock6971Ranks.rank270 48484
    · exact Checkpoint.Stock6971Ranks.rank302 59160
    · exact Checkpoint.Stock6971Ranks.rank303 61113
    · exact Checkpoint.Stock6971Ranks.rank332 84326
    · exact Checkpoint.Stock6971Ranks.rank347 110524
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2023⟩
    · exact ⟨_, cover2024⟩
    · exact ⟨_, cover2025⟩
    · exact ⟨_, cover2026⟩
    · exact ⟨_, cover2028⟩
    · exact ⟨_, cover2027⟩
    · exact ⟨_, cover2029⟩
    · exact ⟨_, cover2030⟩
    · exact ⟨_, cover2031⟩
    · exact ⟨_, cover2032⟩
    · exact ⟨_, cover2033⟩

def price : EarlyPrice := ⟨2, 16, 10, 90/100, 80/100, ![689167538944, 81970519380, 10700042496, 668764668], 3340133900334840⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle112

namespace Lower6960.Stock6971Transfer.Saved112
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle112.price Lower6960.Stock6971RescueData.Middle112.price :=
  ⟨335, 3950, 293, 4181, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle112.plan Lower6960.Stock6971RescueData.Middle112.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v12, speedOrdWeight_v12]
    decide +kernel

def data : Case 2 16 16 :=
  ⟨Lower6960.Stock6971MainCases.Middle112.plan, Lower6960.Stock6971MainCases.Middle112.price, Lower6960.Stock6971MainCases.Middle112.valid, Lower6960.Stock6971MainCases.Middle112.priced, Lower6960.Stock6971MainCases.Middle112.sources,
   Lower6960.Stock6971RescueData.Middle112.plan, Lower6960.Stock6971RescueData.Middle112.price, Lower6960.Stock6971RescueData.Middle112.sources, Lower6960.Stock6971RescueData.Middle112.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved112


namespace Lower6960.Stock6971MainCases.Middle113
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 21
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 10, 14, 14, 21, 21, 21, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank24 1404, bank30 1501, bank40 1714, bank50 1914, bank54 2149, bank62 2724, bank82 2422, bank84 3942, bank74 4330, bank116 3050, bank110 3137, bank168 3916, bank125 11583, bank153 5200, bank199 7608, bank181 21723, bank212 8810, bank174 26788, bank169 29097] i
  head := src2759
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  historyValues := [![14899, 126432, 586118, 2173732],
    ![12303, 100700, 910535/2, 3312375/2],
    ![53398/9, 437755/9, 910535/2, 3312375/2],
    ![29433/8, 474105/16, 715346/3, 854100],
    ![63824/25, 102499/5, 313709/2, 2253001/4],
    ![72196/49, 581555/49, 2620783/25, 375366],
    ![81680/81, 217960/27, 81803, 582175/2],
    ![89110/121, 721205/121, 466954/7, 1680825/7],
    ![89110/121, 721205/121, 466954/7, 1680825/7],
    ![89110/121, 721205/121, 466954/7, 5866084/25],
    ![63754/121, 254770/49, 770661/16, 10791225/49],
    ![61324/121, 254770/49, 770661/16, 10791225/49],
    ![61324/121, 602100/121, 770661/16, 445300/3],
    ![61324/121, 2369925/484, 1540267/32, 445300/3],
    ![61324/121, 2369925/484, 1540267/32, 7146700/49],
    ![675632/1681, 2369925/484, 1540267/32, 7146700/49],
    ![675632/1681, 7346600/1681, 1999400/49, 6760000/49],
    ![675632/1681, 1792990/441, 2690978/75, 370256/3],
    ![474397/1369, 1792990/441, 2690978/75, 370256/3],
    ![474397/1369, 21483175/5476, 96473615/2704, 370256/3],
    ![462882/1369, 21483175/5476, 96473615/2704, 370256/3],
    ![459151/1369, 21483175/5476, 96473615/2704, 370256/3]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 7, 8, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 17 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5475, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2759⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_4_1096
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_4_30_1501
    · exact Checkpoint.MidJoinStockFreeRows.free_6_40_1714
    · exact Checkpoint.MidJoinStockFreeRows.free_8_50_1914
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_14_62_2724
    · exact Checkpoint.MidJoinStockFreeRows.free_14_82_2422
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_21_74_4330
    · exact Checkpoint.MidJoinStockFreeRows.free_21_116_3050
    · exact Checkpoint.MidJoinStockFreeRows.free_21_110_3137
    · exact Checkpoint.MidJoinStockFreeRows.free_30_168_3916
    · exact Checkpoint.MidJoinStockFreeRows.free_41_125_11583
    · exact Checkpoint.MidJoinStockFreeRows.free_41_153_5200
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_181_21723
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [257324149, 334603366, 335761934, 334961960, 335691360, 333549253, 334702775, 165881465, 166211283, 163411391, 160886776, 161032276, 94700938, 112102856, 69956224, 65970644, 70609117, 94670181, 99749563, 100000000, 100000000, 233740661], [1410807, 1031038, 1027858, 1030054, 1028052, 1033932, 1030765, 2306363, 2300871, 2347494, 2389534, 2387111, 4184714, 3510400, 5738385, 6099039, 5686415, 4186244, 3971309, 3960723, 3960723, 1584307],
  ![124074217672020, 1608209821084, 210366594900, 5797545360], 143158009827392725⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 7, 7, 7, 7, 7, 11, 10, 15, 16, 15, 12, 11, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle113

namespace Lower6960.Stock6971RescueData.Middle113
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,17⟩
  bank i := ![bank245 26666, bank245 27882, bank245 29236, bank245 30751, bank245 32462, bank252 37512, bank270 43576, bank303 50738, bank303 54890, bank332 76023, bank347 99208] i
  reserve i := ![0, 1, 2, 3, 4, 6, 8, 10, 13, 20, 32] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 17

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank245 26666
    · exact Checkpoint.Stock6971Ranks.rank245 27882
    · exact Checkpoint.Stock6971Ranks.rank245 29236
    · exact Checkpoint.Stock6971Ranks.rank245 30751
    · exact Checkpoint.Stock6971Ranks.rank245 32462
    · exact Checkpoint.Stock6971Ranks.rank252 37512
    · exact Checkpoint.Stock6971Ranks.rank270 43576
    · exact Checkpoint.Stock6971Ranks.rank303 50738
    · exact Checkpoint.Stock6971Ranks.rank303 54890
    · exact Checkpoint.Stock6971Ranks.rank332 76023
    · exact Checkpoint.Stock6971Ranks.rank347 99208
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2034⟩
    · exact ⟨_, cover2035⟩
    · exact ⟨_, cover2036⟩
    · exact ⟨_, cover2037⟩
    · exact ⟨_, cover2038⟩
    · exact ⟨_, cover2039⟩
    · exact ⟨_, cover2040⟩
    · exact ⟨_, cover2041⟩
    · exact ⟨_, cover2042⟩
    · exact ⟨_, cover2043⟩
    · exact ⟨_, cover2044⟩

def price : EarlyPrice := ⟨2, 17, 10, 90/100, 80/100, ![657269964568, 79991456082, 11368793436, 668764668], 3623822284237927⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle113

namespace Lower6960.Stock6971Transfer.Saved113
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle113.price Lower6960.Stock6971RescueData.Middle113.price :=
  ⟨335, 3923, 293, 3890, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle113.plan Lower6960.Stock6971RescueData.Middle113.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v12, speedOrdWeight_v12]
    decide +kernel

def data : Case 2 17 17 :=
  ⟨Lower6960.Stock6971MainCases.Middle113.plan, Lower6960.Stock6971MainCases.Middle113.price, Lower6960.Stock6971MainCases.Middle113.valid, Lower6960.Stock6971MainCases.Middle113.priced, Lower6960.Stock6971MainCases.Middle113.sources,
   Lower6960.Stock6971RescueData.Middle113.plan, Lower6960.Stock6971RescueData.Middle113.price, Lower6960.Stock6971RescueData.Middle113.sources, Lower6960.Stock6971RescueData.Middle113.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved113


namespace Lower6960.Stock6971MainCases.Middle114
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 18
  reserve i := ![0, 1, 2, 3, 5, 7, 10, 16, 21, 17, 21, 30, 41, 41, 65, 76, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank24 1404, bank32 1683, bank44 1848, bank54 2149, bank74 2799, bank84 3942, bank98 2688, bank137 3019, bank168 3916, bank126 11206, bank153 5200, bank199 7608, bank185 19986, bank212 8810, bank175 25973, bank169 29097] i
  head := src2760
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  historyValues := [![14984, 126323, 588416, 2176071],
    ![12303, 100043, 452311, 1634105],
    ![53398/9, 434908/9, 452311, 1634105],
    ![29433/8, 235483/8, 2131876/9, 842712],
    ![16211/9, 135001/9, 1230353/8, 4545783/8],
    ![18775/16, 305635/32, 304304/3, 379456],
    ![89110/121, 716460/121, 463888/7, 1658414/7],
    ![89110/121, 716460/121, 116003/2, 870489/4],
    ![63754/121, 760076/147, 770661/16, 10647342/49],
    ![63754/121, 760076/147, 770661/16, 200704],
    ![63754/121, 614419/121, 770661/16, 32617276/225],
    ![63754/121, 614419/121, 770661/16, 21154232/147],
    ![1355575/3362, 614419/121, 770661/16, 21154232/147],
    ![1355575/3362, 7295792/1681, 1999400/49, 6760000/49],
    ![1355575/3362, 1780580/441, 4332756/121, 27398944/225],
    ![480830/1369, 1780580/441, 4332756/121, 27398944/225],
    ![480830/1369, 10668259/2738, 3685465/104, 27398944/225],
    ![929061/2738, 10668259/2738, 3685465/104, 27398944/225],
    ![459151/1369, 10668259/2738, 3685465/104, 27398944/225]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 5, 5, 0, 1, 7, 8, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 18 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 5402, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2760⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_4_1096
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_24_1404
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_16_74_2799
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_17_98_2688
    · exact Checkpoint.MidJoinStockFreeRows.free_21_137_3019
    · exact Checkpoint.MidJoinStockFreeRows.free_30_168_3916
    · exact Checkpoint.MidJoinStockFreeRows.free_41_126_11206
    · exact Checkpoint.MidJoinStockFreeRows.free_41_153_5200
    · exact Checkpoint.MidJoinStockFreeRows.free_65_199_7608
    · exact Checkpoint.MidJoinStockFreeRows.free_76_185_19986
    · exact Checkpoint.MidJoinStockFreeRows.free_76_212_8810
    · exact Checkpoint.MidJoinStockFreeRows.free_76_175_25973
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [257020734, 332883294, 335134975, 333149596, 332571944, 333193919, 153760756, 153553789, 153521054, 153410196, 111163540, 69894504, 69720100, 70365464, 101419491, 101477070, 100000000, 100000000, 233626203], [1412361, 1035759, 1029579, 1035029, 1036614, 1034907, 2508195, 2511641, 2512186, 2514032, 3543058, 5743297, 5758733, 5705809, 3900721, 3898287, 3960723, 3960723, 1585250],
  ![124013461076460, 1608333973452, 210263582700, 5817318060], 142694031167600982⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 7, 7, 7, 7, 10, 15, 16, 15, 11, 11, 11, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle114

namespace Lower6960.Stock6971RescueData.Middle114
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,18⟩
  bank i := ![bank236 21842, bank245 25059, bank245 26202, bank252 29839, bank252 30948, bank245 28917, bank270 39053, bank303 45637, bank303 49146, bank347 88754, bank332 84978] i
  reserve i := ![0, 1, 2, 3, 4, 4, 8, 10, 13, 32, 32] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 18

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank236 21842
    · exact Checkpoint.Stock6971Ranks.rank245 25059
    · exact Checkpoint.Stock6971Ranks.rank245 26202
    · exact Checkpoint.Stock6971Ranks.rank252 29839
    · exact Checkpoint.Stock6971Ranks.rank252 30948
    · exact Checkpoint.Stock6971Ranks.rank245 28917
    · exact Checkpoint.Stock6971Ranks.rank270 39053
    · exact Checkpoint.Stock6971Ranks.rank303 45637
    · exact Checkpoint.Stock6971Ranks.rank303 49146
    · exact Checkpoint.Stock6971Ranks.rank347 88754
    · exact Checkpoint.Stock6971Ranks.rank332 84978
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover2045⟩
    · exact ⟨_, cover2046⟩
    · exact ⟨_, cover2047⟩
    · exact ⟨_, cover2048⟩
    · exact ⟨_, cover2050⟩
    · exact ⟨_, cover2049⟩
    · exact ⟨_, cover2051⟩
    · exact ⟨_, cover2052⟩
    · exact ⟨_, cover2053⟩
    · exact ⟨_, cover2055⟩
    · exact ⟨_, cover2054⟩

def price : EarlyPrice := ⟨2, 18, 10, 85/100, 80/100, ![622599280798, 78348340248, 12037546092, 668764668], 2835945369563537⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle114

namespace Lower6960.Stock6971Transfer.Saved114
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle114.price Lower6960.Stock6971RescueData.Middle114.price :=
  ⟨335, 3896, 246, 3363, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle114.plan Lower6960.Stock6971RescueData.Middle114.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v12, speedOrdWeight_v12]
    decide +kernel

def data : Case 2 18 18 :=
  ⟨Lower6960.Stock6971MainCases.Middle114.plan, Lower6960.Stock6971MainCases.Middle114.price, Lower6960.Stock6971MainCases.Middle114.valid, Lower6960.Stock6971MainCases.Middle114.priced, Lower6960.Stock6971MainCases.Middle114.sources,
   Lower6960.Stock6971RescueData.Middle114.plan, Lower6960.Stock6971RescueData.Middle114.price, Lower6960.Stock6971RescueData.Middle114.sources, Lower6960.Stock6971RescueData.Middle114.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved114


namespace Lower6960.Stock6971MainCases.Middle115
open Lower6960.Stock6971Main
open Research6969.TransitionBanks
open Checkpoint.Stock6971Physical

def plan : Plan where
  last := 17
  reserve i := ![0, 1, 2, 3, 4, 5, 7, 10, 16, 21, 20, 30, 41, 41, 76, 76, 76, 76] i
  bank i := ![bank4 1096, bank9 1210, bank17 1319, bank23 1429, bank26 1570, bank32 1683, bank44 1848, bank54 2149, bank74 2799, bank84 3942, bank112 2964, bank108 5498, bank120 12477, bank150 5281, bank210 8954, bank181 21723, bank174 26788, bank169 29097] i
  head := src2743
  introIndices := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  historyValues := [![14801, 130330, 608327, 2374494],
    ![12303, 112337, 507634, 2047320],
    ![53398/9, 488182/9, 464288, 1739761],
    ![3599, 263593/8, 2389108/9, 1074608],
    ![60658/25, 564692/25, 321551/2, 664110],
    ![16211/9, 33567/2, 321551/2, 664110],
    ![18775/16, 10725, 304304/3, 379456],
    ![89110/121, 805250/121, 521260/7, 4618201/16],
    ![89110/121, 805250/121, 130147/2, 263106],
    ![63754/121, 1371303/242, 1264336/25, 3884841/16],
    ![63754/121, 1371303/242, 1264336/25, 8785296/49],
    ![24521/50, 416401/75, 1264336/25, 8785296/49],
    ![667406/1681, 416401/75, 1264336/25, 8785296/49],
    ![667406/1681, 8166248/1681, 36747088/841, 27888961/169],
    ![667406/1681, 5980135/1369, 107607416/2809, 11783464/81],
    ![474397/1369, 5980135/1369, 107607416/2809, 11783464/81],
    ![462882/1369, 5980135/1369, 107607416/2809, 11783464/81],
    ![459151/1369, 5980135/1369, 107607416/2809, 11783464/81]]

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
  · exact Checkpoint.Stock6971Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 3, 0, 0, 5, 5, 0, 0, 7, 7, 0, 0, 0, 6, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 13, 12, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2433 (Band.middle).last Stock6971Helper.helperBank 128491 2 1 256983 := by
  refine ⟨?_, Checkpoint.Stock6971Ranks.rank154 6768, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2743⟩⟩
  · intro i; fin_cases i
    · exact Checkpoint.MidJoinStockFreeRows.free_0_4_1096
    · exact Checkpoint.MidJoinStockFreeRows.free_1_9_1210
    · exact Checkpoint.MidJoinStockFreeRows.free_2_17_1319
    · exact Checkpoint.MidJoinStockFreeRows.free_3_23_1429
    · exact Checkpoint.MidJoinStockFreeRows.free_4_26_1570
    · exact Checkpoint.MidJoinStockFreeRows.free_5_32_1683
    · exact Checkpoint.MidJoinStockFreeRows.free_7_44_1848
    · exact Checkpoint.MidJoinStockFreeRows.free_10_54_2149
    · exact Checkpoint.MidJoinStockFreeRows.free_16_74_2799
    · exact Checkpoint.MidJoinStockFreeRows.free_21_84_3942
    · exact Checkpoint.MidJoinStockFreeRows.free_20_112_2964
    · exact Checkpoint.MidJoinStockFreeRows.free_30_108_5498
    · exact Checkpoint.MidJoinStockFreeRows.free_41_120_12477
    · exact Checkpoint.MidJoinStockFreeRows.free_41_150_5281
    · exact Checkpoint.MidJoinStockFreeRows.free_76_210_8954
    · exact Checkpoint.MidJoinStockFreeRows.free_76_181_21723
    · exact Checkpoint.MidJoinStockFreeRows.free_76_174_26788
    · exact Checkpoint.MidJoinStockFreeRows.free_76_169_29097
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨50/100, 60/100, [282047418, 366604032, 367389972, 366835848, 366362383, 367250716, 367115638, 156881649, 157144991, 157199284, 115270357, 87300349, 86969492, 91277614, 115567675, 131707753, 100000000, 226855144], [1284134, 943203, 941045, 942566, 943866, 941428, 941798, 2456226, 2451841, 2450937, 3400931, 4558453, 4575162, 4357583, 3392607, 2956277, 3960723, 1641006],
  ![120419247538080, 1615680945116, 204169629600, 5183200890], 157788531559993294⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Stock6971Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4, 3, 3, 3, 3, 3, 3, 7, 7, 7, 9, 12, 12, 12, 9, 8, 11, 5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Stock6971MainCases.Middle115

namespace Lower6960.Stock6971RescueData.Middle115
open Checkpoint.Stock6971Physical
open Research6969.TransitionBanks
open Lower6960.Stock6971Rescue
open Lower6960.Stock6971Main (Band)

def plan : Plan where
  count := 11
  positive := by decide
  primeShape := ⟨0,2,1,1⟩
  bank i := ![bank245 84533, bank245 89172, bank245 94349, bank251 105447, bank252 110668, bank252 122234, bank270 152484, bank303 161404, bank315 191357, bank315 205621, bank302 177211] i
  reserve i := ![0, 1, 2, 3, 4, 6, 10, 10, 13, 16, 13] i
  reserve_zero := by decide +kernel
  reserve_small := by intro i; fin_cases i <;> decide +kernel
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide +kernel
  initial_small := by intro k; fin_cases k <;> decide +kernel
  degree := 2
  slopeFloor := 1
  physicalFloor := 256983
  seedFloor := 1

theorem sources : plan.Sources 2433 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact Checkpoint.Stock6971Ranks.rank245 84533
    · exact Checkpoint.Stock6971Ranks.rank245 89172
    · exact Checkpoint.Stock6971Ranks.rank245 94349
    · exact Checkpoint.Stock6971Ranks.rank251 105447
    · exact Checkpoint.Stock6971Ranks.rank252 110668
    · exact Checkpoint.Stock6971Ranks.rank252 122234
    · exact Checkpoint.Stock6971Ranks.rank270 152484
    · exact Checkpoint.Stock6971Ranks.rank303 161404
    · exact Checkpoint.Stock6971Ranks.rank315 191357
    · exact Checkpoint.Stock6971Ranks.rank315 205621
    · exact Checkpoint.Stock6971Ranks.rank302 177211
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · intro i; unfold HelperSource.WidthGuard; fin_cases i <;> decide +kernel
  · intro i; fin_cases i
    · exact ⟨_, cover1862⟩
    · exact ⟨_, cover1863⟩
    · exact ⟨_, cover1864⟩
    · exact ⟨_, cover1865⟩
    · exact ⟨_, cover1866⟩
    · exact ⟨_, cover1867⟩
    · exact ⟨_, cover1868⟩
    · exact ⟨_, cover1869⟩
    · exact ⟨_, cover1871⟩
    · exact ⟨_, cover1872⟩
    · exact ⟨_, cover1870⟩

def price : EarlyPrice := ⟨2, 1, 10, 100/100, 80/100, ![80134616120, 81819992543, 463377080, 463380647], 9245636166490055⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Stock6971RescueData.Middle115

namespace Lower6960.Stock6971Transfer.Saved115
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Stock6971MainCases.Middle115.price Lower6960.Stock6971RescueData.Middle115.price :=
  ⟨335, 4368, 386, 12165, false⟩

theorem budget_checked : budget.Valid Lower6960.Stock6971MainCases.Middle115.plan Lower6960.Stock6971RescueData.Middle115.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · decide
  · rw [Budget.extra, Budget.adjust]
    simp only [speedSeedWeight_v12, speedOrdWeight_v12]
    decide +kernel

def data : Case 2 1 1 :=
  ⟨Lower6960.Stock6971MainCases.Middle115.plan, Lower6960.Stock6971MainCases.Middle115.price, Lower6960.Stock6971MainCases.Middle115.valid, Lower6960.Stock6971MainCases.Middle115.priced, Lower6960.Stock6971MainCases.Middle115.sources,
   Lower6960.Stock6971RescueData.Middle115.plan, Lower6960.Stock6971RescueData.Middle115.price, Lower6960.Stock6971RescueData.Middle115.sources, Lower6960.Stock6971RescueData.Middle115.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Stock6971Transfer.Saved115

end PackedOriginalSource
