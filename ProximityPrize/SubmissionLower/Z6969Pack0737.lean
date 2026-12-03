import ProximityPrize.SubmissionLower.Z6969CoverFast
import ProximityPrize.SubmissionLower.Z6969Pack0642
import ProximityPrize.SubmissionLower.Z6969Pack0560
import ProximityPrize.SubmissionLower.Z6969FastCeil
import ProximityPrize.SubmissionLower.Z6969Pack0731
import ProximityPrize.SubmissionLower.Z6969Pack0558
import ProximityPrize.SubmissionLower.Z6969Pack0559
import ProximityPrize.SubmissionLower.Z6969Pack0590
import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.R6966ProofOdeSurfaceBridge
import ProximityPrize.SubmissionLower.Z6969FastHist
import ProximityPrize.SubmissionLower.Z6969FastPrice
import ProximityPrize.SubmissionLower.Z6969Pack0632
import ProximityPrize.SubmissionLower.Z6969Pack0725
import ProximityPrize.SubmissionLower.Z6969Pack0726
import ProximityPrize.SubmissionLower.Z6969Pack0727
import ProximityPrize.SubmissionLower.Z6969Pack0728
import ProximityPrize.SubmissionLower.Z6969Pack0729
import ProximityPrize.SubmissionLower.Z6969Pack0730
import ProximityPrize.SubmissionLower.Z6969Pack0720
import ProximityPrize.SubmissionLower.Z6969Pack0724

section ZMerged_Z6969Pack0732
set_option Elab.async false

-- merged module Z6969Pack0732
section Merged_Z6969Pack0732

-- Source: Research6969.PrefixMainDataMiddle98
section Z6969Source1832
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.Middle98
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 3, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1, 1, 13, 0, 1, 0, 0, 0, 0, 3, 20, 20, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2434 (Band.middle).last Prefix6969MiddleHelper.helperBank 128491 2 2 256983 := by
  refine ⟨?_, rank154 6682, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2744⟩⟩
  · intro i; fin_cases i
    · exact free1_1
    · exact free8_1
    · exact free14_1
    · exact free21_1
    · exact free30_3
    · exact free41_1
    · exact free42_6
    · exact free48_1
    · exact free58_1
    · exact free73_1
    · exact free82_1
    · exact free74_5
    · exact free111_1
    · exact free140_1
    · exact free145_1
    · exact free119_1
    · exact free198_1
    · exact free208_1
    · exact free181_1
    · exact free174_1
    · exact free169_1
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [273797776, 361774598, 361252498, 362222808, 361525171, 362313791, 362219968, 360452931, 159996443, 160297803, 160575178, 160052944, 70418531, 83022269, 73845132, 77450754, 112601354, 112501521, 131501682, 100000000, 226394258], [1326402, 956458, 957892, 955228, 957143, 954978, 955236, 960086, 2404359, 2399341, 2394722, 2403419, 5701585, 4809890, 5428830, 5169873, 3493069, 3496540, 2960802, 3960723, 1644801],
  ![120174600031560, 1616180795752, 203754832200, 5270909160], 156001415499648092⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4,3,3,3,3,3,3,3,7,7,7,7,15,13,15,14,10,10,8,11,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.Middle98
end Z6969Source1832

-- Source: Research6969.PhysicalChecks117
section Z6969Source1833
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src1872 : Request := ⟨⟨⟨3950,5512,1189,205621⟩,1848744952463360,25255771038451⟩,16,2,1,256983,1⟩
theorem cover1872 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1872) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1873 : Request := ⟨⟨⟨1750,2442,518,80507⟩,158964379549696,962176592398⟩,0,2,1,256983,2⟩
theorem cover1873 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1873) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1874 : Request := ⟨⟨⟨1750,2442,518,84897⟩,158964379549696,962176592398⟩,1,2,1,256983,2⟩
theorem cover1874 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1874) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1875 : Request := ⟨⟨⟨1750,2442,518,89793⟩,158964379549696,962176592398⟩,2,2,1,256983,2⟩
theorem cover1875 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1875) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1876 : Request := ⟨⟨⟨1750,2442,527,95498⟩,161065121873920,975196209190⟩,3,2,1,256983,2⟩
theorem cover1876 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1876) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1877 : Request := ⟨⟨⟨1750,2442,527,101769⟩,161065121873920,975196209190⟩,4,2,1,256983,2⟩
theorem cover1877 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1877) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1878 : Request := ⟨⟨⟨2100,2930,622,116384⟩,274699477319680,1994139134137⟩,6,2,1,256983,2⟩
theorem cover1878 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1878) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1879 : Request := ⟨⟨⟨2600,3628,783,133992⟩,527755772952576,4745819470168⟩,8,2,1,256983,2⟩
theorem cover1879 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1879) 2579 2434 [2435, 2440, 2454, 2490, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1880 : Request := ⟨⟨⟨3200,4465,947,154190⟩,970564165959680,10735676910569⟩,10,2,1,256983,2⟩
theorem cover1880 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1880) 2579 2434 [2435, 2441, 2456, 2496, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1881 : Request := ⟨⟨⟨3200,4465,963,168969⟩,983050615259136,10877088344236⟩,13,2,1,256983,2⟩
theorem cover1881 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1881) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1882 : Request := ⟨⟨⟨3950,5512,1169,196413⟩,1824966114017280,24923274283249⟩,16,2,1,256983,2⟩
theorem cover1882 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1882) 2579 2434 [2435, 2440, 2454, 2491, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1883 : Request := ⟨⟨⟨4800,6698,1421,230893⟩,3274891856707584,54342858960622⟩,20,2,1,256983,2⟩
theorem cover1883 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1883) 2579 2434 [2435, 2440, 2454, 2490, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1884 : Request := ⟨⟨⟨1450,2023,436,71151⟩,91566841790464,459151377566⟩,0,2,1,256983,3⟩
theorem cover1884 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1884) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1885 : Request := ⟨⟨⟨1450,2023,429,76671⟩,90444517867520,453391020534⟩,1,2,1,256983,3⟩
theorem cover1885 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1885) 2579 2434 [2436, 2444, 2466, 2526, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1886 : Request := ⟨⟨⟨1450,2023,436,82785⟩,91566841790464,459151377566⟩,2,2,1,256983,3⟩
theorem cover1886 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1886) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1887 : Request := ⟨⟨⟨1750,2442,527,96810⟩,161065121873920,975196209190⟩,4,2,1,256983,3⟩
theorem cover1887 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1887) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source1833

-- Source: Research6969.PrefixRescueDataMiddle98
section Z6969Source1834
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.Middle98
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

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

theorem sources : plan.Sources 2434 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank244 80507
    · exact rank244 84897
    · exact rank244 89793
    · exact rank245 95498
    · exact rank245 101769
    · exact rank251 116384
    · exact rank270 133992
    · exact rank302 154190
    · exact rank303 168969
    · exact rank314 196413
    · exact rank331 230893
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

def price : EarlyPrice := ⟨2, 2, 10, 100/100, 80/100, ![179966316348, 94097396411, 1107578556, 553796383], 8983460271506019⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.Middle98
end Z6969Source1834

-- Source: Research6969.PrefixMiddleSaved98
section Z6969Source1835
set_option autoImplicit true
namespace Lower6960.Prefix6969MiddleTransfer.Saved98
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Prefix6969MainCases.Middle98.price Lower6960.Prefix6969RescueData.Middle98.price :=
  ⟨335, 4318, 386, 11130, false⟩

theorem budget_checked : budget.Valid Lower6960.Prefix6969MainCases.Middle98.plan Lower6960.Prefix6969RescueData.Middle98.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · intro yes
    cases yes
  · rw [Budget.extra, Budget.adjust]
    rw [Research6969.JointRouted.seedWeight_eq, Research6969.JointRouted.ordWeight_eq 133650 _ (by norm_num)]; decide +kernel

def data : Case 2 2 2 :=
  ⟨Lower6960.Prefix6969MainCases.Middle98.plan, Lower6960.Prefix6969MainCases.Middle98.price, Lower6960.Prefix6969MainCases.Middle98.valid, Lower6960.Prefix6969MainCases.Middle98.priced, Lower6960.Prefix6969MainCases.Middle98.sources,
   Lower6960.Prefix6969RescueData.Middle98.plan, Lower6960.Prefix6969RescueData.Middle98.price, Lower6960.Prefix6969RescueData.Middle98.sources, Lower6960.Prefix6969RescueData.Middle98.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Prefix6969MiddleTransfer.Saved98
end Z6969Source1835

-- Source: Research6969.PrefixMainDataMiddle99
section Z6969Source1836
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.Middle99
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 3, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1, 1, 13, 0, 1, 0, 0, 0, 0, 3, 20, 20, 0, 3, 24, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2434 (Band.middle).last Prefix6969MiddleHelper.helperBank 128491 2 3 256983 := by
  refine ⟨?_, rank154 6596, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2745⟩⟩
  · intro i; fin_cases i
    · exact free1_1
    · exact free8_1
    · exact free14_1
    · exact free21_1
    · exact free31_3
    · exact free41_1
    · exact free42_6
    · exact free48_1
    · exact free58_1
    · exact free73_1
    · exact free82_1
    · exact free74_5
    · exact free111_1
    · exact free140_1
    · exact free145_1
    · exact free119_1
    · exact free199_1
    · exact free209_1
    · exact free181_1
    · exact free174_1
    · exact free169_1
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [272344254, 358725311, 359813645, 359184664, 359711941, 359170423, 360245536, 358607008, 163842506, 164274426, 164256911, 164260305, 61731104, 82308138, 73521917, 77178426, 112154437, 112061691, 131014171, 100000000, 226013418], [1333849, 964828, 961841, 963567, 962120, 963606, 960655, 965153, 2340315, 2333123, 2333415, 2333358, 6529730, 4852360, 5454558, 5188710, 3508607, 3511831, 2971507, 3960723, 1647937],
  ![119972442542760, 1616594237892, 203412076200, 5290113720], 154693099558919041⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4,3,3,3,3,3,3,3,7,7,7,7,18,13,15,14,10,10,8,11,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.Middle99
end Z6969Source1836

-- Source: Research6969.PhysicalChecks118
section Z6969Source1837
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src1888 : Request := ⟨⟨⟨2100,2930,622,110901⟩,274699477319680,1994139134137⟩,6,2,1,256983,3⟩
theorem cover1888 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1888) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1889 : Request := ⟨⟨⟨2600,3628,770,127531⟩,521059839508480,4684185417862⟩,8,2,1,256983,3⟩
theorem cover1889 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1889) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1890 : Request := ⟨⟨⟨2600,3628,783,138308⟩,527755772952576,4745819470168⟩,10,2,1,256983,3⟩
theorem cover1890 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1890) 2579 2434 [2435, 2440, 2454, 2490, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1891 : Request := ⟨⟨⟨3200,4465,963,146435⟩,983050615259136,10877088344236⟩,10,2,1,256983,3⟩
theorem cover1891 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1891) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1892 : Request := ⟨⟨⟨3950,5512,1189,173616⟩,1848744952463360,25255771038451⟩,13,2,1,256983,3⟩
theorem cover1892 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1892) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1893 : Request := ⟨⟨⟨4800,6698,1421,220056⟩,3274891856707584,54342858960622⟩,20,2,1,256983,3⟩
theorem cover1893 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1893) 2579 2434 [2435, 2440, 2454, 2490, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1894 : Request := ⟨⟨⟨1750,2442,527,72776⟩,161065121873920,975196209190⟩,0,2,1,256983,4⟩
theorem cover1894 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1894) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1895 : Request := ⟨⟨⟨1750,2442,527,76764⟩,161065121873920,975196209190⟩,1,2,1,256983,4⟩
theorem cover1895 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1895) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1896 : Request := ⟨⟨⟨1750,2442,527,81214⟩,161065121873920,975196209190⟩,2,2,1,256983,4⟩
theorem cover1896 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1896) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1897 : Request := ⟨⟨⟨2100,2930,632,90984⟩,278060332482560,2019119590628⟩,3,2,1,256983,4⟩
theorem cover1897 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1897) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1898 : Request := ⟨⟨⟨2100,2930,632,95283⟩,278060332482560,2019119590628⟩,4,2,1,256983,4⟩
theorem cover1898 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1898) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1899 : Request := ⟨⟨⟨2600,3628,770,112503⟩,521059839508480,4684185417862⟩,6,2,1,256983,4⟩
theorem cover1899 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1899) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1900 : Request := ⟨⟨⟨2600,3628,783,120981⟩,527755772952576,4745819470168⟩,8,2,1,256983,4⟩
theorem cover1900 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1900) 2579 2434 [2435, 2440, 2454, 2490, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1901 : Request := ⟨⟨⟨3200,4465,947,139746⟩,970564165959680,10735676910569⟩,10,2,1,256983,4⟩
theorem cover1901 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1901) 2579 2434 [2435, 2441, 2456, 2496, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1902 : Request := ⟨⟨⟨2600,3628,783,150429⟩,527755772952576,4745819470168⟩,13,2,1,256983,4⟩
theorem cover1902 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1902) 2579 2434 [2435, 2440, 2454, 2490, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1903 : Request := ⟨⟨⟨3950,5512,1169,165716⟩,1824966114017280,24923274283249⟩,13,2,1,256983,4⟩
theorem cover1903 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1903) 2579 2434 [2435, 2441, 2456, 2496, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source1837

-- Source: Research6969.PrefixRescueDataMiddle99
section Z6969Source1838
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.Middle99
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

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

theorem sources : plan.Sources 2434 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank236 71151
    · exact rank235 76671
    · exact rank236 82785
    · exact rank245 96810
    · exact rank251 110901
    · exact rank270 138308
    · exact rank269 127531
    · exact rank251 110901
    · exact rank303 146435
    · exact rank315 173616
    · exact rank331 220056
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

def price : EarlyPrice := ⟨2, 3, 10, 100/100, 90/100, ![257278912512, 91930499592, 1661364992, 553796383], 7489583895397738⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.Middle99
end Z6969Source1838

-- Source: Research6969.PrefixMiddleSaved99
section Z6969Source1839
set_option autoImplicit true
namespace Lower6960.Prefix6969MiddleTransfer.Saved99
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Prefix6969MainCases.Middle99.price Lower6960.Prefix6969RescueData.Middle99.price :=
  ⟨335, 4296, 386, 10681, false⟩

theorem budget_checked : budget.Valid Lower6960.Prefix6969MainCases.Middle99.plan Lower6960.Prefix6969RescueData.Middle99.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · intro yes
    cases yes
  · rw [Budget.extra, Budget.adjust]
    rw [Research6969.JointRouted.seedWeight_eq, Research6969.JointRouted.ordWeight_eq 133650 _ (by norm_num)]; decide +kernel

def data : Case 2 3 3 :=
  ⟨Lower6960.Prefix6969MainCases.Middle99.plan, Lower6960.Prefix6969MainCases.Middle99.price, Lower6960.Prefix6969MainCases.Middle99.valid, Lower6960.Prefix6969MainCases.Middle99.priced, Lower6960.Prefix6969MainCases.Middle99.sources,
   Lower6960.Prefix6969RescueData.Middle99.plan, Lower6960.Prefix6969RescueData.Middle99.price, Lower6960.Prefix6969RescueData.Middle99.sources, Lower6960.Prefix6969RescueData.Middle99.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Prefix6969MiddleTransfer.Saved99
end Z6969Source1839

-- Source: Research6969.PrefixMainDataMiddle100
section Z6969Source1840
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.Middle100
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 3, 0, 0, 7, 7, 0, 0, 0, 4, 0, 0, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1, 1, 13, 0, 1, 0, 0, 0, 0, 3, 20, 20, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2434 (Band.middle).last Prefix6969MiddleHelper.helperBank 128491 2 4 256983 := by
  refine ⟨?_, rank154 6511, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2746⟩⟩
  · intro i; fin_cases i
    · exact free1_1
    · exact free8_1
    · exact free14_1
    · exact free22_1
    · exact free32_1
    · exact free41_1
    · exact free42_6
    · exact free48_1
    · exact free58_1
    · exact free73_1
    · exact free82_1
    · exact free74_5
    · exact free111_1
    · exact free140_1
    · exact free145_1
    · exact free120_1
    · exact free199_1
    · exact free210_1
    · exact free181_1
    · exact free174_1
    · exact free169_1
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [270902168, 355676025, 357955892, 356172665, 356029029, 357939930, 356287998, 357713066, 166117348, 166446147, 166492495, 166390769, 70820441, 81594007, 70549171, 77178426, 110921019, 110957263, 130482600, 100000000, 225832562], [1341238, 973198, 966940, 971835, 972229, 966984, 971518, 967607, 2302435, 2296960, 2296188, 2297882, 5669593, 4894829, 5691186, 5188710, 3551490, 3550230, 2983179, 3960723, 1649426],
  ![119876440560840, 1616790166948, 203249305800, 5290113720], 153455099294830026⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4,3,3,3,3,3,3,3,7,7,7,7,15,13,15,14,10,10,8,11,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.Middle100
end Z6969Source1840

-- Source: Research6969.PhysicalChecks119
section Z6969Source1841
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src1904 : Request := ⟨⟨⟨4800,6698,1445,208204⟩,3317023033262080,55058665830093⟩,20,2,1,256983,4⟩
theorem cover1904 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1904) 2579 2434 [2435, 2440, 2453, 2487, 2575, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1905 : Request := ⟨⟨⟨1450,2023,436,63929⟩,91566841790464,459151377566⟩,0,2,1,256983,5⟩
theorem cover1905 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1905) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1906 : Request := ⟨⟨⟨1750,2442,518,72978⟩,158964379549696,962176592398⟩,1,2,1,256983,5⟩
theorem cover1906 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1906) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1907 : Request := ⟨⟨⟨2100,2930,622,86538⟩,274699477319680,1994139134137⟩,3,2,1,256983,5⟩
theorem cover1907 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1907) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1908 : Request := ⟨⟨⟨2600,3628,770,115018⟩,521059839508480,4684185417862⟩,8,2,1,256983,5⟩
theorem cover1908 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1908) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1909 : Request := ⟨⟨⟨3200,4465,963,144443⟩,983050615259136,10877088344236⟩,13,2,1,256983,5⟩
theorem cover1909 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1909) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1910 : Request := ⟨⟨⟨3200,4465,963,160083⟩,983050615259136,10877088344236⟩,16,2,1,256983,5⟩
theorem cover1910 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1910) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1911 : Request := ⟨⟨⟨3950,5512,1169,168880⟩,1824966114017280,24923274283249⟩,16,2,1,256983,5⟩
theorem cover1911 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1911) 2579 2434 [2435, 2441, 2456, 2496, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1912 : Request := ⟨⟨⟨4800,6698,1421,198523⟩,3274891856707584,54342858960622⟩,20,2,1,256983,5⟩
theorem cover1912 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1912) 2579 2434 [2435, 2440, 2454, 2490, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1913 : Request := ⟨⟨⟨5700,7954,1716,231542⟩,5553838907981824,109473260530676⟩,25,2,1,256983,5⟩
theorem cover1913 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1913) 2579 2434 [2435, 2440, 2453, 2487, 2575, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1914 : Request := ⟨⟨⟨1750,2442,527,65035⟩,161065121873920,975196209190⟩,0,2,1,256983,6⟩
theorem cover1914 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1914) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1915 : Request := ⟨⟨⟨1750,2442,527,68589⟩,161065121873920,975196209190⟩,1,2,1,256983,6⟩
theorem cover1915 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1915) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1916 : Request := ⟨⟨⟨1750,2442,527,72556⟩,161065121873920,975196209190⟩,2,2,1,256983,6⟩
theorem cover1916 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1916) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1917 : Request := ⟨⟨⟨2100,2930,632,85142⟩,278060332482560,2019119590628⟩,4,2,1,256983,6⟩
theorem cover1917 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1917) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1918 : Request := ⟨⟨⟨2100,2930,632,94008⟩,278060332482560,2019119590628⟩,6,2,1,256983,6⟩
theorem cover1918 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1918) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1919 : Request := ⟨⟨⟨2600,3628,783,100262⟩,527755772952576,4745819470168⟩,6,2,1,256983,6⟩
theorem cover1919 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1919) 2579 2434 [2435, 2440, 2454, 2490, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source1841

-- Source: Research6969.PrefixRescueDataMiddle100
section Z6969Source1842
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.Middle100
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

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

theorem sources : plan.Sources 2434 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank245 72776
    · exact rank245 76764
    · exact rank245 81214
    · exact rank252 90984
    · exact rank252 95283
    · exact rank269 112503
    · exact rank270 120981
    · exact rank302 139746
    · exact rank314 165716
    · exact rank332 208204
    · exact rank270 150429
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

def price : EarlyPrice := ⟨2, 4, 10, 95/100, 80/100, ![324562344868, 89330615843, 2918541271, 563149735], 8122450265831032⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.Middle100
end Z6969Source1842

-- Source: Research6969.PrefixMiddleSaved100
section Z6969Source1843
set_option autoImplicit true
namespace Lower6960.Prefix6969MiddleTransfer.Saved100
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Prefix6969MainCases.Middle100.price Lower6960.Prefix6969RescueData.Middle100.price :=
  ⟨335, 4276, 315, 10189, false⟩

theorem budget_checked : budget.Valid Lower6960.Prefix6969MainCases.Middle100.plan Lower6960.Prefix6969RescueData.Middle100.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · intro yes
    cases yes
  · rw [Budget.extra, Budget.adjust]
    rw [Research6969.JointRouted.seedWeight_eq, Research6969.JointRouted.ordWeight_eq 133650 _ (by norm_num)]; decide +kernel

def data : Case 2 4 4 :=
  ⟨Lower6960.Prefix6969MainCases.Middle100.plan, Lower6960.Prefix6969MainCases.Middle100.price, Lower6960.Prefix6969MainCases.Middle100.valid, Lower6960.Prefix6969MainCases.Middle100.priced, Lower6960.Prefix6969MainCases.Middle100.sources,
   Lower6960.Prefix6969RescueData.Middle100.plan, Lower6960.Prefix6969RescueData.Middle100.price, Lower6960.Prefix6969RescueData.Middle100.sources, Lower6960.Prefix6969RescueData.Middle100.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Prefix6969MiddleTransfer.Saved100
end Z6969Source1843

end Merged_Z6969Pack0732

end ZMerged_Z6969Pack0732

section ZMerged_Z6969Pack0733
set_option Elab.async false

-- merged module Z6969Pack0733
section Merged_Z6969Pack0733

-- Source: Research6969.PrefixMainDataMiddle101
section Z6969Source1844
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.Middle101
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 3, 0, 0, 7, 7, 0, 0, 0, 4, 0, 0, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1, 1, 13, 0, 1, 0, 0, 0, 0, 3, 21, 20, 0, 3, 24, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2434 (Band.middle).last Prefix6969MiddleHelper.helperBank 128491 2 5 256983 := by
  refine ⟨?_, rank154 6427, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2747⟩⟩
  · intro i; fin_cases i
    · exact free1_1
    · exact free8_1
    · exact free14_1
    · exact free23_1
    · exact free32_1
    · exact free41_1
    · exact free42_6
    · exact free48_1
    · exact free58_1
    · exact free73_1
    · exact free82_1
    · exact free74_5
    · exact free111_1
    · exact free140_1
    · exact free145_1
    · exact free120_1
    · exact free199_1
    · exact free210_1
    · exact free182_1
    · exact free174_1
    · exact free169_1
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [269459923, 356083778, 356387930, 356304246, 355800186, 356402962, 356114145, 354792226, 164460333, 164925175, 164956607, 164792818, 82129874, 80529768, 74108143, 77178426, 111143564, 111138776, 129929796, 100000000, 225498333], [1348628, 972079, 971244, 971474, 972857, 971203, 971995, 975624, 2330027, 2322287, 2321764, 2324491, 4862961, 4958121, 5407895, 5188710, 3543752, 3543919, 2995318, 3960723, 1652178],
  ![119699025123060, 1617152844732, 202948499700, 5290113720], 152473735621900810⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4,3,3,3,3,3,3,3,7,7,7,7,13,13,15,14,10,10,8,11,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.Middle101
end Z6969Source1844

-- Source: Research6969.PrefixRescueDataMiddle101
section Z6969Source1845
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.Middle101
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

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

theorem sources : plan.Sources 2434 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank236 63929
    · exact rank244 72978
    · exact rank251 86538
    · exact rank269 115018
    · exact rank303 144443
    · exact rank314 168880
    · exact rank303 160083
    · exact rank331 198523
    · exact rank347 231542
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

def price : EarlyPrice := ⟨2, 5, 8, 95/100, 80/100, ![451178804986, 102392503620, 3343768428, 668764668], 6828287606631663⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.Middle101
end Z6969Source1845

-- Source: Research6969.PrefixMiddleSaved101
section Z6969Source1846
set_option autoImplicit true
namespace Lower6960.Prefix6969MiddleTransfer.Saved101
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Prefix6969MainCases.Middle101.price Lower6960.Prefix6969RescueData.Middle101.price :=
  ⟨335, 4246, 319, 9235, false⟩

theorem budget_checked : budget.Valid Lower6960.Prefix6969MainCases.Middle101.plan Lower6960.Prefix6969RescueData.Middle101.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · intro yes
    cases yes
  · rw [Budget.extra, Budget.adjust]
    rw [Research6969.JointRouted.seedWeight_eq, Research6969.JointRouted.ordWeight_eq 133650 _ (by norm_num)]; decide +kernel

def data : Case 2 5 5 :=
  ⟨Lower6960.Prefix6969MainCases.Middle101.plan, Lower6960.Prefix6969MainCases.Middle101.price, Lower6960.Prefix6969MainCases.Middle101.valid, Lower6960.Prefix6969MainCases.Middle101.priced, Lower6960.Prefix6969MainCases.Middle101.sources,
   Lower6960.Prefix6969RescueData.Middle101.plan, Lower6960.Prefix6969RescueData.Middle101.price, Lower6960.Prefix6969RescueData.Middle101.sources, Lower6960.Prefix6969RescueData.Middle101.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Prefix6969MiddleTransfer.Saved101
end Z6969Source1846

-- Source: Research6969.PrefixMainDataMiddle102
section Z6969Source1847
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.Middle102
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 4, 0, 0, 7, 0, 0, 0, 7, 7, 0, 0, 0, 9, 0, 1, 13, 0, 1, 0, 0, 0, 0, 3, 21, 20, 0, 3, 24, 0, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2434 (Band.middle).last Prefix6969MiddleHelper.helperBank 128491 2 6 256983 := by
  refine ⟨?_, rank154 6343, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2748⟩⟩
  · intro i; fin_cases i
    · exact free1_1
    · exact free8_1
    · exact free14_1
    · exact free23_1
    · exact free26_1
    · exact free38_1
    · exact free49_1
    · exact free62_1
    · exact free73_1
    · exact free82_1
    · exact free74_5
    · exact free116_3
    · exact free168_1
    · exact free148_1
    · exact free120_1
    · exact free199_1
    · exact free210_1
    · exact free182_1
    · exact free174_1
    · exact free169_1
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [269510303, 353033621, 354550622, 354276382, 355167953, 352599506, 160834122, 160834842, 161602193, 161438929, 161395733, 118291330, 75126879, 68734385, 74821605, 109791379, 109771412, 100000000, 100000000, 225164104], [1348369, 980451, 976287, 977040, 974592, 981642, 2390410, 2390398, 2377621, 2380339, 2381059, 3316353, 5330614, 5848198, 5351729, 3590765, 3591459, 3960723, 3960723, 1654930],
  ![119521609685280, 1617515522516, 202647693600, 5456318640], 151564953680690727⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4,3,3,3,3,3,7,7,7,7,7,9,14,16,14,10,10,11,11,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.Middle102
end Z6969Source1847

-- Source: Research6969.PhysicalChecks120
section Z6969Source1848
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src1920 : Request := ⟨⟨⟨2600,3628,770,108808⟩,521059839508480,4684185417862⟩,8,2,1,256983,6⟩
theorem cover1920 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1920) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1921 : Request := ⟨⟨⟨3200,4465,963,124232⟩,983050615259136,10877088344236⟩,10,2,1,256983,6⟩
theorem cover1921 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1921) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1922 : Request := ⟨⟨⟨3950,5512,1189,147314⟩,1848744952463360,25255771038451⟩,13,2,1,256983,6⟩
theorem cover1922 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1922) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1923 : Request := ⟨⟨⟨3950,5512,1189,158250⟩,1848744952463360,25255771038451⟩,16,2,1,256983,6⟩
theorem cover1923 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1923) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1924 : Request := ⟨⟨⟨4800,6698,1445,186092⟩,3317023033262080,55058665830093⟩,20,2,1,256983,6⟩
theorem cover1924 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1924) 2579 2434 [2435, 2440, 2453, 2487, 2575, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1925 : Request := ⟨⟨⟨1450,2023,436,56786⟩,91566841790464,459151377566⟩,0,2,1,256983,7⟩
theorem cover1925 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1925) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1926 : Request := ⟨⟨⟨1750,2442,518,65138⟩,158964379549696,962176592398⟩,1,2,1,256983,7⟩
theorem cover1926 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1926) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1927 : Request := ⟨⟨⟨2100,2930,632,73233⟩,278060332482560,2019119590628⟩,2,2,1,256983,7⟩
theorem cover1927 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1927) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1928 : Request := ⟨⟨⟨2100,2930,622,77230⟩,274699477319680,1994139134137⟩,3,2,1,256983,7⟩
theorem cover1928 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1928) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1929 : Request := ⟨⟨⟨1750,2442,527,77183⟩,161065121873920,975196209190⟩,4,2,1,256983,7⟩
theorem cover1929 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1929) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1930 : Request := ⟨⟨⟨2100,2930,622,80845⟩,274699477319680,1994139134137⟩,4,2,1,256983,7⟩
theorem cover1930 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1930) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1931 : Request := ⟨⟨⟨2600,3628,783,101705⟩,527755772952576,4745819470168⟩,8,2,1,256983,7⟩
theorem cover1931 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1931) 2579 2434 [2435, 2440, 2454, 2490, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1932 : Request := ⟨⟨⟨3200,4465,947,118354⟩,970564165959680,10735676910569⟩,10,2,1,256983,7⟩
theorem cover1932 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1932) 2579 2434 [2435, 2441, 2456, 2496, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1933 : Request := ⟨⟨⟨3200,4465,963,128301⟩,983050615259136,10877088344236⟩,13,2,1,256983,7⟩
theorem cover1933 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1933) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1934 : Request := ⟨⟨⟨4800,6698,1421,177233⟩,3274891856707584,54342858960622⟩,20,2,1,256983,7⟩
theorem cover1934 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1934) 2579 2434 [2435, 2440, 2454, 2490, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1935 : Request := ⟨⟨⟨5700,7954,1716,205746⟩,5553838907981824,109473260530676⟩,25,2,1,256983,7⟩
theorem cover1935 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1935) 2579 2434 [2435, 2440, 2453, 2487, 2575, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source1848

-- Source: Research6969.PrefixRescueDataMiddle102
section Z6969Source1849
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.Middle102
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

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

theorem sources : plan.Sources 2434 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank245 65035
    · exact rank245 68589
    · exact rank245 72556
    · exact rank252 85142
    · exact rank270 100262
    · exact rank252 94008
    · exact rank269 108808
    · exact rank303 124232
    · exact rank315 147314
    · exact rank315 158250
    · exact rank332 186092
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

def price : EarlyPrice := ⟨2, 6, 10, 95/100, 80/100, ![435138737508, 84807417163, 3378842055, 563149735], 7232900323745709⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.Middle102
end Z6969Source1849

-- Source: Research6969.PrefixMiddleSaved102
section Z6969Source1850
set_option autoImplicit true
namespace Lower6960.Prefix6969MiddleTransfer.Saved102
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Prefix6969MainCases.Middle102.price Lower6960.Prefix6969RescueData.Middle102.price :=
  ⟨335, 4216, 387, 9274, false⟩

theorem budget_checked : budget.Valid Lower6960.Prefix6969MainCases.Middle102.plan Lower6960.Prefix6969RescueData.Middle102.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · intro yes
    cases yes
  · rw [Budget.extra, Budget.adjust]
    rw [Research6969.JointRouted.seedWeight_eq, Research6969.JointRouted.ordWeight_eq 133650 _ (by norm_num)]; decide +kernel

def data : Case 2 6 6 :=
  ⟨Lower6960.Prefix6969MainCases.Middle102.plan, Lower6960.Prefix6969MainCases.Middle102.price, Lower6960.Prefix6969MainCases.Middle102.valid, Lower6960.Prefix6969MainCases.Middle102.priced, Lower6960.Prefix6969MainCases.Middle102.sources,
   Lower6960.Prefix6969RescueData.Middle102.plan, Lower6960.Prefix6969RescueData.Middle102.price, Lower6960.Prefix6969RescueData.Middle102.sources, Lower6960.Prefix6969RescueData.Middle102.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Prefix6969MiddleTransfer.Saved102
end Z6969Source1850

-- Source: Research6969.PrefixMainDataMiddle103
section Z6969Source1851
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.Middle103
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 7, 7, 0, 0, 0, 6, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2434 (Band.middle).last Prefix6969MiddleHelper.helperBank 128491 2 7 256983 := by
  refine ⟨?_, rank154 6261, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2749⟩⟩
  · intro i; fin_cases i
    · exact free1_1
    · exact free8_1
    · exact free14_1
    · exact free20_1
    · exact free25_1
    · exact free32_1
    · exact free44_1
    · exact free53_1
    · exact free62_1
    · exact free82_1
    · exact free84_1
    · exact free116_2
    · exact free121_1
    · exact free148_1
    · exact free210_1
    · exact free182_1
    · exact free174_1
    · exact free169_1
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [268237259, 352287920, 352911962, 351854640, 351964230, 352168777, 353062695, 183370907, 183338996, 182881533, 182944097, 80010096, 77453226, 86690862, 109875656, 100000000, 164898703, 224837833], [1354892, 982498, 980785, 983687, 983386, 982825, 980371, 2074211, 2074597, 2080122, 2079366, 4992846, 5169702, 4591716, 3587834, 3960723, 2322728, 1657617],
  ![119348418513060, 1617869300252, 202354049700, 5461694210], 150712920834524761⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4,3,3,3,3,3,3,6,6,6,6,14,14,13,10,11,7,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.Middle103
end Z6969Source1851

-- Source: Research6969.PrefixRescueDataMiddle103
section Z6969Source1852
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.Middle103
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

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

theorem sources : plan.Sources 2434 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank236 56786
    · exact rank244 65138
    · exact rank252 73233
    · exact rank251 77230
    · exact rank251 80845
    · exact rank245 77183
    · exact rank270 101705
    · exact rank302 118354
    · exact rank303 128301
    · exact rank331 177233
    · exact rank347 205746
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

def price : EarlyPrice := ⟨2, 7, 10, 95/100, 80/100, ![561277968444, 97201299690, 4681272024, 668764668], 6083645999080360⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.Middle103
end Z6969Source1852

-- Source: Research6969.PrefixMiddleSaved103
section Z6969Source1853
set_option autoImplicit true
namespace Lower6960.Prefix6969MiddleTransfer.Saved103
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Prefix6969MainCases.Middle103.price Lower6960.Prefix6969RescueData.Middle103.price :=
  ⟨335, 4186, 371, 8375, false⟩

theorem budget_checked : budget.Valid Lower6960.Prefix6969MainCases.Middle103.plan Lower6960.Prefix6969RescueData.Middle103.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · intro yes
    cases yes
  · rw [Budget.extra, Budget.adjust]
    rw [Research6969.JointRouted.seedWeight_eq, Research6969.JointRouted.ordWeight_eq 133650 _ (by norm_num)]; decide +kernel

def data : Case 2 7 7 :=
  ⟨Lower6960.Prefix6969MainCases.Middle103.plan, Lower6960.Prefix6969MainCases.Middle103.price, Lower6960.Prefix6969MainCases.Middle103.valid, Lower6960.Prefix6969MainCases.Middle103.priced, Lower6960.Prefix6969MainCases.Middle103.sources,
   Lower6960.Prefix6969RescueData.Middle103.plan, Lower6960.Prefix6969RescueData.Middle103.price, Lower6960.Prefix6969RescueData.Middle103.sources, Lower6960.Prefix6969RescueData.Middle103.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Prefix6969MiddleTransfer.Saved103
end Z6969Source1853

-- Source: Research6969.PrefixMainDataMiddle104
section Z6969Source1854
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.Middle104
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 1, 0, 9, 0, 1, 13, 0, 1, 0, 0, 0, 0, 3, 21, 20, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2434 (Band.middle).last Prefix6969MiddleHelper.helperBank 128491 2 8 256983 := by
  refine ⟨?_, rank154 6178, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2750⟩⟩
  · intro i; fin_cases i
    · exact free4_1
    · exact free8_1
    · exact free14_1
    · exact free23_1
    · exact free32_1
    · exact free41_1
    · exact free42_6
    · exact free48_1
    · exact free61_1
    · exact free84_1
    · exact free85_1
    · exact free74_5
    · exact free115_1
    · exact free144_1
    · exact free148_1
    · exact free120_1
    · exact free198_1
    · exact free210_1
    · exact free183_1
    · exact free174_1
    · exact free169_1
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [267938104, 350761234, 351017448, 350307991, 350891832, 351604621, 351720504, 350261632, 168561101, 169026130, 169192221, 168579809, 117248868, 74694934, 74594654, 77178426, 108370948, 108371601, 128292244, 100000000, 224507583], [1356425, 986688, 985985, 987932, 986330, 984373, 984055, 988059, 2261742, 2253999, 2251233, 2261431, 3345539, 5361186, 5369169, 5188710, 3640149, 3640127, 3036357, 3960723, 1660336],
  ![119173115208060, 1618228058832, 202056824700, 5290113720], 149701521909926408⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4,3,3,3,3,3,3,3,7,7,7,7,9,15,15,14,10,10,9,11,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.Middle104
end Z6969Source1854

-- Source: Research6969.PhysicalChecks121
section Z6969Source1855
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src1936 : Request := ⟨⟨⟨1750,2442,527,57407⟩,161065121873920,975196209190⟩,0,2,1,256983,8⟩
theorem cover1936 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1936) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1937 : Request := ⟨⟨⟨1750,2442,527,60527⟩,161065121873920,975196209190⟩,1,2,1,256983,8⟩
theorem cover1937 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1937) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1938 : Request := ⟨⟨⟨1750,2442,527,64010⟩,161065121873920,975196209190⟩,2,2,1,256983,8⟩
theorem cover1938 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1938) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1939 : Request := ⟨⟨⟨2100,2930,632,75137⟩,278060332482560,2019119590628⟩,4,2,1,256983,8⟩
theorem cover1939 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1939) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1940 : Request := ⟨⟨⟨2100,2930,632,82923⟩,278060332482560,2019119590628⟩,6,2,1,256983,8⟩
theorem cover1940 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1940) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1941 : Request := ⟨⟨⟨2600,3628,783,88494⟩,527755772952576,4745819470168⟩,6,2,1,256983,8⟩
theorem cover1941 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1941) 2579 2434 [2435, 2440, 2454, 2490, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1942 : Request := ⟨⟨⟨2600,3628,783,103412⟩,527755772952576,4745819470168⟩,10,2,1,256983,8⟩
theorem cover1942 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1942) 2579 2434 [2435, 2440, 2454, 2490, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1943 : Request := ⟨⟨⟨3200,4465,963,109676⟩,983050615259136,10877088344236⟩,10,2,1,256983,8⟩
theorem cover1943 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1943) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1944 : Request := ⟨⟨⟨3950,5512,1189,130082⟩,1848744952463360,25255771038451⟩,13,2,1,256983,8⟩
theorem cover1944 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1944) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1945 : Request := ⟨⟨⟨3950,5512,1189,139688⟩,1848744952463360,25255771038451⟩,16,2,1,256983,8⟩
theorem cover1945 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1945) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1946 : Request := ⟨⟨⟨4800,6698,1445,164289⟩,3317023033262080,55058665830093⟩,20,2,1,256983,8⟩
theorem cover1946 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1946) 2579 2434 [2435, 2440, 2453, 2487, 2575, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1947 : Request := ⟨⟨⟨1450,2023,436,49755⟩,91566841790464,459151377566⟩,0,2,1,256983,9⟩
theorem cover1947 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1947) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1948 : Request := ⟨⟨⟨1750,2442,518,57422⟩,158964379549696,962176592398⟩,1,2,1,256983,9⟩
theorem cover1948 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1948) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1949 : Request := ⟨⟨⟨2100,2930,632,64210⟩,278060332482560,2019119590628⟩,2,2,1,256983,9⟩
theorem cover1949 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1949) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1950 : Request := ⟨⟨⟨2100,2930,632,67071⟩,278060332482560,2019119590628⟩,3,2,1,256983,9⟩
theorem cover1950 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1950) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1951 : Request := ⟨⟨⟨1750,2442,527,67554⟩,161065121873920,975196209190⟩,4,2,1,256983,9⟩
theorem cover1951 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1951) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source1855

end Merged_Z6969Pack0733

end ZMerged_Z6969Pack0733

section ZMerged_Z6969Pack0734
set_option Elab.async false

-- merged module Z6969Pack0734
section Merged_Z6969Pack0734

-- Source: Research6969.PrefixRescueDataMiddle104
section Z6969Source1856
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.Middle104
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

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

theorem sources : plan.Sources 2434 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank245 57407
    · exact rank245 60527
    · exact rank245 64010
    · exact rank252 75137
    · exact rank270 88494
    · exact rank252 82923
    · exact rank270 103412
    · exact rank303 109676
    · exact rank315 130082
    · exact rank315 139688
    · exact rank332 164289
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

def price : EarlyPrice := ⟨2, 8, 10, 95/100, 80/100, ![512208743970, 80404637637, 4505119850, 563149735], 6409929426286329⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.Middle104
end Z6969Source1856

-- Source: Research6969.PrefixMiddleSaved104
section Z6969Source1857
set_option autoImplicit true
namespace Lower6960.Prefix6969MiddleTransfer.Saved104
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Prefix6969MainCases.Middle104.price Lower6960.Prefix6969RescueData.Middle104.price :=
  ⟨335, 4157, 387, 8373, false⟩

theorem budget_checked : budget.Valid Lower6960.Prefix6969MainCases.Middle104.plan Lower6960.Prefix6969RescueData.Middle104.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · intro yes
    cases yes
  · rw [Budget.extra, Budget.adjust]
    rw [Research6969.JointRouted.seedWeight_eq, Research6969.JointRouted.ordWeight_eq 133650 _ (by norm_num)]; decide +kernel

def data : Case 2 8 8 :=
  ⟨Lower6960.Prefix6969MainCases.Middle104.plan, Lower6960.Prefix6969MainCases.Middle104.price, Lower6960.Prefix6969MainCases.Middle104.valid, Lower6960.Prefix6969MainCases.Middle104.priced, Lower6960.Prefix6969MainCases.Middle104.sources,
   Lower6960.Prefix6969RescueData.Middle104.plan, Lower6960.Prefix6969RescueData.Middle104.price, Lower6960.Prefix6969RescueData.Middle104.sources, Lower6960.Prefix6969RescueData.Middle104.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Prefix6969MiddleTransfer.Saved104
end Z6969Source1857

-- Source: Research6969.PrefixMainDataMiddle105
section Z6969Source1858
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.Middle105
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 5, 0, 0, 7, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 20, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2434 (Band.middle).last Prefix6969MiddleHelper.helperBank 128491 2 9 256983 := by
  refine ⟨?_, rank154 6097, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2751⟩⟩
  · intro i; fin_cases i
    · exact free2_1
    · exact free8_1
    · exact free14_1
    · exact free23_1
    · exact free25_1
    · exact free32_1
    · exact free44_1
    · exact free53_1
    · exact free65_1
    · exact free73_1
    · exact free95_1
    · exact free137_1
    · exact free121_1
    · exact free152_1
    · exact free198_1
    · exact free183_1
    · exact free210_1
    · exact free174_1
    · exact free169_1
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [266239197, 348895978, 349103355, 349450810, 349584877, 349677924, 349559947, 159820211, 159389321, 159548261, 159570258, 80904054, 82992655, 92827701, 103561999, 103602567, 100000000, 100000000, 224185291], [1365129, 991808, 991239, 990285, 989917, 989661, 989985, 2407294, 2414469, 2411822, 2411456, 4935862, 4811651, 4279297, 3810157, 3808442, 3960723, 3960723, 1662990],
  ![119002036168620, 1618577386544, 201766761900, 4711149310], 148370220595902236⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4,3,3,3,3,3,3,7,7,7,7,13,13,12,11,11,11,11,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.Middle105
end Z6969Source1858

-- Source: Research6969.PhysicalChecks122
section Z6969Source1859
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src1952 : Request := ⟨⟨⟨2100,2930,622,71237⟩,274699477319680,1994139134137⟩,4,2,1,256983,9⟩
theorem cover1952 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1952) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1953 : Request := ⟨⟨⟨2600,3628,783,89093⟩,527755772952576,4745819470168⟩,8,2,1,256983,9⟩
theorem cover1953 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1953) 2579 2434 [2435, 2440, 2454, 2490, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1954 : Request := ⟨⟨⟨3200,4465,947,104362⟩,970564165959680,10735676910569⟩,10,2,1,256983,9⟩
theorem cover1954 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1954) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1955 : Request := ⟨⟨⟨3200,4465,963,112405⟩,983050615259136,10877088344236⟩,13,2,1,256983,9⟩
theorem cover1955 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1955) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1956 : Request := ⟨⟨⟨3200,4465,963,124459⟩,983050615259136,10877088344236⟩,16,2,1,256983,9⟩
theorem cover1956 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1956) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1957 : Request := ⟨⟨⟨4800,6698,1421,156282⟩,3274891856707584,54342858960622⟩,20,2,1,256983,9⟩
theorem cover1957 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1957) 2579 2434 [2435, 2440, 2454, 2490, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1958 : Request := ⟨⟨⟨1750,2442,527,49942⟩,161065121873920,975196209190⟩,0,2,1,256983,10⟩
theorem cover1958 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1958) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1959 : Request := ⟨⟨⟨1750,2442,527,52629⟩,161065121873920,975196209190⟩,1,2,1,256983,10⟩
theorem cover1959 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1959) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1960 : Request := ⟨⟨⟨1750,2442,527,55629⟩,161065121873920,975196209190⟩,2,2,1,256983,10⟩
theorem cover1960 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1960) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1961 : Request := ⟨⟨⟨2100,2930,632,65328⟩,278060332482560,2019119590628⟩,4,2,1,256983,10⟩
theorem cover1961 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1961) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1962 : Request := ⟨⟨⟨2100,2930,632,72035⟩,278060332482560,2019119590628⟩,6,2,1,256983,10⟩
theorem cover1962 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1962) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1963 : Request := ⟨⟨⟨2600,3628,783,76968⟩,527755772952576,4745819470168⟩,6,2,1,256983,10⟩
theorem cover1963 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1963) 2579 2434 [2435, 2441, 2456, 2496, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1964 : Request := ⟨⟨⟨3200,4465,963,95415⟩,983050615259136,10877088344236⟩,10,2,1,256983,10⟩
theorem cover1964 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1964) 2579 2434 [2435, 2440, 2453, 2487, 2577, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1965 : Request := ⟨⟨⟨2600,3628,783,102741⟩,527755772952576,4745819470168⟩,13,2,1,256983,10⟩
theorem cover1965 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1965) 2579 2434 [2435, 2440, 2454, 2490, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1966 : Request := ⟨⟨⟨3950,5512,1189,113214⟩,1848744952463360,25255771038451⟩,13,2,1,256983,10⟩
theorem cover1966 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1966) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1967 : Request := ⟨⟨⟨3950,5512,1189,121491⟩,1848744952463360,25255771038451⟩,16,2,1,256983,10⟩
theorem cover1967 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1967) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source1859

-- Source: Research6969.PrefixRescueDataMiddle105
section Z6969Source1860
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.Middle105
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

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

theorem sources : plan.Sources 2434 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank236 49755
    · exact rank244 57422
    · exact rank252 64210
    · exact rank252 67071
    · exact rank251 71237
    · exact rank245 67554
    · exact rank270 89093
    · exact rank302 104362
    · exact rank303 112405
    · exact rank331 156282
    · exact rank303 124459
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

def price : EarlyPrice := ⟨2, 9, 10, 95/100, 80/100, ![548150675772, 79415482428, 4984080766, 553796383], 5217761411068908⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.Middle105
end Z6969Source1860

-- Source: Research6969.PrefixMiddleSaved105
section Z6969Source1861
set_option autoImplicit true
namespace Lower6960.Prefix6969MiddleTransfer.Saved105
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Prefix6969MainCases.Middle105.price Lower6960.Prefix6969RescueData.Middle105.price :=
  ⟨335, 4128, 319, 7830, false⟩

theorem budget_checked : budget.Valid Lower6960.Prefix6969MainCases.Middle105.plan Lower6960.Prefix6969RescueData.Middle105.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · intro yes
    cases yes
  · rw [Budget.extra, Budget.adjust]
    rw [Research6969.JointRouted.seedWeight_eq, Research6969.JointRouted.ordWeight_eq 133650 _ (by norm_num)]; decide +kernel

def data : Case 2 9 9 :=
  ⟨Lower6960.Prefix6969MainCases.Middle105.plan, Lower6960.Prefix6969MainCases.Middle105.price, Lower6960.Prefix6969MainCases.Middle105.valid, Lower6960.Prefix6969MainCases.Middle105.priced, Lower6960.Prefix6969MainCases.Middle105.sources,
   Lower6960.Prefix6969RescueData.Middle105.plan, Lower6960.Prefix6969RescueData.Middle105.price, Lower6960.Prefix6969RescueData.Middle105.sources, Lower6960.Prefix6969RescueData.Middle105.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Prefix6969MiddleTransfer.Saved105
end Z6969Source1861

-- Source: Research6969.PrefixMainDataMiddle106
section Z6969Source1862
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.Middle106
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 8, 0, 0, 0, 5, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2434 (Band.middle).last Prefix6969MiddleHelper.helperBank 128491 2 10 256983 := by
  refine ⟨?_, rank154 6016, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2752⟩⟩
  · intro i; fin_cases i
    · exact free2_1
    · exact free8_1
    · exact free14_1
    · exact free23_1
    · exact free26_1
    · exact free32_1
    · exact free44_1
    · exact free54_1
    · exact free65_1
    · exact free84_1
    · exact free95_1
    · exact free137_1
    · exact free121_1
    · exact free152_1
    · exact free198_1
    · exact free183_1
    · exact free210_1
    · exact free174_1
    · exact free169_1
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [265170040, 347719013, 347551230, 348141871, 346713063, 347778152, 346748249, 150245683, 150587662, 150705137, 150447865, 80817601, 81784538, 91984148, 104780319, 104820144, 100000000, 100000000, 223862999], [1370607, 995038, 995499, 993878, 997799, 994876, 997703, 2566727, 2561033, 2559076, 2563361, 4941003, 4883498, 4321900, 3764987, 3763602, 3960723, 3960723, 1665644],
  ![118830957129180, 1618927245076, 201476699100, 4711149310], 147410946500687532⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4,3,3,3,3,3,3,7,7,7,7,13,13,12,10,10,11,11,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.Middle106
end Z6969Source1862

-- Source: Research6969.PhysicalChecks123
section Z6969Source1863
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src1968 : Request := ⟨⟨⟨4800,6698,1445,142930⟩,3317023033262080,55058665830093⟩,20,2,1,256983,10⟩
theorem cover1968 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1968) 2579 2434 [2435, 2440, 2453, 2487, 2575, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1969 : Request := ⟨⟨⟨1450,2023,436,42887⟩,91566841790464,459151377566⟩,0,2,1,256983,11⟩
theorem cover1969 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1969) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1970 : Request := ⟨⟨⟨1750,2442,518,49883⟩,158964379549696,962176592398⟩,1,2,1,256983,11⟩
theorem cover1970 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1970) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1971 : Request := ⟨⟨⟨1750,2442,518,55848⟩,158964379549696,962176592398⟩,3,2,1,256983,11⟩
theorem cover1971 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1971) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1972 : Request := ⟨⟨⟨2100,2930,622,59126⟩,274699477319680,1994139134137⟩,3,2,1,256983,11⟩
theorem cover1972 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1972) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1973 : Request := ⟨⟨⟨1750,2442,527,58125⟩,161065121873920,975196209190⟩,4,2,1,256983,11⟩
theorem cover1973 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1973) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1974 : Request := ⟨⟨⟨2600,3628,783,83146⟩,527755772952576,4745819470168⟩,10,2,1,256983,11⟩
theorem cover1974 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1974) 2579 2434 [2435, 2441, 2456, 2496, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1975 : Request := ⟨⟨⟨3200,4465,963,88437⟩,983050615259136,10877088344236⟩,10,2,1,256983,11⟩
theorem cover1975 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1975) 2579 2434 [2435, 2440, 2453, 2487, 2577, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1976 : Request := ⟨⟨⟨3200,4465,963,107134⟩,983050615259136,10877088344236⟩,16,2,1,256983,11⟩
theorem cover1976 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1976) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1977 : Request := ⟨⟨⟨3950,5512,1169,115485⟩,1824966114017280,24923274283249⟩,16,2,1,256983,11⟩
theorem cover1977 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1977) 2579 2434 [2435, 2441, 2456, 2496, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1978 : Request := ⟨⟨⟨4800,6698,1421,135816⟩,3274891856707584,54342858960622⟩,20,2,1,256983,11⟩
theorem cover1978 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1978) 2579 2434 [2435, 2440, 2454, 2490, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1979 : Request := ⟨⟨⟨5700,7954,1716,155667⟩,5553838907981824,109473260530676⟩,25,2,1,256983,11⟩
theorem cover1979 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1979) 2579 2434 [2435, 2440, 2453, 2487, 2575, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1980 : Request := ⟨⟨⟨1750,2442,527,42716⟩,161065121873920,975196209190⟩,0,2,1,256983,12⟩
theorem cover1980 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1980) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1981 : Request := ⟨⟨⟨1750,2442,527,44972⟩,161065121873920,975196209190⟩,1,2,1,256983,12⟩
theorem cover1981 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1981) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1982 : Request := ⟨⟨⟨1750,2442,527,47490⟩,161065121873920,975196209190⟩,2,2,1,256983,12⟩
theorem cover1982 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1982) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1983 : Request := ⟨⟨⟨1750,2442,527,50317⟩,161065121873920,975196209190⟩,3,2,1,256983,12⟩
theorem cover1983 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1983) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source1863

-- Source: Research6969.PrefixRescueDataMiddle106
section Z6969Source1864
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.Middle106
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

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

theorem sources : plan.Sources 2434 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank245 49942
    · exact rank245 52629
    · exact rank245 55629
    · exact rank252 65328
    · exact rank270 76968
    · exact rank252 72035
    · exact rank303 95415
    · exact rank315 113214
    · exact rank315 121491
    · exact rank270 102741
    · exact rank332 142930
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

def price : EarlyPrice := ⟨2, 10, 10, 95/100, 80/100, ![557021221730, 76174895123, 5631397645, 563149735], 5666207600964387⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.Middle106
end Z6969Source1864

-- Source: Research6969.PrefixMiddleSaved106
section Z6969Source1865
set_option autoImplicit true
namespace Lower6960.Prefix6969MiddleTransfer.Saved106
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Prefix6969MainCases.Middle106.price Lower6960.Prefix6969RescueData.Middle106.price :=
  ⟨335, 4099, 315, 7494, false⟩

theorem budget_checked : budget.Valid Lower6960.Prefix6969MainCases.Middle106.plan Lower6960.Prefix6969RescueData.Middle106.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · intro yes
    cases yes
  · rw [Budget.extra, Budget.adjust]
    rw [Research6969.JointRouted.seedWeight_eq, Research6969.JointRouted.ordWeight_eq 133650 _ (by norm_num)]; decide +kernel

def data : Case 2 10 10 :=
  ⟨Lower6960.Prefix6969MainCases.Middle106.plan, Lower6960.Prefix6969MainCases.Middle106.price, Lower6960.Prefix6969MainCases.Middle106.valid, Lower6960.Prefix6969MainCases.Middle106.priced, Lower6960.Prefix6969MainCases.Middle106.sources,
   Lower6960.Prefix6969RescueData.Middle106.plan, Lower6960.Prefix6969RescueData.Middle106.price, Lower6960.Prefix6969RescueData.Middle106.sources, Lower6960.Prefix6969RescueData.Middle106.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Prefix6969MiddleTransfer.Saved106
end Z6969Source1865

-- Source: Research6969.PrefixMainDataMiddle107
section Z6969Source1866
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.Middle107
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 7, 8, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 10, 9, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2434 (Band.middle).last Prefix6969MiddleHelper.helperBank 128491 2 11 256983 := by
  refine ⟨?_, rank154 5936, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2753⟩⟩
  · intro i; fin_cases i
    · exact free4_1
    · exact free9_1
    · exact free17_1
    · exact free24_1
    · exact free32_1
    · exact free41_1
    · exact free42_6
    · exact free48_1
    · exact free61_1
    · exact free84_1
    · exact free85_1
    · exact free74_5
    · exact free113_1
    · exact free144_1
    · exact free150_1
    · exact free120_1
    · exact free198_1
    · exact free210_1
    · exact free183_1
    · exact free174_1
    · exact free169_1
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [264713546, 345737371, 346866748, 345292806, 345345864, 346411895, 345454338, 346601321, 167393660, 167913672, 168100202, 167868382, 115705130, 74375446, 67007639, 77178426, 105978186, 105482226, 127004852, 100000000, 223634310], [1372946, 1000478, 997378, 1001698, 1001552, 998626, 1001254, 998106, 2281182, 2272523, 2269417, 2273277, 3388759, 5386617, 6004920, 5188710, 3723340, 3740583, 3072400, 3960723, 1667527],
  ![118709564434200, 1619175233640, 201270879000, 5290113720], 146942483737629517⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4,3,3,3,3,3,3,3,7,7,7,7,9,15,16,14,10,10,9,11,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.Middle107
end Z6969Source1866

-- Source: Research6969.PrefixRescueDataMiddle107
section Z6969Source1867
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.Middle107
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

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

theorem sources : plan.Sources 2434 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank236 42887
    · exact rank244 49883
    · exact rank251 59126
    · exact rank244 55848
    · exact rank245 58125
    · exact rank270 83146
    · exact rank303 88437
    · exact rank314 115485
    · exact rank331 135816
    · exact rank303 107134
    · exact rank347 155667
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

def price : EarlyPrice := ⟨2, 11, 10, 95/100, 80/100, ![667325281959, 87408548967, 7356280932, 668764668], 4741606475707121⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.Middle107
end Z6969Source1867

end Merged_Z6969Pack0734

end ZMerged_Z6969Pack0734

section ZMerged_Z6969Pack0737
set_option Elab.async false

-- merged module Z6969Pack0735
section Merged_Z6969Pack0735

-- Source: Research6969.PrefixMiddleSaved107
section Z6969Source1868
set_option autoImplicit true
namespace Lower6960.Prefix6969MiddleTransfer.Saved107
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Prefix6969MainCases.Middle107.price Lower6960.Prefix6969RescueData.Middle107.price :=
  ⟨335, 4070, 319, 6713, false⟩

theorem budget_checked : budget.Valid Lower6960.Prefix6969MainCases.Middle107.plan Lower6960.Prefix6969RescueData.Middle107.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · intro yes
    cases yes
  · rw [Budget.extra, Budget.adjust]
    rw [Research6969.JointRouted.seedWeight_eq, Research6969.JointRouted.ordWeight_eq 133650 _ (by norm_num)]; decide +kernel

def data : Case 2 11 11 :=
  ⟨Lower6960.Prefix6969MainCases.Middle107.plan, Lower6960.Prefix6969MainCases.Middle107.price, Lower6960.Prefix6969MainCases.Middle107.valid, Lower6960.Prefix6969MainCases.Middle107.priced, Lower6960.Prefix6969MainCases.Middle107.sources,
   Lower6960.Prefix6969RescueData.Middle107.plan, Lower6960.Prefix6969RescueData.Middle107.price, Lower6960.Prefix6969RescueData.Middle107.sources, Lower6960.Prefix6969RescueData.Middle107.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Prefix6969MiddleTransfer.Saved107
end Z6969Source1868

-- Source: Research6969.PrefixMainDataMiddle108
section Z6969Source1869
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.Middle108
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 5, 5, 0, 0, 7, 0, 0, 0, 0, 7, 0, 0, 0, 9, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2434 (Band.middle).last Prefix6969MiddleHelper.helperBank 128491 2 12 256983 := by
  refine ⟨?_, rank154 5857, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2754⟩⟩
  · intro i; fin_cases i
    · exact free4_1
    · exact free9_1
    · exact free17_1
    · exact free23_1
    · exact free25_1
    · exact free32_1
    · exact free44_1
    · exact free54_1
    · exact free74_4
    · exact free84_1
    · exact free116_3
    · exact free168_1
    · exact free125_1
    · exact free150_1
    · exact free198_1
    · exact free183_1
    · exact free210_1
    · exact free174_1
    · exact free169_1
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [265321606, 344269577, 345619771, 344389332, 346583922, 346431214, 345948067, 148276282, 148286168, 148015580, 115204231, 72174725, 70938634, 90466687, 104163548, 103997084, 100000000, 100000000, 223541451], [1369831, 1004506, 1000800, 1004178, 998154, 998573, 999899, 2599521, 2599357, 2603862, 3402783, 5561793, 5660185, 4398539, 3786430, 3792218, 3960723, 3960723, 1668292],
  ![118660273019820, 1619276361984, 201187305900, 4711149310], 146569571859360492⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4,3,3,3,3,3,3,7,7,7,9,15,15,12,10,10,11,11,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.Middle108
end Z6969Source1869

-- Source: Research6969.PhysicalChecks124
section Z6969Source1870
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src1984 : Request := ⟨⟨⟨1750,2442,527,53516⟩,161065121873920,975196209190⟩,4,2,1,256983,12⟩
theorem cover1984 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1984) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1985 : Request := ⟨⟨⟨2100,2930,632,61439⟩,278060332482560,2019119590628⟩,6,2,1,256983,12⟩
theorem cover1985 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1985) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1986 : Request := ⟨⟨⟨2600,3628,783,70770⟩,527755772952576,4745819470168⟩,8,2,1,256983,12⟩
theorem cover1986 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1986) 2579 2434 [2435, 2441, 2456, 2496, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1987 : Request := ⟨⟨⟨3200,4465,947,84025⟩,970564165959680,10735676910569⟩,10,2,1,256983,12⟩
theorem cover1987 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1987) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1988 : Request := ⟨⟨⟨3200,4465,963,89293⟩,983050615259136,10877088344236⟩,13,2,1,256983,12⟩
theorem cover1988 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1988) 2579 2434 [2435, 2440, 2453, 2487, 2577, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1989 : Request := ⟨⟨⟨3950,5512,1189,114895⟩,1848744952463360,25255771038451⟩,20,2,1,256983,12⟩
theorem cover1989 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1989) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1990 : Request := ⟨⟨⟨5700,7954,1716,143638⟩,5553838907981824,109473260530676⟩,25,2,1,256983,12⟩
theorem cover1990 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1990) 2579 2434 [2435, 2440, 2453, 2487, 2575, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1991 : Request := ⟨⟨⟨1750,2442,527,39229⟩,161065121873920,975196209190⟩,0,2,1,256983,13⟩
theorem cover1991 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1991) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1992 : Request := ⟨⟨⟨1750,2442,527,41270⟩,161065121873920,975196209190⟩,1,2,1,256983,13⟩
theorem cover1992 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1992) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1993 : Request := ⟨⟨⟨1750,2442,527,43549⟩,161065121873920,975196209190⟩,2,2,1,256983,13⟩
theorem cover1993 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1993) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1994 : Request := ⟨⟨⟨2100,2930,632,51200⟩,278060332482560,2019119590628⟩,4,2,1,256983,13⟩
theorem cover1994 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1994) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1995 : Request := ⟨⟨⟨2100,2930,632,56297⟩,278060332482560,2019119590628⟩,6,2,1,256983,13⟩
theorem cover1995 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1995) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1996 : Request := ⟨⟨⟨3200,4465,963,74910⟩,983050615259136,10877088344236⟩,10,2,1,256983,13⟩
theorem cover1996 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1996) 2579 2434 [2435, 2440, 2453, 2488, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1997 : Request := ⟨⟨⟨2600,3628,783,79976⟩,527755772952576,4745819470168⟩,13,2,1,256983,13⟩
theorem cover1997 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1997) 2579 2434 [2435, 2441, 2456, 2496, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1998 : Request := ⟨⟨⟨3950,5512,1189,95294⟩,1848744952463360,25255771038451⟩,16,2,1,256983,13⟩
theorem cover1998 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1998) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src1999 : Request := ⟨⟨⟨4800,6698,1445,112220⟩,3317023033262080,55058665830093⟩,20,2,1,256983,13⟩
theorem cover1999 : PhysicalWindow.Cover (PhysicalWindow.Triangular src1999) 2579 2434 [2435, 2440, 2453, 2487, 2575, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source1870

-- Source: Research6969.PrefixRescueDataMiddle108
section Z6969Source1871
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.Middle108
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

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

theorem sources : plan.Sources 2434 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank245 42716
    · exact rank245 44972
    · exact rank245 47490
    · exact rank245 50317
    · exact rank245 53516
    · exact rank252 61439
    · exact rank270 70770
    · exact rank302 84025
    · exact rank303 89293
    · exact rank315 114895
    · exact rank347 143638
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

def price : EarlyPrice := ⟨2, 12, 10, 95/100, 80/100, ![671736465334, 85151619408, 8025033588, 668764668], 5081347206569621⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.Middle108
end Z6969Source1871

-- Source: Research6969.PrefixMiddleSaved108
section Z6969Source1872
set_option autoImplicit true
namespace Lower6960.Prefix6969MiddleTransfer.Saved108
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Prefix6969MainCases.Middle108.price Lower6960.Prefix6969RescueData.Middle108.price :=
  ⟨335, 4042, 319, 6150, false⟩

theorem budget_checked : budget.Valid Lower6960.Prefix6969MainCases.Middle108.plan Lower6960.Prefix6969RescueData.Middle108.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · intro yes
    cases yes
  · rw [Budget.extra, Budget.adjust]
    rw [Research6969.JointRouted.seedWeight_eq, Research6969.JointRouted.ordWeight_eq 133650 _ (by norm_num)]; decide +kernel

def data : Case 2 12 12 :=
  ⟨Lower6960.Prefix6969MainCases.Middle108.plan, Lower6960.Prefix6969MainCases.Middle108.price, Lower6960.Prefix6969MainCases.Middle108.valid, Lower6960.Prefix6969MainCases.Middle108.priced, Lower6960.Prefix6969MainCases.Middle108.sources,
   Lower6960.Prefix6969RescueData.Middle108.plan, Lower6960.Prefix6969RescueData.Middle108.price, Lower6960.Prefix6969RescueData.Middle108.sources, Lower6960.Prefix6969RescueData.Middle108.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Prefix6969MiddleTransfer.Saved108
end Z6969Source1872

-- Source: Research6969.PrefixMainDataMiddle109
section Z6969Source1873
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.Middle109
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 7, 8, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2434 (Band.middle).last Prefix6969MiddleHelper.helperBank 128491 2 13 256983 := by
  refine ⟨?_, rank154 5779, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2755⟩⟩
  · intro i; fin_cases i
    · exact free4_1
    · exact free9_1
    · exact free17_1
    · exact free24_1
    · exact free32_1
    · exact free41_1
    · exact free42_6
    · exact free48_1
    · exact free61_1
    · exact free84_1
    · exact free85_1
    · exact free74_5
    · exact free113_1
    · exact free140_1
    · exact free150_1
    · exact free120_1
    · exact free198_1
    · exact free210_1
    · exact free183_1
    · exact free174_1
    · exact free169_1
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [261701008, 341189021, 341626312, 343212877, 341490189, 341440659, 342758902, 341873686, 166176893, 166760033, 166774755, 166775386, 82086581, 85399035, 66322186, 77178426, 103422350, 103280909, 125956610, 100000000, 223449768], [1388381, 1012962, 1011762, 1007407, 1012135, 1012271, 1008653, 1011083, 2301444, 2291733, 2291488, 2291478, 4865536, 4668542, 6067133, 5188710, 3816060, 3822039, 3101748, 3960723, 1669047],
  ![118611605849760, 1619375513292, 201104791200, 5290113720], 144615364372898335⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4,3,3,3,3,3,3,3,7,7,7,7,13,13,16,14,11,11,9,11,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.Middle109
end Z6969Source1873

-- Source: Research6969.PhysicalChecks125
section Z6969Source1874
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src2000 : Request := ⟨⟨⟨3950,5512,1169,125722⟩,1824966114017280,24923274283249⟩,25,2,1,256983,13⟩
theorem cover2000 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2000) 2579 2434 [2435, 2441, 2456, 2496, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2001 : Request := ⟨⟨⟨1450,2023,436,33087⟩,91566841790464,459151377566⟩,0,2,1,256983,14⟩
theorem cover2001 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2001) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2002 : Request := ⟨⟨⟨2100,2931,632,41397⟩,278060332482560,2021337557218⟩,1,2,1,256983,14⟩
theorem cover2002 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2002) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2003 : Request := ⟨⟨⟨2100,2930,632,42950⟩,278060332482560,2019119590628⟩,2,2,1,256983,14⟩
theorem cover2003 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2003) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2004 : Request := ⟨⟨⟨1750,2442,518,43607⟩,158964379549696,962176592398⟩,3,2,1,256983,14⟩
theorem cover2004 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2004) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2005 : Request := ⟨⟨⟨2100,2930,622,46347⟩,274699477319680,1994139134137⟩,3,2,1,256983,14⟩
theorem cover2005 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2005) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2006 : Request := ⟨⟨⟨2600,3628,770,57223⟩,521059839508480,4684185417862⟩,6,2,1,256983,14⟩
theorem cover2006 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2006) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2007 : Request := ⟨⟨⟨2600,3628,783,63914⟩,527755772952576,4745819470168⟩,10,2,1,256983,14⟩
theorem cover2007 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2007) 2579 2434 [2435, 2441, 2456, 2496, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2008 : Request := ⟨⟨⟨3200,4465,963,68431⟩,983050615259136,10877088344236⟩,10,2,1,256983,14⟩
theorem cover2008 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2008) 2579 2434 [2435, 2440, 2453, 2488, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2009 : Request := ⟨⟨⟨3950,5512,1189,81362⟩,1848744952463360,25255771038451⟩,13,2,1,256983,14⟩
theorem cover2009 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2009) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2010 : Request := ⟨⟨⟨5700,7954,1716,120521⟩,5553838907981824,109473260530676⟩,25,2,1,256983,14⟩
theorem cover2010 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2010) 2579 2434 [2435, 2440, 2453, 2487, 2575, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2011 : Request := ⟨⟨⟨5700,7954,1716,135167⟩,5553838907981824,109473260530676⟩,32,2,1,256983,14⟩
theorem cover2011 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2011) 2579 2434 [2435, 2440, 2453, 2487, 2575, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2012 : Request := ⟨⟨⟨1450,2023,436,30024⟩,91566841790464,459151377566⟩,0,2,1,256983,15⟩
theorem cover2012 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2012) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2013 : Request := ⟨⟨⟨1750,2442,518,35725⟩,158964379549696,962176592398⟩,1,2,1,256983,15⟩
theorem cover2013 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2013) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2014 : Request := ⟨⟨⟨1750,2442,527,38063⟩,161065121873920,975196209190⟩,3,2,1,256983,15⟩
theorem cover2014 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2014) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2015 : Request := ⟨⟨⟨2100,2930,632,40676⟩,278060332482560,2019119590628⟩,3,2,1,256983,15⟩
theorem cover2015 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2015) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source1874

-- Source: Research6969.PrefixRescueDataMiddle109
section Z6969Source1875
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.Middle109
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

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

theorem sources : plan.Sources 2434 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank245 39229
    · exact rank245 41270
    · exact rank245 43549
    · exact rank252 51200
    · exact rank252 56297
    · exact rank303 74910
    · exact rank315 95294
    · exact rank270 79976
    · exact rank332 112220
    · exact rank314 125722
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

def price : EarlyPrice := ⟨2, 13, 9, 90/100, 80/100, ![636946374376, 70999730650, 7320815060, 563149735], 4612702386545134⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.Middle109
end Z6969Source1875

-- Source: Research6969.PrefixMiddleSaved109
section Z6969Source1876
set_option autoImplicit true
namespace Lower6960.Prefix6969MiddleTransfer.Saved109
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Prefix6969MainCases.Middle109.price Lower6960.Prefix6969RescueData.Middle109.price :=
  ⟨335, 4014, 256, 5419, false⟩

theorem budget_checked : budget.Valid Lower6960.Prefix6969MainCases.Middle109.plan Lower6960.Prefix6969RescueData.Middle109.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · intro yes
    cases yes
  · rw [Budget.extra, Budget.adjust]
    rw [Research6969.JointRouted.seedWeight_eq, Research6969.JointRouted.ordWeight_eq 133650 _ (by norm_num)]; decide +kernel

def data : Case 2 13 13 :=
  ⟨Lower6960.Prefix6969MainCases.Middle109.plan, Lower6960.Prefix6969MainCases.Middle109.price, Lower6960.Prefix6969MainCases.Middle109.valid, Lower6960.Prefix6969MainCases.Middle109.priced, Lower6960.Prefix6969MainCases.Middle109.sources,
   Lower6960.Prefix6969RescueData.Middle109.plan, Lower6960.Prefix6969RescueData.Middle109.price, Lower6960.Prefix6969RescueData.Middle109.sources, Lower6960.Prefix6969RescueData.Middle109.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Prefix6969MiddleTransfer.Saved109
end Z6969Source1876

-- Source: Research6969.PrefixMainDataMiddle110
section Z6969Source1877
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.Middle110
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 8, 0, 0, 0, 6, 0, 0, 0, 7, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2434 (Band.middle).last Prefix6969MiddleHelper.helperBank 128491 2 14 256983 := by
  refine ⟨?_, rank154 5702, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2756⟩⟩
  · intro i; fin_cases i
    · exact free4_1
    · exact free9_1
    · exact free17_1
    · exact free24_1
    · exact free32_1
    · exact free44_1
    · exact free53_1
    · exact free62_1
    · exact free72_1
    · exact free84_1
    · exact free104_1
    · exact free137_1
    · exact free168_1
    · exact free125_1
    · exact free150_1
    · exact free198_1
    · exact free181_1
    · exact free212_1
    · exact free174_1
    · exact free169_1
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [261939154, 341116563, 341144819, 341682580, 340027131, 339521361, 147288481, 147223286, 147650649, 147775109, 147178201, 113894694, 69679481, 70300188, 89071748, 98001018, 101453735, 100000000, 100000000, 223539971], [1387161, 1013161, 1013083, 1011607, 1016151, 1017539, 2615970, 2617056, 2609939, 2607867, 2617806, 3448102, 5762419, 5711005, 4468989, 4045220, 3899273, 3960723, 3960723, 1668304],
  ![118659487406220, 1619277871504, 201185973900, 4811655520], 144275967771917705⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4,3,3,3,3,3,7,7,7,7,7,10,16,15,12,11,11,11,11,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.Middle110
end Z6969Source1877

-- Source: Research6969.PrefixRescueDataMiddle110
section Z6969Source1878
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.Middle110
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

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

theorem sources : plan.Sources 2434 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank236 33087
    · exact rank255 41397
    · exact rank252 42950
    · exact rank251 46347
    · exact rank244 43607
    · exact rank269 57223
    · exact rank303 68431
    · exact rank270 63914
    · exact rank315 81362
    · exact rank347 120521
    · exact rank347 135167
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

def price : EarlyPrice := ⟨2, 14, 10, 90/100, 80/100, ![737474396008, 86712366453, 9362537184, 668764668], 3949858571913370⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.Middle110
end Z6969Source1878

-- Source: Research6969.PrefixMiddleSaved110
section Z6969Source1879
set_option autoImplicit true
namespace Lower6960.Prefix6969MiddleTransfer.Saved110
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Prefix6969MainCases.Middle110.price Lower6960.Prefix6969RescueData.Middle110.price :=
  ⟨335, 4006, 293, 4823, false⟩

theorem budget_checked : budget.Valid Lower6960.Prefix6969MainCases.Middle110.plan Lower6960.Prefix6969RescueData.Middle110.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · intro yes
    cases yes
  · rw [Budget.extra, Budget.adjust]
    rw [Research6969.JointRouted.seedWeight_eq, Research6969.JointRouted.ordWeight_eq 133650 _ (by norm_num)]; decide +kernel

def data : Case 2 14 14 :=
  ⟨Lower6960.Prefix6969MainCases.Middle110.plan, Lower6960.Prefix6969MainCases.Middle110.price, Lower6960.Prefix6969MainCases.Middle110.valid, Lower6960.Prefix6969MainCases.Middle110.priced, Lower6960.Prefix6969MainCases.Middle110.sources,
   Lower6960.Prefix6969RescueData.Middle110.plan, Lower6960.Prefix6969RescueData.Middle110.price, Lower6960.Prefix6969RescueData.Middle110.sources, Lower6960.Prefix6969RescueData.Middle110.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Prefix6969MiddleTransfer.Saved110
end Z6969Source1879

end Merged_Z6969Pack0735

-- merged module Z6969Pack0736
section Merged_Z6969Pack0736

-- Source: Research6969.PrefixMainDataMiddle111
section Z6969Source1880
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.Middle111
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 7, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 24, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2434 (Band.middle).last Prefix6969MiddleHelper.helperBank 128491 2 15 256983 := by
  refine ⟨?_, rank154 5625, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2757⟩⟩
  · intro i; fin_cases i
    · exact free4_1
    · exact free9_1
    · exact free17_1
    · exact free24_1
    · exact free32_1
    · exact free41_1
    · exact free42_6
    · exact free48_1
    · exact free61_1
    · exact free84_1
    · exact free85_1
    · exact free74_5
    · exact free113_1
    · exact free140_1
    · exact free150_1
    · exact free121_1
    · exact free198_1
    · exact free212_1
    · exact free183_1
    · exact free174_1
    · exact free169_1
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [258763612, 339238879, 338727720, 339254986, 337514555, 338518759, 338852278, 339179408, 168294376, 168699440, 168586567, 168329140, 81353571, 84522780, 72515807, 90245608, 104272541, 104306061, 125185301, 100000000, 223447201], [1403432, 1018315, 1019718, 1018270, 1023048, 1020291, 1019376, 1018478, 2266184, 2259439, 2261318, 2265605, 4909128, 4720653, 5534643, 4409704, 3782641, 3781475, 3123342, 3960723, 1669068],
  ![118610243234820, 1619378230484, 201102480900, 4711149310], 142758613932375113⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4,3,3,3,3,3,3,3,7,7,7,7,13,13,15,12,10,10,9,11,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.Middle111
end Z6969Source1880

-- Source: Research6969.PhysicalChecks126
section Z6969Source1881
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src2016 : Request := ⟨⟨⟨1750,2442,527,40354⟩,161065121873920,975196209190⟩,4,2,1,256983,15⟩
theorem cover2016 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2016) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2017 : Request := ⟨⟨⟨2100,2930,622,44172⟩,274699477319680,1994139134137⟩,4,2,1,256983,15⟩
theorem cover2017 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2017) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2018 : Request := ⟨⟨⟨2600,3628,783,53712⟩,527755772952576,4745819470168⟩,8,2,1,256983,15⟩
theorem cover2018 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2018) 2579 2434 [2435, 2441, 2456, 2496, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2019 : Request := ⟨⟨⟨3200,4465,947,65024⟩,970564165959680,10735676910569⟩,10,2,1,256983,15⟩
theorem cover2019 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2019) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2020 : Request := ⟨⟨⟨3200,4465,963,67734⟩,983050615259136,10877088344236⟩,13,2,1,256983,15⟩
theorem cover2020 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2020) 2579 2434 [2435, 2440, 2453, 2488, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2021 : Request := ⟨⟨⟨4800,6698,1445,93190⟩,3317023033262080,55058665830093⟩,20,2,1,256983,15⟩
theorem cover2021 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2021) 2579 2434 [2435, 2440, 2453, 2487, 2575, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2022 : Request := ⟨⟨⟨5700,7954,1716,122556⟩,5553838907981824,109473260530676⟩,32,2,1,256983,15⟩
theorem cover2022 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2022) 2579 2434 [2435, 2440, 2453, 2487, 2575, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2023 : Request := ⟨⟨⟨1450,2023,436,27107⟩,91566841790464,459151377566⟩,0,2,1,256983,16⟩
theorem cover2023 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2023) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2024 : Request := ⟨⟨⟨1750,2442,527,30952⟩,161065121873920,975196209190⟩,1,2,1,256983,16⟩
theorem cover2024 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2024) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2025 : Request := ⟨⟨⟨2100,2930,632,35406⟩,278060332482560,2019119590628⟩,2,2,1,256983,16⟩
theorem cover2025 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2025) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2026 : Request := ⟨⟨⟨2100,2930,632,36802⟩,278060332482560,2019119590628⟩,3,2,1,256983,16⟩
theorem cover2026 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2026) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2027 : Request := ⟨⟨⟨1750,2442,527,36291⟩,161065121873920,975196209190⟩,4,2,1,256983,16⟩
theorem cover2027 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2027) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2028 : Request := ⟨⟨⟨2100,2930,632,38329⟩,278060332482560,2019119590628⟩,4,2,1,256983,16⟩
theorem cover2028 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2028) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2029 : Request := ⟨⟨⟨2600,3628,783,48484⟩,527755772952576,4745819470168⟩,8,2,1,256983,16⟩
theorem cover2029 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2029) 2579 2434 [2435, 2441, 2456, 2496, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2030 : Request := ⟨⟨⟨3200,4465,947,59160⟩,970564165959680,10735676910569⟩,10,2,1,256983,16⟩
theorem cover2030 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2030) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2031 : Request := ⟨⟨⟨3200,4465,963,61113⟩,983050615259136,10877088344236⟩,13,2,1,256983,16⟩
theorem cover2031 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2031) 2579 2434 [2435, 2440, 2453, 2488, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source1881

-- Source: Research6969.PrefixRescueDataMiddle111
section Z6969Source1882
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.Middle111
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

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

theorem sources : plan.Sources 2434 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank236 30024
    · exact rank244 35725
    · exact rank252 40676
    · exact rank245 38063
    · exact rank251 44172
    · exact rank245 40354
    · exact rank270 53712
    · exact rank302 65024
    · exact rank303 67734
    · exact rank332 93190
    · exact rank347 122556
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

def price : EarlyPrice := ⟨2, 15, 10, 90/100, 80/100, ![716430511440, 84228618108, 10031289840, 668764668], 3588373601791082⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.Middle111
end Z6969Source1882

-- Source: Research6969.PrefixMiddleSaved111
section Z6969Source1883
set_option autoImplicit true
namespace Lower6960.Prefix6969MiddleTransfer.Saved111
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Prefix6969MainCases.Middle111.price Lower6960.Prefix6969RescueData.Middle111.price :=
  ⟨335, 3978, 293, 4493, false⟩

theorem budget_checked : budget.Valid Lower6960.Prefix6969MainCases.Middle111.plan Lower6960.Prefix6969RescueData.Middle111.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · intro yes
    cases yes
  · rw [Budget.extra, Budget.adjust]
    rw [Research6969.JointRouted.seedWeight_eq, Research6969.JointRouted.ordWeight_eq 133650 _ (by norm_num)]; decide +kernel

def data : Case 2 15 15 :=
  ⟨Lower6960.Prefix6969MainCases.Middle111.plan, Lower6960.Prefix6969MainCases.Middle111.price, Lower6960.Prefix6969MainCases.Middle111.valid, Lower6960.Prefix6969MainCases.Middle111.priced, Lower6960.Prefix6969MainCases.Middle111.sources,
   Lower6960.Prefix6969RescueData.Middle111.plan, Lower6960.Prefix6969RescueData.Middle111.price, Lower6960.Prefix6969RescueData.Middle111.sources, Lower6960.Prefix6969RescueData.Middle111.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Prefix6969MiddleTransfer.Saved111
end Z6969Source1883

-- Source: Research6969.PrefixMainDataMiddle112
section Z6969Source1884
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.Middle112
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 3, 0, 0, 4, 4, 0, 0, 7, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 1, 13, 13, 1, 0, 0, 0, 0, 3, 21, 21, 0, 3, 0, 24, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2434 (Band.middle).last Prefix6969MiddleHelper.helperBank 128491 2 16 256983 := by
  refine ⟨?_, rank154 5550, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2758⟩⟩
  · intro i; fin_cases i
    · exact free4_1
    · exact free9_1
    · exact free17_1
    · exact free24_1
    · exact free32_1
    · exact free41_1
    · exact free42_6
    · exact free48_1
    · exact free61_1
    · exact free84_1
    · exact free85_1
    · exact free74_5
    · exact free113_1
    · exact free140_1
    · exact free150_1
    · exact free121_1
    · exact free198_1
    · exact free212_1
    · exact free183_1
    · exact free174_1
    · exact free169_1
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [257333062, 337181060, 336004369, 336741499, 336916566, 336411906, 336906862, 335970315, 166673743, 166697715, 167188636, 167139984, 70496896, 83794317, 72423544, 77178426, 102348147, 102432460, 125035338, 100000000, 223206248], [1410761, 1023963, 1027193, 1025169, 1024689, 1026074, 1024716, 1027286, 2293170, 2292771, 2284596, 2285406, 5695347, 4763975, 5541988, 5188710, 3861467, 3857903, 3127541, 3960723, 1671052],
  ![118482340563360, 1619640087712, 200885623200, 5290113720], 141673669260129295⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4,3,3,3,3,3,3,3,7,7,7,7,15,13,15,14,11,11,9,11,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.Middle112
end Z6969Source1884

-- Source: Research6969.PhysicalChecks127
section Z6969Source1885
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src2032 : Request := ⟨⟨⟨4800,6698,1445,84326⟩,3317023033262080,55058665830093⟩,20,2,1,256983,16⟩
theorem cover2032 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2032) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2033 : Request := ⟨⟨⟨5700,7954,1716,110524⟩,5553838907981824,109473260530676⟩,32,2,1,256983,16⟩
theorem cover2033 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2033) 2579 2434 [2435, 2440, 2453, 2487, 2575, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2034 : Request := ⟨⟨⟨1750,2442,527,26666⟩,161065121873920,975196209190⟩,0,2,1,256983,17⟩
theorem cover2034 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2034) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2035 : Request := ⟨⟨⟨1750,2442,527,27882⟩,161065121873920,975196209190⟩,1,2,1,256983,17⟩
theorem cover2035 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2035) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2036 : Request := ⟨⟨⟨1750,2442,527,29236⟩,161065121873920,975196209190⟩,2,2,1,256983,17⟩
theorem cover2036 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2036) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2037 : Request := ⟨⟨⟨1750,2442,527,30751⟩,161065121873920,975196209190⟩,3,2,1,256983,17⟩
theorem cover2037 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2037) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2038 : Request := ⟨⟨⟨1750,2442,527,32462⟩,161065121873920,975196209190⟩,4,2,1,256983,17⟩
theorem cover2038 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2038) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2039 : Request := ⟨⟨⟨2100,2930,632,37512⟩,278060332482560,2019119590628⟩,6,2,1,256983,17⟩
theorem cover2039 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2039) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2040 : Request := ⟨⟨⟨2600,3628,783,43576⟩,527755772952576,4745819470168⟩,8,2,1,256983,17⟩
theorem cover2040 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2040) 2579 2434 [2435, 2441, 2456, 2496, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2041 : Request := ⟨⟨⟨3200,4465,963,50738⟩,983050615259136,10877088344236⟩,10,2,1,256983,17⟩
theorem cover2041 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2041) 2579 2434 [2435, 2440, 2454, 2490, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2042 : Request := ⟨⟨⟨3200,4465,963,54890⟩,983050615259136,10877088344236⟩,13,2,1,256983,17⟩
theorem cover2042 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2042) 2579 2434 [2435, 2440, 2454, 2490, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2043 : Request := ⟨⟨⟨4800,6698,1445,76023⟩,3317023033262080,55058665830093⟩,20,2,1,256983,17⟩
theorem cover2043 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2043) 2579 2434 [2435, 2440, 2453, 2487, 2576, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2044 : Request := ⟨⟨⟨5700,7954,1716,99208⟩,5553838907981824,109473260530676⟩,32,2,1,256983,17⟩
theorem cover2044 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2044) 2579 2434 [2435, 2440, 2453, 2487, 2575, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2045 : Request := ⟨⟨⟨1450,2023,436,21842⟩,91566841790464,459151377566⟩,0,2,1,256983,18⟩
theorem cover2045 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2045) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2046 : Request := ⟨⟨⟨1750,2442,527,25059⟩,161065121873920,975196209190⟩,1,2,1,256983,18⟩
theorem cover2046 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2046) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2047 : Request := ⟨⟨⟨1750,2442,527,26202⟩,161065121873920,975196209190⟩,2,2,1,256983,18⟩
theorem cover2047 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2047) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source1885

-- Source: Research6969.PrefixRescueDataMiddle112
section Z6969Source1886
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.Middle112
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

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

theorem sources : plan.Sources 2434 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank236 27107
    · exact rank245 30952
    · exact rank252 35406
    · exact rank252 36802
    · exact rank252 38329
    · exact rank245 36291
    · exact rank270 48484
    · exact rank302 59160
    · exact rank303 61113
    · exact rank332 84326
    · exact rank347 110524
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

def price : EarlyPrice := ⟨2, 16, 10, 90/100, 80/100, ![689167538944, 81970519380, 10700042496, 668764668], 3340273635700540⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.Middle112
end Z6969Source1886

-- Source: Research6969.PrefixMiddleSaved112
section Z6969Source1887
set_option autoImplicit true
namespace Lower6960.Prefix6969MiddleTransfer.Saved112
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Prefix6969MainCases.Middle112.price Lower6960.Prefix6969RescueData.Middle112.price :=
  ⟨335, 3950, 293, 4181, false⟩

theorem budget_checked : budget.Valid Lower6960.Prefix6969MainCases.Middle112.plan Lower6960.Prefix6969RescueData.Middle112.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · intro yes
    cases yes
  · rw [Budget.extra, Budget.adjust]
    rw [Research6969.JointRouted.seedWeight_eq, Research6969.JointRouted.ordWeight_eq 133650 _ (by norm_num)]; decide +kernel

def data : Case 2 16 16 :=
  ⟨Lower6960.Prefix6969MainCases.Middle112.plan, Lower6960.Prefix6969MainCases.Middle112.price, Lower6960.Prefix6969MainCases.Middle112.valid, Lower6960.Prefix6969MainCases.Middle112.priced, Lower6960.Prefix6969MainCases.Middle112.sources,
   Lower6960.Prefix6969RescueData.Middle112.plan, Lower6960.Prefix6969RescueData.Middle112.price, Lower6960.Prefix6969RescueData.Middle112.sources, Lower6960.Prefix6969RescueData.Middle112.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Prefix6969MiddleTransfer.Saved112
end Z6969Source1887

-- Source: Research6969.PrefixMainDataMiddle113
section Z6969Source1888
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.Middle113
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 3, 3, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 7, 8, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 7, 0, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2434 (Band.middle).last Prefix6969MiddleHelper.helperBank 128491 2 17 256983 := by
  refine ⟨?_, rank154 5475, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2759⟩⟩
  · intro i; fin_cases i
    · exact free4_1
    · exact free9_1
    · exact free17_1
    · exact free24_1
    · exact free30_2
    · exact free40_1
    · exact free50_1
    · exact free54_1
    · exact free62_1
    · exact free82_1
    · exact free84_1
    · exact free74_5
    · exact free116_3
    · exact free110_1
    · exact free168_1
    · exact free125_1
    · exact free153_1
    · exact free199_1
    · exact free181_1
    · exact free212_1
    · exact free174_1
    · exact free169_1
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [257324149, 334603366, 335761934, 334961960, 335691360, 333549253, 334702775, 165881465, 166211283, 163411391, 160886776, 161032276, 94700938, 112102856, 69956224, 65970644, 70609117, 94670181, 99749563, 100000000, 100000000, 233740661], [1410807, 1031038, 1027858, 1030054, 1028052, 1033932, 1030765, 2306363, 2300871, 2347494, 2389534, 2387111, 4184714, 3510400, 5738385, 6099039, 5686415, 4186244, 3971309, 3960723, 3960723, 1584307],
  ![124074217672020, 1608209821084, 210366594900, 5797545360], 143189903306750806⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4,3,3,3,3,3,3,7,7,7,7,7,11,10,15,16,15,12,11,11,11,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.Middle113
end Z6969Source1888

-- Source: Research6969.PrefixRescueDataMiddle113
section Z6969Source1889
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.Middle113
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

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

theorem sources : plan.Sources 2434 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank245 26666
    · exact rank245 27882
    · exact rank245 29236
    · exact rank245 30751
    · exact rank245 32462
    · exact rank252 37512
    · exact rank270 43576
    · exact rank303 50738
    · exact rank303 54890
    · exact rank332 76023
    · exact rank347 99208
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

def price : EarlyPrice := ⟨2, 17, 10, 90/100, 80/100, ![657269964568, 79991456082, 11368793436, 668764668], 3623974316033012⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.Middle113
end Z6969Source1889

-- Source: Research6969.PrefixMiddleSaved113
section Z6969Source1890
set_option autoImplicit true
namespace Lower6960.Prefix6969MiddleTransfer.Saved113
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Prefix6969MainCases.Middle113.price Lower6960.Prefix6969RescueData.Middle113.price :=
  ⟨335, 3923, 293, 3890, false⟩

theorem budget_checked : budget.Valid Lower6960.Prefix6969MainCases.Middle113.plan Lower6960.Prefix6969RescueData.Middle113.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · intro yes
    cases yes
  · rw [Budget.extra, Budget.adjust]
    rw [Research6969.JointRouted.seedWeight_eq, Research6969.JointRouted.ordWeight_eq 133650 _ (by norm_num)]; decide +kernel

def data : Case 2 17 17 :=
  ⟨Lower6960.Prefix6969MainCases.Middle113.plan, Lower6960.Prefix6969MainCases.Middle113.price, Lower6960.Prefix6969MainCases.Middle113.valid, Lower6960.Prefix6969MainCases.Middle113.priced, Lower6960.Prefix6969MainCases.Middle113.sources,
   Lower6960.Prefix6969RescueData.Middle113.plan, Lower6960.Prefix6969RescueData.Middle113.price, Lower6960.Prefix6969RescueData.Middle113.sources, Lower6960.Prefix6969RescueData.Middle113.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Prefix6969MiddleTransfer.Saved113
end Z6969Source1890

-- Source: Research6969.PrefixMainDataMiddle114
section Z6969Source1891
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.Middle114
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 5, 5, 0, 1, 7, 8, 0, 0, 0, 5, 0, 0, 0, 7, 0, 0, 0, 10, 1, 0, 0, 0, 0, 1, 13, 13, 0, 3, 21, 21, 3, 0, 0, 0, 0, 3, 25, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2434 (Band.middle).last Prefix6969MiddleHelper.helperBank 128491 2 18 256983 := by
  refine ⟨?_, rank154 5402, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2760⟩⟩
  · intro i; fin_cases i
    · exact free4_1
    · exact free9_1
    · exact free17_1
    · exact free24_1
    · exact free32_1
    · exact free44_1
    · exact free54_1
    · exact free74_4
    · exact free84_1
    · exact free98_1
    · exact free137_1
    · exact free168_1
    · exact free126_1
    · exact free153_1
    · exact free199_1
    · exact free185_1
    · exact free212_1
    · exact free175_1
    · exact free169_1
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 90/100, [257020734, 332883294, 335134975, 333149596, 332571944, 333193919, 153760756, 153553789, 153521054, 153410196, 111163540, 69894504, 69720100, 70365464, 101419491, 101477070, 100000000, 100000000, 233626203], [1412361, 1035759, 1029579, 1035029, 1036614, 1034907, 2508195, 2511641, 2512186, 2514032, 3543058, 5743297, 5758733, 5705809, 3900721, 3898287, 3960723, 3960723, 1585250],
  ![124013461076460, 1608333973452, 210263582700, 5817318060], 142725129368974382⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4,3,3,3,3,3,7,7,7,7,10,15,16,15,11,11,11,11,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.Middle114
end Z6969Source1891

end Merged_Z6969Pack0736

-- merged module Z6969Pack0737
section Merged_Z6969Pack0737

-- Source: Research6969.PrefixRescueDataMiddle114
section Z6969Source1892
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.Middle114
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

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

theorem sources : plan.Sources 2434 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank236 21842
    · exact rank245 25059
    · exact rank245 26202
    · exact rank252 29839
    · exact rank252 30948
    · exact rank245 28917
    · exact rank270 39053
    · exact rank303 45637
    · exact rank303 49146
    · exact rank347 88754
    · exact rank332 84978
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

def price : EarlyPrice := ⟨2, 18, 10, 85/100, 80/100, ![622599280798, 78348340248, 12037546092, 668764668], 2836067059987700⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.Middle114
end Z6969Source1892

-- Source: Research6969.PrefixMiddleSaved114
section Z6969Source1893
set_option autoImplicit true
namespace Lower6960.Prefix6969MiddleTransfer.Saved114
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Prefix6969MainCases.Middle114.price Lower6960.Prefix6969RescueData.Middle114.price :=
  ⟨335, 3896, 246, 3363, false⟩

theorem budget_checked : budget.Valid Lower6960.Prefix6969MainCases.Middle114.plan Lower6960.Prefix6969RescueData.Middle114.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · intro yes
    cases yes
  · rw [Budget.extra, Budget.adjust]
    rw [Research6969.JointRouted.seedWeight_eq, Research6969.JointRouted.ordWeight_eq 133650 _ (by norm_num)]; decide +kernel

def data : Case 2 18 18 :=
  ⟨Lower6960.Prefix6969MainCases.Middle114.plan, Lower6960.Prefix6969MainCases.Middle114.price, Lower6960.Prefix6969MainCases.Middle114.valid, Lower6960.Prefix6969MainCases.Middle114.priced, Lower6960.Prefix6969MainCases.Middle114.sources,
   Lower6960.Prefix6969RescueData.Middle114.plan, Lower6960.Prefix6969RescueData.Middle114.price, Lower6960.Prefix6969RescueData.Middle114.sources, Lower6960.Prefix6969RescueData.Middle114.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Prefix6969MiddleTransfer.Saved114
end Z6969Source1893

-- Source: Research6969.PrefixMainDataMiddle115
section Z6969Source1894
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.Middle115
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 3, 0, 0, 5, 5, 0, 0, 7, 7, 0, 0, 0, 6, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 13, 12, 0, 3, 24, 23, 3, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2434 (Band.middle).last Prefix6969MiddleHelper.helperBank 128491 2 1 256983 := by
  refine ⟨?_, rank154 6768, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2743⟩⟩
  · intro i; fin_cases i
    · exact free4_1
    · exact free9_1
    · exact free17_1
    · exact free23_1
    · exact free26_1
    · exact free32_1
    · exact free44_1
    · exact free54_1
    · exact free74_4
    · exact free84_1
    · exact free112_1
    · exact free108_3
    · exact free120_1
    · exact free150_1
    · exact free210_1
    · exact free181_1
    · exact free174_1
    · exact free169_1
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨50/100, 60/100, [282047418, 366604032, 367389972, 366835848, 366362383, 367250716, 367115638, 156881649, 157144991, 157199284, 115270357, 87300349, 86969492, 91277614, 115567675, 131707753, 100000000, 226855144], [1284134, 943203, 941045, 942566, 943866, 941428, 941798, 2456226, 2451841, 2450937, 3400931, 4558453, 4575162, 4357583, 3392607, 2956277, 3960723, 1641006],
  ![120419247538080, 1615680945116, 204169629600, 5183200890], 157824935429759816⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4,3,3,3,3,3,3,7,7,7,9,12,12,12,9,8,11,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.Middle115
end Z6969Source1894

-- Source: Research6969.PrefixRescueDataMiddle115
section Z6969Source1895
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.Middle115
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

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

theorem sources : plan.Sources 2434 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank245 84533
    · exact rank245 89172
    · exact rank245 94349
    · exact rank251 105447
    · exact rank252 110668
    · exact rank252 122234
    · exact rank270 152484
    · exact rank303 161404
    · exact rank315 191357
    · exact rank315 205621
    · exact rank302 177211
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

def price : EarlyPrice := ⟨2, 1, 10, 100/100, 80/100, ![80134616120, 81819992543, 463377080, 463380647], 9245990891040940⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.Middle115
end Z6969Source1895

-- Source: Research6969.PrefixMiddleSaved115
section Z6969Source1896
set_option autoImplicit true
namespace Lower6960.Prefix6969MiddleTransfer.Saved115
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Prefix6969MainCases.Middle115.price Lower6960.Prefix6969RescueData.Middle115.price :=
  ⟨335, 4368, 386, 12165, false⟩

theorem budget_checked : budget.Valid Lower6960.Prefix6969MainCases.Middle115.plan Lower6960.Prefix6969RescueData.Middle115.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · intro yes
    cases yes
  · rw [Budget.extra, Budget.adjust]
    rw [Research6969.JointRouted.seedWeight_eq, Research6969.JointRouted.ordWeight_eq 133650 _ (by norm_num)]; decide +kernel

def data : Case 2 1 1 :=
  ⟨Lower6960.Prefix6969MainCases.Middle115.plan, Lower6960.Prefix6969MainCases.Middle115.price, Lower6960.Prefix6969MainCases.Middle115.valid, Lower6960.Prefix6969MainCases.Middle115.priced, Lower6960.Prefix6969MainCases.Middle115.sources,
   Lower6960.Prefix6969RescueData.Middle115.plan, Lower6960.Prefix6969RescueData.Middle115.price, Lower6960.Prefix6969RescueData.Middle115.sources, Lower6960.Prefix6969RescueData.Middle115.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Prefix6969MiddleTransfer.Saved115
end Z6969Source1896

-- Source: Research6969.PrefixMiddleSelect2
section Z6969Source1897
set_option autoImplicit true
namespace Lower6960.Prefix6969MiddleTransfer
set_option maxHeartbeats 8000000

theorem choose2 (j : Fin 56) :
    ∃ l u : ℕ, l≤j.val+1 ∧ j.val+1≤u ∧ Nonempty (Case 2 l u) := by
  fin_cases j
  · exact ⟨1, 1, by decide, by decide, ⟨Saved115.data⟩⟩
  · exact ⟨2, 2, by decide, by decide, ⟨Saved98.data⟩⟩
  · exact ⟨3, 3, by decide, by decide, ⟨Saved99.data⟩⟩
  · exact ⟨4, 4, by decide, by decide, ⟨Saved100.data⟩⟩
  · exact ⟨5, 5, by decide, by decide, ⟨Saved101.data⟩⟩
  · exact ⟨6, 6, by decide, by decide, ⟨Saved102.data⟩⟩
  · exact ⟨7, 7, by decide, by decide, ⟨Saved103.data⟩⟩
  · exact ⟨8, 8, by decide, by decide, ⟨Saved104.data⟩⟩
  · exact ⟨9, 9, by decide, by decide, ⟨Saved105.data⟩⟩
  · exact ⟨10, 10, by decide, by decide, ⟨Saved106.data⟩⟩
  · exact ⟨11, 11, by decide, by decide, ⟨Saved107.data⟩⟩
  · exact ⟨12, 12, by decide, by decide, ⟨Saved108.data⟩⟩
  · exact ⟨13, 13, by decide, by decide, ⟨Saved109.data⟩⟩
  · exact ⟨14, 14, by decide, by decide, ⟨Saved110.data⟩⟩
  · exact ⟨15, 15, by decide, by decide, ⟨Saved111.data⟩⟩
  · exact ⟨16, 16, by decide, by decide, ⟨Saved112.data⟩⟩
  · exact ⟨17, 17, by decide, by decide, ⟨Saved113.data⟩⟩
  · exact ⟨18, 18, by decide, by decide, ⟨Saved114.data⟩⟩
  · exact ⟨19, 19, by decide, by decide, ⟨Saved76.data⟩⟩
  · exact ⟨20, 20, by decide, by decide, ⟨Saved77.data⟩⟩
  · exact ⟨21, 21, by decide, by decide, ⟨Saved78.data⟩⟩
  · exact ⟨22, 22, by decide, by decide, ⟨Saved79.data⟩⟩
  · exact ⟨23, 23, by decide, by decide, ⟨Saved80.data⟩⟩
  · exact ⟨24, 24, by decide, by decide, ⟨Saved81.data⟩⟩
  · exact ⟨25, 25, by decide, by decide, ⟨Saved82.data⟩⟩
  · exact ⟨26, 26, by decide, by decide, ⟨Saved83.data⟩⟩
  · exact ⟨27, 27, by decide, by decide, ⟨Saved84.data⟩⟩
  · exact ⟨28, 28, by decide, by decide, ⟨Saved85.data⟩⟩
  · exact ⟨29, 29, by decide, by decide, ⟨Saved86.data⟩⟩
  · exact ⟨30, 30, by decide, by decide, ⟨Saved87.data⟩⟩
  · exact ⟨31, 31, by decide, by decide, ⟨Saved88.data⟩⟩
  · exact ⟨32, 32, by decide, by decide, ⟨Saved89.data⟩⟩
  · exact ⟨33, 33, by decide, by decide, ⟨Saved90.data⟩⟩
  · exact ⟨34, 34, by decide, by decide, ⟨Saved91.data⟩⟩
  · exact ⟨35, 35, by decide, by decide, ⟨Saved92.data⟩⟩
  · exact ⟨36, 36, by decide, by decide, ⟨Saved93.data⟩⟩
  · exact ⟨37, 37, by decide, by decide, ⟨Saved94.data⟩⟩
  · exact ⟨38, 38, by decide, by decide, ⟨Saved95.data⟩⟩
  · exact ⟨39, 39, by decide, by decide, ⟨Saved96.data⟩⟩
  · exact ⟨40, 40, by decide, by decide, ⟨Saved97.data⟩⟩
  · exact ⟨41, 50, by decide, by decide, ⟨Saved74.data⟩⟩
  · exact ⟨41, 50, by decide, by decide, ⟨Saved74.data⟩⟩
  · exact ⟨41, 50, by decide, by decide, ⟨Saved74.data⟩⟩
  · exact ⟨41, 50, by decide, by decide, ⟨Saved74.data⟩⟩
  · exact ⟨41, 50, by decide, by decide, ⟨Saved74.data⟩⟩
  · exact ⟨41, 50, by decide, by decide, ⟨Saved74.data⟩⟩
  · exact ⟨41, 50, by decide, by decide, ⟨Saved74.data⟩⟩
  · exact ⟨41, 50, by decide, by decide, ⟨Saved74.data⟩⟩
  · exact ⟨41, 50, by decide, by decide, ⟨Saved74.data⟩⟩
  · exact ⟨41, 50, by decide, by decide, ⟨Saved74.data⟩⟩
  · exact ⟨51, 56, by decide, by decide, ⟨Saved75.data⟩⟩
  · exact ⟨51, 56, by decide, by decide, ⟨Saved75.data⟩⟩
  · exact ⟨51, 56, by decide, by decide, ⟨Saved75.data⟩⟩
  · exact ⟨51, 56, by decide, by decide, ⟨Saved75.data⟩⟩
  · exact ⟨51, 56, by decide, by decide, ⟨Saved75.data⟩⟩
  · exact ⟨51, 56, by decide, by decide, ⟨Saved75.data⟩⟩

end Lower6960.Prefix6969MiddleTransfer
end Z6969Source1897

-- Source: Research6969.PhysicalChecks182
section Z6969Source1898
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src2912 : Request := ⟨⟨⟨6900,9621,2174,51153⟩,10196763128627200,242895948111878⟩,245,4,1,513967,49⟩
theorem cover2912 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2912) 2579 2434 [2435, 2440, 2453, 2486, 2572, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2913 : Request := ⟨⟨⟨275,383,87,1930⟩,658033868800,625236061⟩,0,4,1,513967,53⟩
theorem cover2913 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2913) 2579 2434 [2443, 2477, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2914 : Request := ⟨⟨⟨325,453,98,2243⟩,1045036793856,1174588250⟩,1,4,1,513967,53⟩
theorem cover2914 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2914) 2579 2434 [2441, 2468, 2556, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2915 : Request := ⟨⟨⟨325,453,98,2387⟩,1045036793856,1174588250⟩,2,4,1,513967,53⟩
theorem cover2915 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2915) 2579 2434 [2441, 2467, 2552, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2916 : Request := ⟨⟨⟨325,453,102,2468⟩,1076928184320,1211360939⟩,3,4,1,513967,53⟩
theorem cover2916 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2916) 2579 2434 [2441, 2467, 2551, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2917 : Request := ⟨⟨⟨400,558,123,2767⟩,1971918995456,2734096379⟩,4,4,1,513967,53⟩
theorem cover2917 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2917) 2579 2434 [2440, 2461, 2526, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2918 : Request := ⟨⟨⟨400,558,123,3079⟩,1971918995456,2734096379⟩,6,4,1,513967,53⟩
theorem cover2918 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2918) 2579 2434 [2440, 2461, 2526, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2919 : Request := ⟨⟨⟨470,655,148,3423⟩,3250957582336,5279398867⟩,8,4,1,513967,53⟩
theorem cover2919 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2919) 2579 2434 [2439, 2457, 2511, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2920 : Request := ⟨⟨⟨690,962,212,5025⟩,10065769922560,23997864317⟩,16,4,1,513967,53⟩
theorem cover2920 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2920) 2579 2434 [2437, 2449, 2483, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2921 : Request := ⟨⟨⟨1000,1394,307,8064⟩,30557599170560,105471636407⟩,32,4,1,513967,53⟩
theorem cover2921 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2921) 2579 2434 [2436, 2445, 2469, 2535, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2922 : Request := ⟨⟨⟨1450,2022,457,11316⟩,94890063298560,475487789910⟩,50,4,1,513967,53⟩
theorem cover2922 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2922) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2923 : Request := ⟨⟨⟨4800,6692,1512,37604⟩,3433136573644800,56871238465897⟩,190,4,1,513967,53⟩
theorem cover2923 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2923) 2579 2434 [2435, 2440, 2453, 2487, 2575, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2924 : Request := ⟨⟨⟨556,772,170,6321⟩,5255817068544,9968090926⟩,10,4,2,513966,2⟩
theorem cover2924 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2924) 2579 2434 [2438, 2452, 2493, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2925 : Request := ⟨⟨⟨556,772,170,6247⟩,5255817068544,9968090926⟩,10,4,2,513966,3⟩
theorem cover2925 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2925) 2579 2434 [2438, 2452, 2493, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2926 : Request := ⟨⟨⟨556,772,170,6099⟩,5255817068544,9968090926⟩,10,4,2,513966,5⟩
theorem cover2926 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2926) 2579 2434 [2438, 2452, 2493, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2927 : Request := ⟨⟨⟨556,772,170,6027⟩,5255817068544,9968090926⟩,10,4,2,513966,6⟩
theorem cover2927 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2927) 2579 2434 [2438, 2452, 2493, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source1898

-- Source: Research6969.PrefixMainDataMiddle0
section Z6969Source1899
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.Middle0
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 9, 1, 0, 0, 0, 0, 1, 13, 0, 0, 3, 21, 20, 3, 0, 0, 0, 0, 3, 24, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2434 (Band.middle).last Prefix6969MiddleHelper.helperBank 128491 3 1 385475 := by
  refine ⟨?_, rank154 6321, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2924⟩⟩
  · intro i; fin_cases i
    · exact free3_1
    · exact free10_1
    · exact free16_1
    · exact free24_1
    · exact free33_3
    · exact free42_4
    · exact free52_1
    · exact free65_1
    · exact free83_3
    · exact free93_1
    · exact free89_5
    · exact free123_1
    · exact free168_1
    · exact free122_1
    · exact free147_1
    · exact free199_1
    · exact free158_1
    · exact free211_1
    · exact free171_1
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 80/100, [273425829, 356396580, 357398106, 357571189, 357751774, 358365782, 188859074, 188866086, 188900511, 125852357, 87998777, 125917758, 76864796, 73151109, 78190865, 94048835, 109203280, 147731751, 230363174], [1328308, 971220, 968471, 967996, 967500, 965815, 2007930, 2007845, 2007430, 3104667, 4523179, 3102836, 5210404, 5484074, 5118681, 4217624, 3611211, 2608589, 1612119],
  ![122281380022680, 1611874418956, 207326856600, 5218715760], 155083913241889002⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4,3,3,3,3,3,6,6,6,9,12,9,14,15,14,12,10,7,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.Middle0
end Z6969Source1899

-- Source: Research6969.PhysicalChecks145
section Z6969Source1900
set_option autoImplicit true
namespace Research6969.PhysicalCatalogue
open Research6969.PhysicalWindow.Compact
open PhysicalWindow
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def src2320 : Request := ⟨⟨⟨1200,1674,355,38163⟩,51296765214720,212765123946⟩,4,3,1,385475,1⟩
theorem cover2320 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2320) 2579 2434 [2436, 2444, 2466, 2527, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2321 : Request := ⟨⟨⟨1450,2023,436,43388⟩,91566841790464,459151377566⟩,6,3,1,385475,1⟩
theorem cover2321 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2321) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2322 : Request := ⟨⟨⟨1750,2442,527,50201⟩,161065121873920,975196209190⟩,8,3,1,385475,1⟩
theorem cover2322 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2322) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2323 : Request := ⟨⟨⟨1750,2442,527,53481⟩,161065121873920,975196209190⟩,10,3,1,385475,1⟩
theorem cover2323 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2323) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2324 : Request := ⟨⟨⟨2100,2930,632,62415⟩,278060332482560,2019119590628⟩,13,3,1,385475,1⟩
theorem cover2324 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2324) 2579 2434 [2435, 2441, 2457, 2499, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2325 : Request := ⟨⟨⟨3200,4465,963,87335⟩,983050615259136,10877088344236⟩,20,3,1,385475,1⟩
theorem cover2325 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2325) 2579 2434 [2435, 2440, 2453, 2487, 2577, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2326 : Request := ⟨⟨⟨5700,7953,1716,165034⟩,5553838907981824,109428971647179⟩,50,3,1,385475,1⟩
theorem cover2326 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2326) 2579 2434 [2435, 2440, 2453, 2487, 2575, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2327 : Request := ⟨⟨⟨1000,1395,296,27818⟩,29722184515584,102755930405⟩,0,3,1,385475,2⟩
theorem cover2327 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2327) 2579 2434 [2437, 2448, 2478, 2562, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2328 : Request := ⟨⟨⟨1000,1395,301,28739⟩,30103476895744,104105680031⟩,1,3,1,385475,2⟩
theorem cover2328 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2328) 2579 2434 [2436, 2445, 2469, 2535, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2329 : Request := ⟨⟨⟨1000,1395,301,30442⟩,30103476895744,104105680031⟩,2,3,1,385475,2⟩
theorem cover2329 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2329) 2579 2434 [2436, 2445, 2469, 2535, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2330 : Request := ⟨⟨⟨1200,1674,361,35783⟩,51955677528064,215563369662⟩,4,3,1,385475,2⟩
theorem cover2330 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2330) 2579 2434 [2436, 2444, 2466, 2526, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2331 : Request := ⟨⟨⟨1450,2023,436,41688⟩,91566841790464,459151377566⟩,6,3,1,385475,2⟩
theorem cover2331 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2331) 2579 2434 [2436, 2444, 2465, 2522, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2332 : Request := ⟨⟨⟨1750,2442,527,51382⟩,161065121873920,975196209190⟩,10,3,1,385475,2⟩
theorem cover2332 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2332) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2333 : Request := ⟨⟨⟨2100,2930,622,61388⟩,274699477319680,1994139134137⟩,13,3,1,385475,2⟩
theorem cover2333 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2333) 2579 2434 [2436, 2444, 2465, 2521, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2334 : Request := ⟨⟨⟨2600,3628,783,76682⟩,527755772952576,4745819470168⟩,20,3,1,385475,2⟩
theorem cover2334 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2334) 2579 2434 [2435, 2440, 2454, 2490, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
def src2335 : Request := ⟨⟨⟨3200,4465,963,91195⟩,983050615259136,10877088344236⟩,25,3,1,385475,2⟩
theorem cover2335 : PhysicalWindow.Cover (PhysicalWindow.Triangular src2335) 2579 2434 [2435, 2440, 2453, 2487, 2577, 2579] := _root_.ZCover.triangleCover2 (by norm_num) (by decide +kernel)
end Research6969.PhysicalCatalogue
end Z6969Source1900

-- Source: Research6969.PrefixRescueDataMiddle0
section Z6969Source1901
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969RescueData.Middle0
open Research6969.PhysicalCatalogue
open Research6969.TransitionBanks
open Lower6960.Prefix6969Rescue
open Lower6960.Prefix6969Main (Band)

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

theorem sources : plan.Sources 2434 (Band.middle).last := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank221 28329
    · exact rank221 29915
    · exact rank220 32425
    · exact rank226 38163
    · exact rank236 43388
    · exact rank245 53481
    · exact rank245 50201
    · exact rank252 62415
    · exact rank303 87335
    · exact rank345 165034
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

def price : EarlyPrice := ⟨3, 1, 9, 100/100, 80/100, ![64317050480, 131064619566, 668759520, 1337517324], 2226934703720729⟩
theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro k; fin_cases k <;> decide +kernel


end Lower6960.Prefix6969RescueData.Middle0
end Z6969Source1901

-- Source: Research6969.PrefixMiddleSaved0
section Z6969Source1902
set_option autoImplicit true
namespace Lower6960.Prefix6969MiddleTransfer.Saved0
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def budget : Budget Lower6960.Prefix6969MainCases.Middle0.price Lower6960.Prefix6969RescueData.Middle0.price :=
  ⟨342, 4301, 223, 3269, false⟩

theorem budget_checked : budget.Valid Lower6960.Prefix6969MainCases.Middle0.plan Lower6960.Prefix6969RescueData.Middle0.plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide, by decide, ?_, ?_⟩
  · intro yes
    cases yes
  · rw [Budget.extra, Budget.adjust]
    rw [Research6969.JointRouted.seedWeight_eq, Research6969.JointRouted.ordWeight_eq 133650 _ (by norm_num)]; decide +kernel

def data : Case 3 1 1 :=
  ⟨Lower6960.Prefix6969MainCases.Middle0.plan, Lower6960.Prefix6969MainCases.Middle0.price, Lower6960.Prefix6969MainCases.Middle0.valid, Lower6960.Prefix6969MainCases.Middle0.priced, Lower6960.Prefix6969MainCases.Middle0.sources,
   Lower6960.Prefix6969RescueData.Middle0.plan, Lower6960.Prefix6969RescueData.Middle0.price, Lower6960.Prefix6969RescueData.Middle0.sources, Lower6960.Prefix6969RescueData.Middle0.priced,
   rfl,rfl,rfl,rfl,budget,budget_checked⟩

end Lower6960.Prefix6969MiddleTransfer.Saved0
end Z6969Source1902

-- Source: Research6969.PrefixMainDataMiddle1
section Z6969Source1903
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

namespace Lower6960.Prefix6969MainCases.Middle1
open Lower6960.Prefix6969Main
open Research6969.TransitionBanks
open Research6969.PhysicalCatalogue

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
  · exact ZGen.Hist.history_step_of_fast_using plan #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 0, 0, 7, 1, 0, 0, 0, 0, 1, 13, 12, 0, 3, 21, 20, 3, 0, 0, 0, 0, 3, 24, 0, 3, 0, 0, 0] (by decide +kernel)

theorem sources : plan.Sources 2434 (Band.middle).last Prefix6969MiddleHelper.helperBank 128491 3 2 385475 := by
  refine ⟨?_, rank154 6247, ?_, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ⟨_, cover2925⟩⟩
  · intro i; fin_cases i
    · exact free3_1
    · exact free10_1
    · exact free16_1
    · exact free24_1
    · exact free28_1
    · exact free33_3
    · exact free42_4
    · exact free52_1
    · exact free65_1
    · exact free83_3
    · exact free83_2
    · exact free123_1
    · exact free122_1
    · exact free147_1
    · exact free199_1
    · exact free158_1
    · exact free211_1
    · exact free171_1
  · unfold HelperSource.WidthGuard; decide +kernel

def price : Pricing := ⟨55/100, 80/100, [273009852, 357282902, 357279163, 357133150, 355390221, 356594952, 356888435, 162501166, 162477607, 162381925, 162428242, 78776582, 78759359, 77611820, 89848447, 103831948, 147236918, 230054071], [1330439, 968787, 968798, 969198, 973982, 970676, 969870, 2362651, 2363043, 2364637, 2363865, 5078167, 5079358, 5158733, 4429762, 3798746, 2616829, 1614664],
  ![122117301968220, 1612209730784, 207048663900, 5259550440], 154480701618878768⟩

theorem priced : price.Valid plan Band.middle := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · have hAB : Lower6960.Prefix6969Main.RatesAB price plan := by decide +kernel
    intro i
    exact ⟨(hAB i).1, (hAB i).2, Pricing.height_from_table Band.middle price plan [4,3,3,3,3,3,3,7,7,7,7,14,14,14,12,11,7,5] (by decide +kernel) i⟩
  · intro k; fin_cases k <;> decide +kernel
  · decide +kernel


end Lower6960.Prefix6969MainCases.Middle1
end Z6969Source1903

end Merged_Z6969Pack0737

end ZMerged_Z6969Pack0737
