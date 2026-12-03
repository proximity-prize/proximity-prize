import ProximityPrize.SubmissionLower.CP_HigherPinnedRescueQuart13
import ProximityPrize.SubmissionLower.CP_HelperRescueGraph
import ProximityPrize.SubmissionLower.CP_Batch_HelperRescueCubic27_aea8d87f220aa39f
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Checkpoint.HigherPinnedPrefix.RescueQuart15
open Checkpoint.MidJoinStockWindow
open Lower6960.EarlyJoinRescue (Plan graphShape)
open Checkpoint.LightPacket (Pricing)

private def row0 : Request := ⟨⟨⟨600,833,181,19788⟩,6533936840704,13362428343⟩,0,4,1,514971,15⟩
private theorem rank0 : P3_7_1.BankOK row0.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row0.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*181) 181=6*6533936840704 := by decide +kernel
    change 6*P1_7_1.nodeRows row0.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*181) 181 at h
    change P1_7_1.nodeRows row0.bank.shape = 6533936840704
    omega
  · exact ZPoleFast.certified_of_fast 833 181 13362428343 (by decide) (by decide +kernel)
private theorem covers0 : Cover (Triangular row0) 2328 2295 [2310, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row1 : Request := ⟨⟨⟨600,833,181,22261⟩,6533936840704,13362428343⟩,1,4,1,514971,15⟩
private theorem rank1 : P3_7_1.BankOK row1.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row1.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*181) 181=6*6533936840704 := by decide +kernel
    change 6*P1_7_1.nodeRows row1.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*181) 181 at h
    change P1_7_1.nodeRows row1.bank.shape = 6533936840704
    omega
  · exact ZPoleFast.certified_of_fast 833 181 13362428343 (by decide) (by decide +kernel)
private theorem covers1 : Cover (Triangular row1) 2328 2295 [2297, 2306, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row2 : Request := ⟨⟨⟨800,1116,245,22261⟩,15634922209280,43283555522⟩,2,4,1,514971,15⟩
private theorem rank2 : P3_7_1.BankOK row2.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row2.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (800-2*245) 245=6*15634922209280 := by decide +kernel
    change 6*P1_7_1.nodeRows row2.bank.shape = 262144*P1_7_1_2.sixPerNode (800-2*245) 245 at h
    change P1_7_1.nodeRows row2.bank.shape = 15634922209280
    omega
  · exact ZPoleFast.certified_of_fast 1116 245 43283555522 (by decide) (by decide +kernel)
private theorem covers2 : Cover (Triangular row2) 2328 2295 [2315, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row3 : Request := ⟨⟨⟨800,1116,245,25043⟩,15634922209280,43283555522⟩,3,4,1,514971,15⟩
private theorem rank3 : P3_7_1.BankOK row3.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row3.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (800-2*245) 245=6*15634922209280 := by decide +kernel
    change 6*P1_7_1.nodeRows row3.bank.shape = 262144*P1_7_1_2.sixPerNode (800-2*245) 245 at h
    change P1_7_1.nodeRows row3.bank.shape = 15634922209280
    omega
  · exact ZPoleFast.certified_of_fast 1116 245 43283555522 (by decide) (by decide +kernel)
private theorem covers3 : Cover (Triangular row3) 2328 2295 [2314, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row4 : Request := ⟨⟨⟨940,1307,284,25043⟩,25082189578240,80691721413⟩,4,4,1,514971,15⟩
private theorem rank4 : P3_7_1.BankOK row4.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row4.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (940-2*284) 284=6*25082189578240 := by decide +kernel
    change 6*P1_7_1.nodeRows row4.bank.shape = 262144*P1_7_1_2.sixPerNode (940-2*284) 284 at h
    change P1_7_1.nodeRows row4.bank.shape = 25082189578240
    omega
  · exact ZPoleFast.certified_of_fast 1307 284 80691721413 (by decide) (by decide +kernel)
private theorem covers4 : Cover (Triangular row4) 2328 2295 [2307, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row5 : Request := ⟨⟨⟨1050,1465,321,25043⟩,35254032400384,128113210998⟩,5,4,1,514971,15⟩
private theorem rank5 : P3_7_1.BankOK row5.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row5.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1050-2*321) 321=6*35254032400384 := by decide +kernel
    change 6*P1_7_1.nodeRows row5.bank.shape = 262144*P1_7_1_2.sixPerNode (1050-2*321) 321 at h
    change P1_7_1.nodeRows row5.bank.shape = 35254032400384
    omega
  · exact ZPoleFast.certified_of_fast 1465 321 128113210998 (by decide) (by decide +kernel)
private theorem covers5 : Cover (Triangular row5) 2328 2295 [2296, 2302, 2320, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row6 : Request := ⟨⟨⟨1050,1465,321,28173⟩,35254032400384,128113210998⟩,6,4,1,514971,15⟩
private theorem rank6 : P3_7_1.BankOK row6.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row6.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1050-2*321) 321=6*35254032400384 := by decide +kernel
    change 6*P1_7_1.nodeRows row6.bank.shape = 262144*P1_7_1_2.sixPerNode (1050-2*321) 321 at h
    change P1_7_1.nodeRows row6.bank.shape = 35254032400384
    omega
  · exact ZPoleFast.certified_of_fast 1465 321 128113210998 (by decide) (by decide +kernel)
private theorem covers6 : Cover (Triangular row6) 2328 2295 [2305, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row7 : Request := ⟨⟨⟨1050,1465,321,31694⟩,35254032400384,128113210998⟩,7,4,1,514971,15⟩
private theorem rank7 : P3_7_1.BankOK row7.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row7.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1050-2*321) 321=6*35254032400384 := by decide +kernel
    change 6*P1_7_1.nodeRows row7.bank.shape = 262144*P1_7_1_2.sixPerNode (1050-2*321) 321 at h
    change P1_7_1.nodeRows row7.bank.shape = 35254032400384
    omega
  · exact ZPoleFast.certified_of_fast 1465 321 128113210998 (by decide) (by decide +kernel)
private theorem covers7 : Cover (Triangular row7) 2328 2295 [2311, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row8 : Request := ⟨⟨⟨1050,1465,321,35655⟩,35254032400384,128113210998⟩,9,4,1,514971,15⟩
private theorem rank8 : P3_7_1.BankOK row8.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row8.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1050-2*321) 321=6*35254032400384 := by decide +kernel
    change 6*P1_7_1.nodeRows row8.bank.shape = 262144*P1_7_1_2.sixPerNode (1050-2*321) 321 at h
    change P1_7_1.nodeRows row8.bank.shape = 35254032400384
    omega
  · exact ZPoleFast.certified_of_fast 1465 321 128113210998 (by decide) (by decide +kernel)
private theorem covers8 : Cover (Triangular row8) 2328 2295 [2297, 2306, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row9 : Request := ⟨⟨⟨1150,1600,358,35655⟩,46937775538176,185171638689⟩,10,4,1,514971,15⟩
private theorem rank9 : P3_7_1.BankOK row9.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row9.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1150-2*358) 358=6*46937775538176 := by decide +kernel
    change 6*P1_7_1.nodeRows row9.bank.shape = 262144*P1_7_1_2.sixPerNode (1150-2*358) 358 at h
    change P1_7_1.nodeRows row9.bank.shape = 46937775538176
    omega
  · exact ZPoleFast.certified_of_fast 1600 358 185171638689 (by decide) (by decide +kernel)
private theorem covers9 : Cover (Triangular row9) 2328 2295 [2296, 2302, 2320, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row10 : Request := ⟨⟨⟨1450,2023,444,40111⟩,92840432762880,465695909195⟩,13,4,1,514971,15⟩
private theorem rank10 : P3_7_1.BankOK row10.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row10.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1450-2*444) 444=6*92840432762880 := by decide +kernel
    change 6*P1_7_1.nodeRows row10.bank.shape = 262144*P1_7_1_2.sixPerNode (1450-2*444) 444 at h
    change P1_7_1.nodeRows row10.bank.shape = 92840432762880
    omega
  · exact ZPoleFast.certified_of_fast 2023 444 465695909195 (by decide) (by decide +kernel)
private theorem covers10 : Cover (Triangular row10) 2328 2295 [2303, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row11 : Request := ⟨⟨⟨2100,2926,653,45124⟩,285047505289216,2062049548284⟩,18,4,1,514971,15⟩
private theorem rank11 : P3_7_1.BankOK row11.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row11.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2100-2*653) 653=6*285047505289216 := by decide +kernel
    change 6*P1_7_1.nodeRows row11.bank.shape = 262144*P1_7_1_2.sixPerNode (2100-2*653) 653 at h
    change P1_7_1.nodeRows row11.bank.shape = 285047505289216
    omega
  · exact ZPoleFast.certified_of_fast 2926 653 2062049548284 (by decide) (by decide +kernel)
private theorem covers11 : Cover (Triangular row11) 2328 2295 [2295, 2298, 2306, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row12 : Request := ⟨⟨⟨1450,2022,444,57109⟩,92840432762880,464955448775⟩,18,4,1,514971,15⟩
private theorem rank12 : P3_7_1.BankOK row12.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row12.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1450-2*444) 444=6*92840432762880 := by decide +kernel
    change 6*P1_7_1.nodeRows row12.bank.shape = 262144*P1_7_1_2.sixPerNode (1450-2*444) 444 at h
    change P1_7_1.nodeRows row12.bank.shape = 92840432762880
    omega
  · exact ZPoleFast.certified_of_fast 2022 444 464955448775 (by decide) (by decide +kernel)
private theorem covers12 : Cover (Triangular row12) 2328 2295 [2300, 2318, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row13 : Request := ⟨⟨⟨1800,2511,551,72277⟩,177448753823744,1104314562345⟩,25,4,1,514971,15⟩
private theorem rank13 : P3_7_1.BankOK row13.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row13.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1800-2*551) 551=6*177448753823744 := by decide +kernel
    change 6*P1_7_1.nodeRows row13.bank.shape = 262144*P1_7_1_2.sixPerNode (1800-2*551) 551 at h
    change P1_7_1.nodeRows row13.bank.shape = 177448753823744
    omega
  · exact ZPoleFast.certified_of_fast 2511 551 1104314562345 (by decide) (by decide +kernel)
private theorem covers13 : Cover (Triangular row13) 2328 2295 [2301, 2322, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row14 : Request := ⟨⟨⟨2850,3976,872,72277⟩,703417311559680,6930671589232⟩,34,4,1,514971,15⟩
private theorem rank14 : P3_7_1.BankOK row14.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row14.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2850-2*872) 872=6*703417311559680 := by decide +kernel
    change 6*P1_7_1.nodeRows row14.bank.shape = 262144*P1_7_1_2.sixPerNode (2850-2*872) 872 at h
    change P1_7_1.nodeRows row14.bank.shape = 703417311559680
    omega
  · exact ZPoleFast.certified_of_fast 3976 872 6930671589232 (by decide) (by decide +kernel)
private theorem covers14 : Cover (Triangular row14) 2328 2295 [2296, 2301, 2316, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row15 : Request := ⟨⟨⟨1800,2510,551,208621⟩,177448753823744,1102899605473⟩,34,4,1,514971,15⟩
private theorem rank15 : P3_7_1.BankOK row15.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row15.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1800-2*551) 551=6*177448753823744 := by decide +kernel
    change 6*P1_7_1.nodeRows row15.bank.shape = 262144*P1_7_1_2.sixPerNode (1800-2*551) 551 at h
    change P1_7_1.nodeRows row15.bank.shape = 177448753823744
    omega
  · exact ZPoleFast.certified_of_fast 2510 551 1102899605473 (by decide) (by decide +kernel)
private theorem covers15 : Cover (Triangular row15) 2328 2295 [2298, 2310, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

def plan : Plan where
  count := 16
  positive := by decide
  primeShape := graphShape 4 20
  bank i := ![row0.bank, row1.bank, row2.bank, row3.bank, row4.bank, row5.bank, row6.bank, row7.bank, row8.bank, row9.bank, row10.bank, row11.bank, row12.bank, row13.bank, row14.bank, row15.bank] i
  reserve i := ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 18, 18, 25, 34, 34] i
  reserve_zero := by decide
  reserve_small := by intro i; fin_cases i <;> decide
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide
  initial_small := by intro k; fin_cases k <;> decide
  degree := 4
  slopeFloor := 1
  physicalFloor := 514971
  seedFloor := 15

theorem sources : plan.Sources 2295 2328 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact rank0
    · exact rank1
    · exact rank2
    · exact rank3
    · exact rank4
    · exact rank5
    · exact rank6
    · exact rank7
    · exact rank8
    · exact rank9
    · exact rank10
    · exact rank11
    · exact rank12
    · exact rank13
    · exact rank14
    · exact rank15
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; unfold Lower6960.HelperSource.WidthGuard; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact ⟨_,covers0⟩
    · exact ⟨_,covers1⟩
    · exact ⟨_,covers2⟩
    · exact ⟨_,covers3⟩
    · exact ⟨_,covers4⟩
    · exact ⟨_,covers5⟩
    · exact ⟨_,covers6⟩
    · exact ⟨_,covers7⟩
    · exact ⟨_,covers8⟩
    · exact ⟨_,covers9⟩
    · exact ⟨_,covers10⟩
    · exact ⟨_,covers11⟩
    · exact ⟨_,covers12⟩
    · exact ⟨_,covers13⟩
    · exact ⟨_,covers14⟩
    · exact ⟨_,covers15⟩

def price : Pricing := ⟨2/5, 0,
  [63235124, 65196237, 58453038, 61950863, 61785913, 55101558, 53026798, 61812350, 64482218, 69823148, 62081427, 45512169, 55564407, 69103916, 44236303, 81034272],
  [6363001, 6162060, 6894658, 6494590, 6511492, 7327344, 7622918, 6508783, 6235220, 5738582, 6481212, 8913992, 7264519, 5803738, 9176848, 4918862], ![43014612263040, 2877146876088, 72930844800, 5060859536], 22502449138657432⟩

theorem priced : HelperRescue.Priced price plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro k; fin_cases k <;> decide +kernel

def certificate : HelperRescue.SlopeOne 14 4 4 20 where
  plan := plan
  price := price
  sources := sources
  priced := priced
  shape_eq := rfl
  slope_eq := rfl
  degree_eq := rfl
  seed_eq := rfl
  floor_eq := by decide
  gradeCap := 118
  seedCap := 2563
  fee := 32167137724713832
  grade_bound := by decide +kernel
  seed_bound := by decide +kernel
  closes := by decide +kernel

#print axioms certificate

end Checkpoint.HigherPinnedPrefix.RescueQuart15
