import ProximityPrize.SubmissionLower.CP_HigherPinnedRescueQuart41
import ProximityPrize.SubmissionLower.CP_HelperRescueGraph
import ProximityPrize.SubmissionLower.CP_Batch_HelperRescueCubic27_aea8d87f220aa39f
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Checkpoint.HigherPinnedPrefix.RescueFive
open Checkpoint.MidJoinStockWindow
open Lower6960.EarlyJoinRescue (Plan graphShape)
open Checkpoint.LightPacket (Pricing)

private def row0 : Request := ⟨⟨⟨460,637,143,10983⟩,3019150196736,4700599764⟩,0,5,1,643714,11⟩
private theorem rank0 : P3_7_1.BankOK row0.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row0.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (460-2*143) 143=6*3019150196736 := by decide +kernel
    change 6*P1_7_1.nodeRows row0.bank.shape = 262144*P1_7_1_2.sixPerNode (460-2*143) 143 at h
    change P1_7_1.nodeRows row0.bank.shape = 3019150196736
    omega
  · exact ZPoleFast.certified_of_fast 637 143 4700599764 (by decide) (by decide +kernel)
private theorem covers0 : Cover (Triangular row0) 2328 2295 [2306, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row1 : Request := ⟨⟨⟨460,637,143,12355⟩,3019150196736,4700599764⟩,1,5,1,643714,11⟩
private theorem rank1 : P3_7_1.BankOK row1.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row1.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (460-2*143) 143=6*3019150196736 := by decide +kernel
    change 6*P1_7_1.nodeRows row1.bank.shape = 262144*P1_7_1_2.sixPerNode (460-2*143) 143 at h
    change P1_7_1.nodeRows row1.bank.shape = 3019150196736
    omega
  · exact ZPoleFast.certified_of_fast 637 143 4700599764 (by decide) (by decide +kernel)
private theorem covers1 : Cover (Triangular row1) 2328 2295 [2299, 2317, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row2 : Request := ⟨⟨⟨600,837,184,13899⟩,6615717642240,13743840558⟩,3,5,1,643714,11⟩
private theorem rank2 : P3_7_1.BankOK row2.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row2.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*184) 184=6*6615717642240 := by decide +kernel
    change 6*P1_7_1.nodeRows row2.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*184) 184 at h
    change P1_7_1.nodeRows row2.bank.shape = 6615717642240
    omega
  · exact ZPoleFast.certified_of_fast 837 184 13743840558 (by decide) (by decide +kernel)
private theorem covers2 : Cover (Triangular row2) 2328 2295 [2296, 2302, 2322, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row3 : Request := ⟨⟨⟨420,586,129,13899⟩,2279474462720,3319794917⟩,1,5,1,643714,11⟩
private theorem rank3 : P3_7_1.BankOK row3.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row3.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (420-2*129) 129=6*2279474462720 := by decide +kernel
    change 6*P1_7_1.nodeRows row3.bank.shape = 262144*P1_7_1_2.sixPerNode (420-2*129) 129 at h
    change P1_7_1.nodeRows row3.bank.shape = 2279474462720
    omega
  · exact ZPoleFast.certified_of_fast 586 129 3319794917 (by decide) (by decide +kernel)
private theorem covers3 : Cover (Triangular row3) 2328 2295 [2305, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row4 : Request := ⟨⟨⟨600,837,184,15636⟩,6615717642240,13743840558⟩,4,5,1,643714,11⟩
private theorem rank4 : P3_7_1.BankOK row4.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row4.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*184) 184=6*6615717642240 := by decide +kernel
    change 6*P1_7_1.nodeRows row4.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*184) 184 at h
    change P1_7_1.nodeRows row4.bank.shape = 6615717642240
    omega
  · exact ZPoleFast.certified_of_fast 837 184 13743840558 (by decide) (by decide +kernel)
private theorem covers4 : Cover (Triangular row4) 2328 2295 [2302, 2327, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row5 : Request := ⟨⟨⟨600,837,184,17590⟩,6615717642240,13743840558⟩,5,5,1,643714,11⟩
private theorem rank5 : P3_7_1.BankOK row5.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row5.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*184) 184=6*6615717642240 := by decide +kernel
    change 6*P1_7_1.nodeRows row5.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*184) 184 at h
    change P1_7_1.nodeRows row5.bank.shape = 6615717642240
    omega
  · exact ZPoleFast.certified_of_fast 837 184 13743840558 (by decide) (by decide +kernel)
private theorem covers5 : Cover (Triangular row5) 2328 2295 [2303, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row6 : Request := ⟨⟨⟨600,837,184,19788⟩,6615717642240,13743840558⟩,6,5,1,643714,11⟩
private theorem rank6 : P3_7_1.BankOK row6.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row6.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*184) 184=6*6615717642240 := by decide +kernel
    change 6*P1_7_1.nodeRows row6.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*184) 184 at h
    change P1_7_1.nodeRows row6.bank.shape = 6615717642240
    omega
  · exact ZPoleFast.certified_of_fast 837 184 13743840558 (by decide) (by decide +kernel)
private theorem covers6 : Cover (Triangular row6) 2328 2295 [2301, 2323, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row7 : Request := ⟨⟨⟨600,837,184,22261⟩,6615717642240,13743840558⟩,7,5,1,643714,11⟩
private theorem rank7 : P3_7_1.BankOK row7.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row7.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*184) 184=6*6615717642240 := by decide +kernel
    change 6*P1_7_1.nodeRows row7.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*184) 184 at h
    change P1_7_1.nodeRows row7.bank.shape = 6615717642240
    omega
  · exact ZPoleFast.certified_of_fast 837 184 13743840558 (by decide) (by decide +kernel)
private theorem covers7 : Cover (Triangular row7) 2328 2295 [2295, 2298, 2308, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row8 : Request := ⟨⟨⟨800,1116,245,19788⟩,15634922209280,43283555522⟩,8,5,1,643714,11⟩
private theorem rank8 : P3_7_1.BankOK row8.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row8.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (800-2*245) 245=6*15634922209280 := by decide +kernel
    change 6*P1_7_1.nodeRows row8.bank.shape = 262144*P1_7_1_2.sixPerNode (800-2*245) 245 at h
    change P1_7_1.nodeRows row8.bank.shape = 15634922209280
    omega
  · exact ZPoleFast.certified_of_fast 1116 245 43283555522 (by decide) (by decide +kernel)
private theorem covers8 : Cover (Triangular row8) 2328 2295 [2304, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row9 : Request := ⟨⟨⟨800,1116,245,22261⟩,15634922209280,43283555522⟩,9,5,1,643714,11⟩
private theorem rank9 : P3_7_1.BankOK row9.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row9.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (800-2*245) 245=6*15634922209280 := by decide +kernel
    change 6*P1_7_1.nodeRows row9.bank.shape = 262144*P1_7_1_2.sixPerNode (800-2*245) 245 at h
    change P1_7_1.nodeRows row9.bank.shape = 15634922209280
    omega
  · exact ZPoleFast.certified_of_fast 1116 245 43283555522 (by decide) (by decide +kernel)
private theorem covers9 : Cover (Triangular row9) 2328 2295 [2315, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row10 : Request := ⟨⟨⟨750,1042,227,25043⟩,12773446123520,32716945490⟩,10,5,1,643714,11⟩
private theorem rank10 : P3_7_1.BankOK row10.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row10.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (750-2*227) 227=6*12773446123520 := by decide +kernel
    change 6*P1_7_1.nodeRows row10.bank.shape = 262144*P1_7_1_2.sixPerNode (750-2*227) 227 at h
    change P1_7_1.nodeRows row10.bank.shape = 12773446123520
    omega
  · exact ZPoleFast.certified_of_fast 1042 227 32716945490 (by decide) (by decide +kernel)
private theorem covers10 : Cover (Triangular row10) 2328 2295 [2301, 2323, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row11 : Request := ⟨⟨⟨1050,1464,321,28173⟩,35254032400384,127832068612⟩,15,5,1,643714,11⟩
private theorem rank11 : P3_7_1.BankOK row11.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row11.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1050-2*321) 321=6*35254032400384 := by decide +kernel
    change 6*P1_7_1.nodeRows row11.bank.shape = 262144*P1_7_1_2.sixPerNode (1050-2*321) 321 at h
    change P1_7_1.nodeRows row11.bank.shape = 35254032400384
    omega
  · exact ZPoleFast.certified_of_fast 1464 321 127832068612 (by decide) (by decide +kernel)
private theorem covers11 : Cover (Triangular row11) 2328 2295 [2306, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row12 : Request := ⟨⟨⟨1150,1600,347,31694⟩,45840589127680,180737114727⟩,18,5,1,643714,11⟩
private theorem rank12 : P3_7_1.BankOK row12.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row12.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1150-2*347) 347=6*45840589127680 := by decide +kernel
    change 6*P1_7_1.nodeRows row12.bank.shape = 262144*P1_7_1_2.sixPerNode (1150-2*347) 347 at h
    change P1_7_1.nodeRows row12.bank.shape = 45840589127680
    omega
  · exact ZPoleFast.certified_of_fast 1600 347 180737114727 (by decide) (by decide +kernel)
private theorem covers12 : Cover (Triangular row12) 2328 2295 [2296, 2302, 2320, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row13 : Request := ⟨⟨⟨940,1307,292,40111⟩,25615532032000,82450421965⟩,18,5,1,643714,11⟩
private theorem rank13 : P3_7_1.BankOK row13.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row13.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (940-2*292) 292=6*25615532032000 := by decide +kernel
    change 6*P1_7_1.nodeRows row13.bank.shape = 262144*P1_7_1_2.sixPerNode (940-2*292) 292 at h
    change P1_7_1.nodeRows row13.bank.shape = 25615532032000
    omega
  · exact ZPoleFast.certified_of_fast 1307 292 82450421965 (by decide) (by decide +kernel)
private theorem covers13 : Cover (Triangular row13) 2328 2295 [2305, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row14 : Request := ⟨⟨⟨1750,2437,544,40111⟩,164993235681280,993007122883⟩,29,5,1,643714,11⟩
private theorem rank14 : P3_7_1.BankOK row14.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row14.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1750-2*544) 544=6*164993235681280 := by decide +kernel
    change 6*P1_7_1.nodeRows row14.bank.shape = 262144*P1_7_1_2.sixPerNode (1750-2*544) 544 at h
    change P1_7_1.nodeRows row14.bank.shape = 164993235681280
    omega
  · exact ZPoleFast.certified_of_fast 2437 544 993007122883 (by decide) (by decide +kernel)
private theorem covers14 : Cover (Triangular row14) 2328 2295 [2297, 2306, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row15 : Request := ⟨⟨⟨2300,3208,704,64247⟩,369969130373120,2940051397855⟩,48,5,1,643714,11⟩
private theorem rank15 : P3_7_1.BankOK row15.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row15.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2300-2*704) 704=6*369969130373120 := by decide +kernel
    change 6*P1_7_1.nodeRows row15.bank.shape = 262144*P1_7_1_2.sixPerNode (2300-2*704) 704 at h
    change P1_7_1.nodeRows row15.bank.shape = 369969130373120
    omega
  · exact ZPoleFast.certified_of_fast 3208 704 2940051397855 (by decide) (by decide +kernel)
private theorem covers15 : Cover (Triangular row15) 2328 2295 [2297, 2305, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row16 : Request := ⟨⟨⟨1800,2510,551,102908⟩,177448753823744,1102899605473⟩,48,5,1,643714,11⟩
private theorem rank16 : P3_7_1.BankOK row16.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row16.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1800-2*551) 551=6*177448753823744 := by decide +kernel
    change 6*P1_7_1.nodeRows row16.bank.shape = 262144*P1_7_1_2.sixPerNode (1800-2*551) 551 at h
    change P1_7_1.nodeRows row16.bank.shape = 177448753823744
    omega
  · exact ZPoleFast.certified_of_fast 2510 551 1102899605473 (by decide) (by decide +kernel)
private theorem covers16 : Cover (Triangular row16) 2328 2295 [2303, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row17 : Request := ⟨⟨⟨2700,3761,840,234698⟩,605764266229760,5628637917726⟩,85,5,1,643714,11⟩
private theorem rank17 : P3_7_1.BankOK row17.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row17.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2700-2*840) 840=6*605764266229760 := by decide +kernel
    change 6*P1_7_1.nodeRows row17.bank.shape = 262144*P1_7_1_2.sixPerNode (2700-2*840) 840 at h
    change P1_7_1.nodeRows row17.bank.shape = 605764266229760
    omega
  · exact ZPoleFast.certified_of_fast 3761 840 5628637917726 (by decide) (by decide +kernel)
private theorem covers17 : Cover (Triangular row17) 2328 2295 [2299, 2314, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

def plan : Plan where
  count := 18
  positive := by decide
  primeShape := graphShape 5 52
  bank i := ![row0.bank, row1.bank, row2.bank, row3.bank, row4.bank, row5.bank, row6.bank, row7.bank, row8.bank, row9.bank, row10.bank, row11.bank, row12.bank, row13.bank, row14.bank, row15.bank, row16.bank, row17.bank] i
  reserve i := ![0, 1, 3, 1, 4, 5, 6, 7, 8, 9, 10, 15, 18, 18, 29, 48, 48, 85] i
  reserve_zero := by decide
  reserve_small := by intro i; fin_cases i <;> decide
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide
  initial_small := by intro k; fin_cases k <;> decide
  degree := 5
  slopeFloor := 1
  physicalFloor := 643714
  seedFloor := 11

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
    · exact rank16
    · exact rank17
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
    · exact ⟨_,covers16⟩
    · exact ⟨_,covers17⟩

def price : Pricing := ⟨9/20, 0,
  [58370679, 61555759, 46988485, 61480117, 58881285, 58427905, 65850031, 71586124, 71551724, 63709491, 70029861, 64730419, 53871577, 74750282, 61916431, 48714572, 73335545, 87016986],
  [6904199, 6537643, 8629658, 6546346, 6845382, 6897550, 6098511, 5598112, 5600845, 6314396, 5721757, 6209789, 7502570, 5346721, 6498118, 8316916, 5459121, 4564176], ![46190356508520, 2708519686344, 78315287400, 4585661640], 15897265290544489⟩

theorem priced : HelperRescue.Priced price plan := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro k; fin_cases k <;> decide +kernel

def certificate : HelperRescue.SlopeOne 10 5 5 52 where
  plan := plan
  price := price
  sources := sources
  priced := priced
  shape_eq := rfl
  slope_eq := rfl
  degree_eq := rfl
  seed_eq := rfl
  floor_eq := by decide
  gradeCap := 82
  seedCap := 2058
  fee := 22352993788318729
  grade_bound := by decide +kernel
  seed_bound := by decide +kernel
  closes := by decide +kernel

#print axioms certificate

end Checkpoint.HigherPinnedPrefix.RescueFive
