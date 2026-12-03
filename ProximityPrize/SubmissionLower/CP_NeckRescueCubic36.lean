import ProximityPrize.SubmissionLower.CP_NeckRescueCubic21
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
namespace Checkpoint.NeckRescue.Cubic36
open Checkpoint.MidJoinStockWindow
open Lower6960.EarlyJoinRescue (Plan)
open Checkpoint.LightPacket (Pricing)

private def row0 : Request := ⟨⟨⟨460,637,143,4817⟩,3019150196736,4700599764⟩,0,3,1,386213,36⟩
private theorem rank0 : P3_7_1.BankOK row0.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row0.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (460-2*143) 143=6*3019150196736 := by decide +kernel
    change 6*P1_7_1.nodeRows row0.bank.shape = 262144*P1_7_1_2.sixPerNode (460-2*143) 143 at h
    change P1_7_1.nodeRows row0.bank.shape = 3019150196736
    omega
  · exact ZPoleFast.certified_of_fast 637 143 4700599764 (by decide) (by decide +kernel)
private theorem covers0 : Cover (Triangular row0) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row1 : Request := ⟨⟨⟨460,637,143,6096⟩,3019150196736,4700599764⟩,1,3,1,386213,36⟩
private theorem rank1 : P3_7_1.BankOK row1.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row1.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (460-2*143) 143=6*3019150196736 := by decide +kernel
    change 6*P1_7_1.nodeRows row1.bank.shape = 262144*P1_7_1_2.sixPerNode (460-2*143) 143 at h
    change P1_7_1.nodeRows row1.bank.shape = 3019150196736
    omega
  · exact ZPoleFast.certified_of_fast 637 143 4700599764 (by decide) (by decide +kernel)
private theorem covers1 : Cover (Triangular row1) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row2 : Request := ⟨⟨⟨600,837,184,6096⟩,6615717642240,13743840558⟩,2,3,1,386213,36⟩
private theorem rank2 : P3_7_1.BankOK row2.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row2.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*184) 184=6*6615717642240 := by decide +kernel
    change 6*P1_7_1.nodeRows row2.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*184) 184 at h
    change P1_7_1.nodeRows row2.bank.shape = 6615717642240
    omega
  · exact ZPoleFast.certified_of_fast 837 184 13743840558 (by decide) (by decide +kernel)
private theorem covers2 : Cover (Triangular row2) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row3 : Request := ⟨⟨⟨600,833,187,6858⟩,6696953446400,13704136999⟩,4,3,1,386213,36⟩
private theorem rank3 : P3_7_1.BankOK row3.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row3.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*187) 187=6*6696953446400 := by decide +kernel
    change 6*P1_7_1.nodeRows row3.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*187) 187 at h
    change P1_7_1.nodeRows row3.bank.shape = 6696953446400
    omega
  · exact ZPoleFast.certified_of_fast 833 187 13704136999 (by decide) (by decide +kernel)
private theorem covers3 : Cover (Triangular row3) 2333 2329 [2331, 2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row4 : Request := ⟨⟨⟨600,833,187,6858⟩,6696953446400,13704136999⟩,4,3,1,386213,36⟩
private theorem rank4 : P3_7_1.BankOK row4.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row4.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*187) 187=6*6696953446400 := by decide +kernel
    change 6*P1_7_1.nodeRows row4.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*187) 187 at h
    change P1_7_1.nodeRows row4.bank.shape = 6696953446400
    omega
  · exact ZPoleFast.certified_of_fast 833 187 13704136999 (by decide) (by decide +kernel)
private theorem covers4 : Cover (Triangular row4) 2333 2329 [2331, 2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row5 : Request := ⟨⟨⟨600,837,184,6096⟩,6615717642240,13743840558⟩,2,3,1,386213,36⟩
private theorem rank5 : P3_7_1.BankOK row5.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row5.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*184) 184=6*6615717642240 := by decide +kernel
    change 6*P1_7_1.nodeRows row5.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*184) 184 at h
    change P1_7_1.nodeRows row5.bank.shape = 6615717642240
    omega
  · exact ZPoleFast.certified_of_fast 837 184 13743840558 (by decide) (by decide +kernel)
private theorem covers5 : Cover (Triangular row5) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row6 : Request := ⟨⟨⟨800,1116,245,7715⟩,15634922209280,43283555522⟩,6,3,1,386213,36⟩
private theorem rank6 : P3_7_1.BankOK row6.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row6.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (800-2*245) 245=6*15634922209280 := by decide +kernel
    change 6*P1_7_1.nodeRows row6.bank.shape = 262144*P1_7_1_2.sixPerNode (800-2*245) 245 at h
    change P1_7_1.nodeRows row6.bank.shape = 15634922209280
    omega
  · exact ZPoleFast.certified_of_fast 1116 245 43283555522 (by decide) (by decide +kernel)
private theorem covers6 : Cover (Triangular row6) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row7 : Request := ⟨⟨⟨800,1116,245,8679⟩,15634922209280,43283555522⟩,7,3,1,386213,36⟩
private theorem rank7 : P3_7_1.BankOK row7.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row7.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (800-2*245) 245=6*15634922209280 := by decide +kernel
    change 6*P1_7_1.nodeRows row7.bank.shape = 262144*P1_7_1_2.sixPerNode (800-2*245) 245 at h
    change P1_7_1.nodeRows row7.bank.shape = 15634922209280
    omega
  · exact ZPoleFast.certified_of_fast 1116 245 43283555522 (by decide) (by decide +kernel)
private theorem covers7 : Cover (Triangular row7) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row8 : Request := ⟨⟨⟨800,1116,245,9763⟩,15634922209280,43283555522⟩,8,3,1,386213,36⟩
private theorem rank8 : P3_7_1.BankOK row8.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row8.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (800-2*245) 245=6*15634922209280 := by decide +kernel
    change 6*P1_7_1.nodeRows row8.bank.shape = 262144*P1_7_1_2.sixPerNode (800-2*245) 245 at h
    change P1_7_1.nodeRows row8.bank.shape = 15634922209280
    omega
  · exact ZPoleFast.certified_of_fast 1116 245 43283555522 (by decide) (by decide +kernel)
private theorem covers8 : Cover (Triangular row8) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row9 : Request := ⟨⟨⟨800,1116,245,10983⟩,15634922209280,43283555522⟩,9,3,1,386213,36⟩
private theorem rank9 : P3_7_1.BankOK row9.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row9.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (800-2*245) 245=6*15634922209280 := by decide +kernel
    change 6*P1_7_1.nodeRows row9.bank.shape = 262144*P1_7_1_2.sixPerNode (800-2*245) 245 at h
    change P1_7_1.nodeRows row9.bank.shape = 15634922209280
    omega
  · exact ZPoleFast.certified_of_fast 1116 245 43283555522 (by decide) (by decide +kernel)
private theorem covers9 : Cover (Triangular row9) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row10 : Request := ⟨⟨⟨940,1307,292,9763⟩,25615532032000,82450421965⟩,10,3,1,386213,36⟩
private theorem rank10 : P3_7_1.BankOK row10.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row10.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (940-2*292) 292=6*25615532032000 := by decide +kernel
    change 6*P1_7_1.nodeRows row10.bank.shape = 262144*P1_7_1_2.sixPerNode (940-2*292) 292 at h
    change P1_7_1.nodeRows row10.bank.shape = 25615532032000
    omega
  · exact ZPoleFast.certified_of_fast 1307 292 82450421965 (by decide) (by decide +kernel)
private theorem covers10 : Cover (Triangular row10) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row11 : Request := ⟨⟨⟨1050,1465,321,12355⟩,35254032400384,128113210998⟩,13,3,1,386213,36⟩
private theorem rank11 : P3_7_1.BankOK row11.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row11.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1050-2*321) 321=6*35254032400384 := by decide +kernel
    change 6*P1_7_1.nodeRows row11.bank.shape = 262144*P1_7_1_2.sixPerNode (1050-2*321) 321 at h
    change P1_7_1.nodeRows row11.bank.shape = 35254032400384
    omega
  · exact ZPoleFast.certified_of_fast 1465 321 128113210998 (by decide) (by decide +kernel)
private theorem covers11 : Cover (Triangular row11) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row12 : Request := ⟨⟨⟨1150,1600,358,15636⟩,46937775538176,185171638689⟩,18,3,1,386213,36⟩
private theorem rank12 : P3_7_1.BankOK row12.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row12.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1150-2*358) 358=6*46937775538176 := by decide +kernel
    change 6*P1_7_1.nodeRows row12.bank.shape = 262144*P1_7_1_2.sixPerNode (1150-2*358) 358 at h
    change P1_7_1.nodeRows row12.bank.shape = 46937775538176
    omega
  · exact ZPoleFast.certified_of_fast 1600 358 185171638689 (by decide) (by decide +kernel)
private theorem covers12 : Cover (Triangular row12) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row13 : Request := ⟨⟨⟨1750,2437,529,19788⟩,161529935953920,971650118836⟩,29,3,1,386213,36⟩
private theorem rank13 : P3_7_1.BankOK row13.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row13.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1750-2*529) 529=6*161529935953920 := by decide +kernel
    change 6*P1_7_1.nodeRows row13.bank.shape = 262144*P1_7_1_2.sixPerNode (1750-2*529) 529 at h
    change P1_7_1.nodeRows row13.bank.shape = 161529935953920
    omega
  · exact ZPoleFast.certified_of_fast 2437 529 971650118836 (by decide) (by decide +kernel)
private theorem covers13 : Cover (Triangular row13) 2333 2329 [2329, 2332, 2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row14 : Request := ⟨⟨⟨2100,2925,653,31694⟩,285047505289216,2059780752197⟩,42,3,1,386213,36⟩
private theorem rank14 : P3_7_1.BankOK row14.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row14.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2100-2*653) 653=6*285047505289216 := by decide +kernel
    change 6*P1_7_1.nodeRows row14.bank.shape = 262144*P1_7_1_2.sixPerNode (2100-2*653) 653 at h
    change P1_7_1.nodeRows row14.bank.shape = 285047505289216
    omega
  · exact ZPoleFast.certified_of_fast 2925 653 2059780752197 (by decide) (by decide +kernel)
private theorem covers14 : Cover (Triangular row14) 2333 2329 [2332, 2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row15 : Request := ⟨⟨⟨2850,3971,886,40111⟩,711967114788864,6988682890372⟩,60,3,1,386213,36⟩
private theorem rank15 : P3_7_1.BankOK row15.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row15.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2850-2*886) 886=6*711967114788864 := by decide +kernel
    change 6*P1_7_1.nodeRows row15.bank.shape = 262144*P1_7_1_2.sixPerNode (2850-2*886) 886 at h
    change P1_7_1.nodeRows row15.bank.shape = 711967114788864
    omega
  · exact ZPoleFast.certified_of_fast 3971 886 6988682890372 (by decide) (by decide +kernel)
private theorem covers15 : Cover (Triangular row15) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

def plan : Plan where
  count := 16
  positive := by decide
  primeShape := ⟨0,3,1,65⟩
  bank i := ![row0.bank, row1.bank, row2.bank, row3.bank, row4.bank, row5.bank, row6.bank, row7.bank, row8.bank, row9.bank, row10.bank, row11.bank, row12.bank, row13.bank, row14.bank, row15.bank] i
  reserve i := ![0, 1, 2, 4, 4, 2, 6, 7, 8, 9, 10, 13, 18, 29, 42, 60] i
  reserve_zero := by decide
  reserve_small := by intro i; fin_cases i <;> decide
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide
  initial_small := by intro k; fin_cases k <;> decide
  degree := 3
  slopeFloor := 1
  physicalFloor := 386213
  seedFloor := 36

theorem sources : plan.Sources 2329 2333 := by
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


def price : Pricing := ⟨7/20,0,[49960442, 53467804, 52610031, 47912749, 36174604, 47881040, 47881040, 47881040, 47881040, 56852964, 51716715, 46371691, 67666220, 54816892, 73698419, 74761620],[8106694, 7564796, 7687071, 8460716, 11272926, 8466198, 8466198, 8466198, 8466198, 7103488, 7827638, 8751696, 5937673, 7372483, 5433670, 5349146],![39684963128400, 3084950839800, 67285458000, 4814231620],11841130938952123⟩
private theorem priced : Priced price plan := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_,by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro k; fin_cases k <;> decide +kernel

def certificate : SlopeOne 35 3 3 65 where
  plan := plan
  price := price
  sources := sources
  priced := priced
  shape_eq := rfl
  slope_eq := rfl
  degree_eq := rfl
  seed_eq := rfl
  floor_eq := by decide
  gradeCap := 94
  seedCap := 1601
  fee := 19853107170229483
  grade_bound := by decide +kernel
  seed_bound := by decide +kernel
  closes := by decide +kernel

#print axioms certificate
end Checkpoint.NeckRescue.Cubic36
