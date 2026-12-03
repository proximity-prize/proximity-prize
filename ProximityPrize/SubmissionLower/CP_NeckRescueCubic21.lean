import ProximityPrize.SubmissionLower.CP_NeckRescueCase
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
namespace Checkpoint.NeckRescue.Cubic21
open Checkpoint.MidJoinStockWindow
open Lower6960.EarlyJoinRescue (Plan)
open Checkpoint.LightPacket (Pricing)

private def row0 : Request := ⟨⟨⟨800,1116,245,19788⟩,15634922209280,43283555522⟩,0,3,1,386213,21⟩
private theorem rank0 : P3_7_1.BankOK row0.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row0.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (800-2*245) 245=6*15634922209280 := by decide +kernel
    change 6*P1_7_1.nodeRows row0.bank.shape = 262144*P1_7_1_2.sixPerNode (800-2*245) 245 at h
    change P1_7_1.nodeRows row0.bank.shape = 15634922209280
    omega
  · exact ZPoleFast.certified_of_fast 1116 245 43283555522 (by decide) (by decide +kernel)
private theorem covers0 : Cover (Triangular row0) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row1 : Request := ⟨⟨⟨940,1307,284,19788⟩,25082189578240,80691721413⟩,1,3,1,386213,21⟩
private theorem rank1 : P3_7_1.BankOK row1.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row1.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (940-2*284) 284=6*25082189578240 := by decide +kernel
    change 6*P1_7_1.nodeRows row1.bank.shape = 262144*P1_7_1_2.sixPerNode (940-2*284) 284 at h
    change P1_7_1.nodeRows row1.bank.shape = 25082189578240
    omega
  · exact ZPoleFast.certified_of_fast 1307 284 80691721413 (by decide) (by decide +kernel)
private theorem covers1 : Cover (Triangular row1) 2333 2329 [2330, 2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row2 : Request := ⟨⟨⟨1050,1465,321,22261⟩,35254032400384,128113210998⟩,2,3,1,386213,21⟩
private theorem rank2 : P3_7_1.BankOK row2.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row2.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1050-2*321) 321=6*35254032400384 := by decide +kernel
    change 6*P1_7_1.nodeRows row2.bank.shape = 262144*P1_7_1_2.sixPerNode (1050-2*321) 321 at h
    change P1_7_1.nodeRows row2.bank.shape = 35254032400384
    omega
  · exact ZPoleFast.certified_of_fast 1465 321 128113210998 (by decide) (by decide +kernel)
private theorem covers2 : Cover (Triangular row2) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row3 : Request := ⟨⟨⟨1050,1465,321,25043⟩,35254032400384,128113210998⟩,3,3,1,386213,21⟩
private theorem rank3 : P3_7_1.BankOK row3.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row3.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1050-2*321) 321=6*35254032400384 := by decide +kernel
    change 6*P1_7_1.nodeRows row3.bank.shape = 262144*P1_7_1_2.sixPerNode (1050-2*321) 321 at h
    change P1_7_1.nodeRows row3.bank.shape = 35254032400384
    omega
  · exact ZPoleFast.certified_of_fast 1465 321 128113210998 (by decide) (by decide +kernel)
private theorem covers3 : Cover (Triangular row3) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row4 : Request := ⟨⟨⟨1050,1465,321,28173⟩,35254032400384,128113210998⟩,4,3,1,386213,21⟩
private theorem rank4 : P3_7_1.BankOK row4.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row4.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1050-2*321) 321=6*35254032400384 := by decide +kernel
    change 6*P1_7_1.nodeRows row4.bank.shape = 262144*P1_7_1_2.sixPerNode (1050-2*321) 321 at h
    change P1_7_1.nodeRows row4.bank.shape = 35254032400384
    omega
  · exact ZPoleFast.certified_of_fast 1465 321 128113210998 (by decide) (by decide +kernel)
private theorem covers4 : Cover (Triangular row4) 2333 2329 [2330, 2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row5 : Request := ⟨⟨⟨1400,1949,423,25043⟩,82729742893056,397790605795⟩,4,3,1,386213,21⟩
private theorem rank5 : P3_7_1.BankOK row5.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row5.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1400-2*423) 423=6*82729742893056 := by decide +kernel
    change 6*P1_7_1.nodeRows row5.bank.shape = 262144*P1_7_1_2.sixPerNode (1400-2*423) 423 at h
    change P1_7_1.nodeRows row5.bank.shape = 82729742893056
    omega
  · exact ZPoleFast.certified_of_fast 1949 423 397790605795 (by decide) (by decide +kernel)
private theorem covers5 : Cover (Triangular row5) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row6 : Request := ⟨⟨⟨1450,2023,444,28173⟩,92840432762880,465695909195⟩,6,3,1,386213,21⟩
private theorem rank6 : P3_7_1.BankOK row6.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row6.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1450-2*444) 444=6*92840432762880 := by decide +kernel
    change 6*P1_7_1.nodeRows row6.bank.shape = 262144*P1_7_1_2.sixPerNode (1450-2*444) 444 at h
    change P1_7_1.nodeRows row6.bank.shape = 92840432762880
    omega
  · exact ZPoleFast.certified_of_fast 2023 444 465695909195 (by decide) (by decide +kernel)
private theorem covers6 : Cover (Triangular row6) 2333 2329 [2332, 2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row7 : Request := ⟨⟨⟨1450,2023,444,31694⟩,92840432762880,465695909195⟩,7,3,1,386213,21⟩
private theorem rank7 : P3_7_1.BankOK row7.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row7.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1450-2*444) 444=6*92840432762880 := by decide +kernel
    change 6*P1_7_1.nodeRows row7.bank.shape = 262144*P1_7_1_2.sixPerNode (1450-2*444) 444 at h
    change P1_7_1.nodeRows row7.bank.shape = 92840432762880
    omega
  · exact ZPoleFast.certified_of_fast 2023 444 465695909195 (by decide) (by decide +kernel)
private theorem covers7 : Cover (Triangular row7) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row8 : Request := ⟨⟨⟨1450,2023,444,35655⟩,92840432762880,465695909195⟩,8,3,1,386213,21⟩
private theorem rank8 : P3_7_1.BankOK row8.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row8.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1450-2*444) 444=6*92840432762880 := by decide +kernel
    change 6*P1_7_1.nodeRows row8.bank.shape = 262144*P1_7_1_2.sixPerNode (1450-2*444) 444 at h
    change P1_7_1.nodeRows row8.bank.shape = 92840432762880
    omega
  · exact ZPoleFast.certified_of_fast 2023 444 465695909195 (by decide) (by decide +kernel)
private theorem covers8 : Cover (Triangular row8) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row9 : Request := ⟨⟨⟨1450,2023,444,40111⟩,92840432762880,465695909195⟩,9,3,1,386213,21⟩
private theorem rank9 : P3_7_1.BankOK row9.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row9.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1450-2*444) 444=6*92840432762880 := by decide +kernel
    change 6*P1_7_1.nodeRows row9.bank.shape = 262144*P1_7_1_2.sixPerNode (1450-2*444) 444 at h
    change P1_7_1.nodeRows row9.bank.shape = 92840432762880
    omega
  · exact ZPoleFast.certified_of_fast 2023 444 465695909195 (by decide) (by decide +kernel)
private theorem covers9 : Cover (Triangular row9) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row10 : Request := ⟨⟨⟨1750,2437,529,35655⟩,161529935953920,971650118836⟩,10,3,1,386213,21⟩
private theorem rank10 : P3_7_1.BankOK row10.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row10.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1750-2*529) 529=6*161529935953920 := by decide +kernel
    change 6*P1_7_1.nodeRows row10.bank.shape = 262144*P1_7_1_2.sixPerNode (1750-2*529) 529 at h
    change P1_7_1.nodeRows row10.bank.shape = 161529935953920
    omega
  · exact ZPoleFast.certified_of_fast 2437 529 971650118836 (by decide) (by decide +kernel)
private theorem covers10 : Cover (Triangular row10) 2333 2329 [2332, 2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row11 : Request := ⟨⟨⟨1800,2512,551,45124⟩,177448753823744,1105730753765⟩,13,3,1,386213,21⟩
private theorem rank11 : P3_7_1.BankOK row11.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row11.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1800-2*551) 551=6*177448753823744 := by decide +kernel
    change 6*P1_7_1.nodeRows row11.bank.shape = 262144*P1_7_1_2.sixPerNode (1800-2*551) 551 at h
    change P1_7_1.nodeRows row11.bank.shape = 177448753823744
    omega
  · exact ZPoleFast.certified_of_fast 2512 551 1105730753765 (by decide) (by decide +kernel)
private theorem covers11 : Cover (Triangular row11) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row12 : Request := ⟨⟨⟨2300,3210,704,50764⟩,369969130373120,2945955954275⟩,18,3,1,386213,21⟩
private theorem rank12 : P3_7_1.BankOK row12.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row12.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2300-2*704) 704=6*369969130373120 := by decide +kernel
    change 6*P1_7_1.nodeRows row12.bank.shape = 262144*P1_7_1_2.sixPerNode (2300-2*704) 704 at h
    change P1_7_1.nodeRows row12.bank.shape = 369969130373120
    omega
  · exact ZPoleFast.certified_of_fast 3210 704 2945955954275 (by decide) (by decide +kernel)
private theorem covers12 : Cover (Triangular row12) 2333 2329 [2331, 2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row13 : Request := ⟨⟨⟨2850,3977,872,64247⟩,703417311559680,6936284881165⟩,25,3,1,386213,21⟩
private theorem rank13 : P3_7_1.BankOK row13.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row13.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2850-2*872) 872=6*703417311559680 := by decide +kernel
    change 6*P1_7_1.nodeRows row13.bank.shape = 262144*P1_7_1_2.sixPerNode (2850-2*872) 872 at h
    change P1_7_1.nodeRows row13.bank.shape = 703417311559680
    omega
  · exact ZPoleFast.certified_of_fast 3977 872 6936284881165 (by decide) (by decide +kernel)
private theorem covers13 : Cover (Triangular row13) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row14 : Request := ⟨⟨⟨2450,3414,740,130242⟩,442621248143360,3734396215854⟩,29,3,1,386213,21⟩
private theorem rank14 : P3_7_1.BankOK row14.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row14.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2450-2*740) 740=6*442621248143360 := by decide +kernel
    change 6*P1_7_1.nodeRows row14.bank.shape = 262144*P1_7_1_2.sixPerNode (2450-2*740) 740 at h
    change P1_7_1.nodeRows row14.bank.shape = 442621248143360
    omega
  · exact ZPoleFast.certified_of_fast 3414 740 3734396215854 (by decide) (by decide +kernel)
private theorem covers14 : Cover (Triangular row14) 2333 2329 [2333] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

def plan : Plan where
  count := 15
  positive := by decide
  primeShape := ⟨0,3,1,36⟩
  bank i := ![row0.bank, row1.bank, row2.bank, row3.bank, row4.bank, row5.bank, row6.bank, row7.bank, row8.bank, row9.bank, row10.bank, row11.bank, row12.bank, row13.bank, row14.bank] i
  reserve i := ![0, 1, 2, 3, 4, 4, 6, 7, 8, 9, 10, 13, 18, 25, 29] i
  reserve_zero := by decide
  reserve_small := by intro i; fin_cases i <;> decide
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide
  initial_small := by intro k; fin_cases k <;> decide
  degree := 3
  slopeFloor := 1
  physicalFloor := 386213
  seedFloor := 21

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


def price : Pricing := ⟨0,0,[89314872, 79020012, 70573122, 62732499, 68814953, 65560191, 58276875, 52610031, 62477117, 58615341, 55536292, 69859220, 65560191, 55932210, 110302136],[4451108, 5054967, 5682128, 6418493, 5833543, 6128579, 6920547, 7687071, 6444676, 6880261, 7272652, 5738883, 6128579, 7221785, 3568515],![58550579831520, 2256471346924, 99271922400, 5344120900],31775917908658630⟩
private theorem priced : Priced price plan := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_,by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro k; fin_cases k <;> decide +kernel

def certificate : SlopeOne 20 3 3 36 where
  plan := plan
  price := price
  sources := sources
  priced := priced
  shape_eq := rfl
  slope_eq := rfl
  degree_eq := rfl
  seed_eq := rfl
  floor_eq := by decide
  gradeCap := 163
  seedCap := 3678
  fee := 42593930106243790
  grade_bound := by decide +kernel
  seed_bound := by decide +kernel
  closes := by decide +kernel

#print axioms certificate
end Checkpoint.NeckRescue.Cubic21
