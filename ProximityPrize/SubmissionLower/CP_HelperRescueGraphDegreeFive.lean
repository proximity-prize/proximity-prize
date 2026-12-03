import ProximityPrize.SubmissionLower.CP_HelperRescueGraphQuartic
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Checkpoint.HelperRescue.Graph.DegreeFive
open Checkpoint.MidJoinStockWindow
open Lower6960.EarlyJoinRescue (Plan graphShape)
open Checkpoint.LightPacket (Pricing)

private def row0 : Request := ⟨⟨⟨480,669,147,14312⟩,3390400102400,5621352367⟩,0,5,1,643714,1⟩
private theorem rank0 : P3_7_1.BankOK row0.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row0.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (480-2*147) 147=6*3390400102400 := by decide +kernel
    change 6*P1_7_1.nodeRows row0.bank.shape = 262144*P1_7_1_2.sixPerNode (480-2*147) 147 at h
    change P1_7_1.nodeRows row0.bank.shape = 3390400102400
    omega
  · exact ZPoleFast.certified_of_fast 669 147 5621352367 (by decide) (by decide +kernel)
private theorem covers0 : Cover (Triangular row0) 2328 2295 [2296, 2303, 2326, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row1 : Request := ⟨⟨⟨480,669,147,16159⟩,3390400102400,5621352367⟩,1,5,1,643714,1⟩
private theorem rank1 : P3_7_1.BankOK row1.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row1.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (480-2*147) 147=6*3390400102400 := by decide +kernel
    change 6*P1_7_1.nodeRows row1.bank.shape = 262144*P1_7_1_2.sixPerNode (480-2*147) 147 at h
    change P1_7_1.nodeRows row1.bank.shape = 3390400102400
    omega
  · exact ZPoleFast.certified_of_fast 669 147 5621352367 (by decide) (by decide +kernel)
private theorem covers1 : Cover (Triangular row1) 2328 2295 [2296, 2303, 2326, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row2 : Request := ⟨⟨⟨520,725,159,17653⟩,4302244413440,7734396896⟩,2,5,1,643714,1⟩
private theorem rank2 : P3_7_1.BankOK row2.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row2.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (520-2*159) 159=6*4302244413440 := by decide +kernel
    change 6*P1_7_1.nodeRows row2.bank.shape = 262144*P1_7_1_2.sixPerNode (520-2*159) 159 at h
    change P1_7_1.nodeRows row2.bank.shape = 4302244413440
    omega
  · exact ZPoleFast.certified_of_fast 725 159 7734396896 (by decide) (by decide +kernel)
private theorem covers2 : Cover (Triangular row2) 2328 2295 [2296, 2303, 2326, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row3 : Request := ⟨⟨⟨560,781,171,19156⟩,5364458717184,10393626926⟩,3,5,1,643714,1⟩
private theorem rank3 : P3_7_1.BankOK row3.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row3.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (560-2*171) 171=6*5364458717184 := by decide +kernel
    change 6*P1_7_1.nodeRows row3.bank.shape = 262144*P1_7_1_2.sixPerNode (560-2*171) 171 at h
    change P1_7_1.nodeRows row3.bank.shape = 5364458717184
    omega
  · exact ZPoleFast.certified_of_fast 781 171 10393626926 (by decide) (by decide +kernel)
private theorem covers3 : Cover (Triangular row3) 2328 2295 [2296, 2303, 2325, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row4 : Request := ⟨⟨⟨600,837,184,20489⟩,6615717642240,13743840558⟩,4,5,1,643714,1⟩
private theorem rank4 : P3_7_1.BankOK row4.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row4.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*184) 184=6*6615717642240 := by decide +kernel
    change 6*P1_7_1.nodeRows row4.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*184) 184 at h
    change P1_7_1.nodeRows row4.bank.shape = 6615717642240
    omega
  · exact ZPoleFast.certified_of_fast 837 184 13743840558 (by decide) (by decide +kernel)
private theorem covers4 : Cover (Triangular row4) 2328 2295 [2296, 2302, 2322, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row5 : Request := ⟨⟨⟨600,837,184,22881⟩,6615717642240,13743840558⟩,5,5,1,643714,1⟩
private theorem rank5 : P3_7_1.BankOK row5.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row5.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (600-2*184) 184=6*6615717642240 := by decide +kernel
    change 6*P1_7_1.nodeRows row5.bank.shape = 262144*P1_7_1_2.sixPerNode (600-2*184) 184 at h
    change P1_7_1.nodeRows row5.bank.shape = 6615717642240
    omega
  · exact ZPoleFast.certified_of_fast 837 184 13743840558 (by decide) (by decide +kernel)
private theorem covers5 : Cover (Triangular row5) 2328 2295 [2296, 2302, 2322, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row6 : Request := ⟨⟨⟨650,906,199,24025⟩,8395607244800,18841034461⟩,6,5,1,643714,1⟩
private theorem rank6 : P3_7_1.BankOK row6.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row6.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (650-2*199) 199=6*8395607244800 := by decide +kernel
    change 6*P1_7_1.nodeRows row6.bank.shape = 262144*P1_7_1_2.sixPerNode (650-2*199) 199 at h
    change P1_7_1.nodeRows row6.bank.shape = 8395607244800
    omega
  · exact ZPoleFast.certified_of_fast 906 199 18841034461 (by decide) (by decide +kernel)
private theorem covers6 : Cover (Triangular row6) 2328 2295 [2296, 2302, 2321, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row7 : Request := ⟨⟨⟨750,1046,230,26416⟩,12901097144320,33461766028⟩,8,5,1,643714,1⟩
private theorem rank7 : P3_7_1.BankOK row7.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row7.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (750-2*230) 230=6*12901097144320 := by decide +kernel
    change 6*P1_7_1.nodeRows row7.bank.shape = 262144*P1_7_1_2.sixPerNode (750-2*230) 230 at h
    change P1_7_1.nodeRows row7.bank.shape = 12901097144320
    omega
  · exact ZPoleFast.certified_of_fast 1046 230 33461766028 (by decide) (by decide +kernel)
private theorem covers7 : Cover (Triangular row7) 2328 2295 [2296, 2302, 2321, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row8 : Request := ⟨⟨⟨940,1311,288,27962⟩,25349622071296,82379090487⟩,10,5,1,643714,1⟩
private theorem rank8 : P3_7_1.BankOK row8.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row8.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (940-2*288) 288=6*25349622071296 := by decide +kernel
    change 6*P1_7_1.nodeRows row8.bank.shape = 262144*P1_7_1_2.sixPerNode (940-2*288) 288 at h
    change P1_7_1.nodeRows row8.bank.shape = 25349622071296
    omega
  · exact ZPoleFast.certified_of_fast 1311 288 82379090487 (by decide) (by decide +kernel)
private theorem covers8 : Cover (Triangular row8) 2328 2295 [2296, 2302, 2321, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row9 : Request := ⟨⟨⟨980,1367,300,31165⟩,28701029826560,97280887191⟩,12,5,1,643714,1⟩
private theorem rank9 : P3_7_1.BankOK row9.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row9.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (980-2*300) 300=6*28701029826560 := by decide +kernel
    change 6*P1_7_1.nodeRows row9.bank.shape = 262144*P1_7_1_2.sixPerNode (980-2*300) 300 at h
    change P1_7_1.nodeRows row9.bank.shape = 28701029826560
    omega
  · exact ZPoleFast.certified_of_fast 1367 300 97280887191 (by decide) (by decide +kernel)
private theorem covers9 : Cover (Triangular row9) 2328 2295 [2296, 2302, 2320, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row10 : Request := ⟨⟨⟨1150,1604,352,36744⟩,46341057413120,184232965635⟩,16,5,1,643714,1⟩
private theorem rank10 : P3_7_1.BankOK row10.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row10.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1150-2*352) 352=6*46341057413120 := by decide +kernel
    change 6*P1_7_1.nodeRows row10.bank.shape = 262144*P1_7_1_2.sixPerNode (1150-2*352) 352 at h
    change P1_7_1.nodeRows row10.bank.shape = 46341057413120
    omega
  · exact ZPoleFast.certified_of_fast 1604 352 184232965635 (by decide) (by decide +kernel)
private theorem covers10 : Cover (Triangular row10) 2328 2295 [2296, 2302, 2320, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row11 : Request := ⟨⟨⟨1450,2022,444,44610⟩,92840432762880,464955448775⟩,22,5,1,643714,1⟩
private theorem rank11 : P3_7_1.BankOK row11.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row11.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1450-2*444) 444=6*92840432762880 := by decide +kernel
    change 6*P1_7_1.nodeRows row11.bank.shape = 262144*P1_7_1_2.sixPerNode (1450-2*444) 444 at h
    change P1_7_1.nodeRows row11.bank.shape = 92840432762880
    omega
  · exact ZPoleFast.certified_of_fast 2022 444 464955448775 (by decide) (by decide +kernel)
private theorem covers11 : Cover (Triangular row11) 2328 2295 [2296, 2302, 2320, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row12 : Request := ⟨⟨⟨980,1366,300,59475⟩,28701029826560,97052118763⟩,20,5,1,643714,1⟩
private theorem rank12 : P3_7_1.BankOK row12.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row12.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (980-2*300) 300=6*28701029826560 := by decide +kernel
    change 6*P1_7_1.nodeRows row12.bank.shape = 262144*P1_7_1_2.sixPerNode (980-2*300) 300 at h
    change P1_7_1.nodeRows row12.bank.shape = 28701029826560
    omega
  · exact ZPoleFast.certified_of_fast 1366 300 97052118763 (by decide) (by decide +kernel)
private theorem covers12 : Cover (Triangular row12) 2328 2295 [2295, 2298, 2307, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row13 : Request := ⟨⟨⟨2100,2929,643,60449⟩,281732011524096,2044194325116⟩,34,5,1,643714,1⟩
private theorem rank13 : P3_7_1.BankOK row13.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row13.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2100-2*643) 643=6*281732011524096 := by decide +kernel
    change 6*P1_7_1.nodeRows row13.bank.shape = 262144*P1_7_1_2.sixPerNode (2100-2*643) 643 at h
    change P1_7_1.nodeRows row13.bank.shape = 281732011524096
    omega
  · exact ZPoleFast.certified_of_fast 2929 643 2044194325116 (by decide) (by decide +kernel)
private theorem covers13 : Cover (Triangular row13) 2328 2295 [2296, 2302, 2319, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row14 : Request := ⟨⟨⟨2950,4115,903,89794⟩,780310718447616,7954835517079⟩,55,5,1,643714,1⟩
private theorem rank14 : P3_7_1.BankOK row14.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row14.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2950-2*903) 903=6*780310718447616 := by decide +kernel
    change 6*P1_7_1.nodeRows row14.bank.shape = 262144*P1_7_1_2.sixPerNode (2950-2*903) 903 at h
    change P1_7_1.nodeRows row14.bank.shape = 780310718447616
    omega
  · exact ZPoleFast.certified_of_fast 4115 903 7954835517079 (by decide) (by decide +kernel)
private theorem covers14 : Cover (Triangular row14) 2328 2295 [2296, 2302, 2319, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row15 : Request := ⟨⟨⟨4000,5579,1224,116356⟩,1943969490534400,26857964973899⟩,75,5,1,643714,1⟩
private theorem rank15 : P3_7_1.BankOK row15.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row15.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (4000-2*1224) 1224=6*1943969490534400 := by decide +kernel
    change 6*P1_7_1.nodeRows row15.bank.shape = 262144*P1_7_1_2.sixPerNode (4000-2*1224) 1224 at h
    change P1_7_1.nodeRows row15.bank.shape = 1943969490534400
    omega
  · exact ZPoleFast.certified_of_fast 5579 1224 26857964973899 (by decide) (by decide +kernel)
private theorem covers15 : Cover (Triangular row15) 2328 2295 [2296, 2302, 2319, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row16 : Request := ⟨⟨⟨1900,2649,581,185703⟩,208501785493504,1367081638560⟩,55,5,1,643714,1⟩
private theorem rank16 : P3_7_1.BankOK row16.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row16.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1900-2*581) 581=6*208501785493504 := by decide +kernel
    change 6*P1_7_1.nodeRows row16.bank.shape = 262144*P1_7_1_2.sixPerNode (1900-2*581) 581 at h
    change P1_7_1.nodeRows row16.bank.shape = 208501785493504
    omega
  · exact ZPoleFast.certified_of_fast 2649 581 1367081638560 (by decide) (by decide +kernel)
private theorem covers16 : Cover (Triangular row16) 2328 2295 [2295, 2298, 2307, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row17 : Request := ⟨⟨⟨6500,9066,1989,183853⟩,8337816712642560,187178122526262⟩,125,5,1,643714,1⟩
private theorem rank17 : P3_7_1.BankOK row17.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row17.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (6500-2*1989) 1989=6*8337816712642560 := by decide +kernel
    change 6*P1_7_1.nodeRows row17.bank.shape = 262144*P1_7_1_2.sixPerNode (6500-2*1989) 1989 at h
    change P1_7_1.nodeRows row17.bank.shape = 8337816712642560
    omega
  · exact ZPoleFast.certified_of_fast 9066 1989 187178122526262 (by decide) (by decide +kernel)
private theorem covers17 : Cover (Triangular row17) 2328 2295 [2296, 2302, 2319, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row18 : Request := ⟨⟨⟨2700,3764,826,520313⟩,598091589484544,5569836410376⟩,90,5,1,643714,1⟩
private theorem rank18 : P3_7_1.BankOK row18.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row18.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2700-2*826) 826=6*598091589484544 := by decide +kernel
    change 6*P1_7_1.nodeRows row18.bank.shape = 262144*P1_7_1_2.sixPerNode (2700-2*826) 826 at h
    change P1_7_1.nodeRows row18.bank.shape = 598091589484544
    omega
  · exact ZPoleFast.certified_of_fast 3764 826 5569836410376 (by decide) (by decide +kernel)
private theorem covers18 : Cover (Triangular row18) 2328 2295 [2295, 2298, 2306, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row19 : Request := ⟨⟨⟨7500,10461,2295,226558⟩,12807194023034880,331760029873027⟩,155,5,1,643714,1⟩
private theorem rank19 : P3_7_1.BankOK row19.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row19.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (7500-2*2295) 2295=6*12807194023034880 := by decide +kernel
    change 6*P1_7_1.nodeRows row19.bank.shape = 262144*P1_7_1_2.sixPerNode (7500-2*2295) 2295 at h
    change P1_7_1.nodeRows row19.bank.shape = 12807194023034880
    omega
  · exact ZPoleFast.certified_of_fast 10461 2295 331760029873027 (by decide) (by decide +kernel)
private theorem covers19 : Cover (Triangular row19) 2328 2295 [2296, 2302, 2319, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

def plan : Plan where
  count := 20
  positive := by decide
  primeShape := graphShape 5 12
  bank i := ![row0.bank, row1.bank, row2.bank, row3.bank, row4.bank, row5.bank, row6.bank, row7.bank, row8.bank, row9.bank, row10.bank, row11.bank, row12.bank, row13.bank, row14.bank, row15.bank, row16.bank, row17.bank, row18.bank, row19.bank] i
  reserve i := ![0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 22, 20, 34, 55, 75, 55, 125, 90, 155] i
  reserve_zero := by decide
  reserve_small := by intro i; fin_cases i <;> decide
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide
  initial_small := by intro k; fin_cases k <;> decide
  degree := 5
  slopeFloor := 1
  physicalFloor := 643714
  seedFloor := 1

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
    · exact rank18
    · exact rank19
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
    · exact ⟨_,covers18⟩
    · exact ⟨_,covers19⟩

def price : Pricing := ⟨9/10, 4/5,
  [4669902, 4669902, 4669902, 4669902, 4669902, 4669902, 4669902, 4669902, 4669902, 4669902, 4669902, 4669902, 4669902, 4669902, 4669902, 4669902, 4669902, 4669902, 4669902],
  [1556640, 1556640, 1556640, 1556640, 1556640, 1556640, 1556640, 1556640, 1556640, 1556640, 1556640, 1556640, 1556640, 1556640, 1556640, 1556640, 1556640, 1556640, 1556640], ![21807984689604, 14538712498560, 0, 0], 26823133711508188⟩

theorem priced : Priced price plan 5 12 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_, ?_, by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · funext k; fin_cases k <;> decide +kernel

def certificate : Certified 5 5 1 12 where
  plan := plan
  price := price
  sources := sources
  priced := priced
  shape_eq := rfl
  slope_eq := rfl
  degree_eq := rfl
  seed_eq := rfl
  floor_eq := by decide
  nonlinear := by decide
  positive := by decide

#print axioms certificate

end Checkpoint.HelperRescue.Graph.DegreeFive
