import ProximityPrize.SubmissionLower.CP_HelperRescueGraphQuart10To11
import ProximityPrize.SubmissionLower.Z6969PoleFast
set_option Elab.async false

-- merge9 module CP_HelperRescueGraphQuart12To12
section Merged_CP_HelperRescueGraphQuart12To12

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Checkpoint.HelperRescue.Graph.Quart12To12
open Checkpoint.MidJoinStockWindow
open Lower6960.EarlyJoinRescue (Plan graphShape)
open Checkpoint.LightPacket (Pricing)

private def row0 : Request := ⟨⟨⟨700,976,214,19672⟩,10469104680960,25322947818⟩,0,4,1,514971,12⟩
private theorem rank0 : P3_7_1.BankOK row0.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row0.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (700-2*214) 214=6*10469104680960 := by decide +kernel
    change 6*P1_7_1.nodeRows row0.bank.shape = 262144*P1_7_1_2.sixPerNode (700-2*214) 214 at h
    change P1_7_1.nodeRows row0.bank.shape = 10469104680960
    omega
  · exact ZPoleFast.certified_of_fast 976 214 25322947818 (by decide) (by decide +kernel)
private theorem covers0 : Cover (Triangular row0) 2328 2295 [2296, 2302, 2321, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row1 : Request := ⟨⟨⟨700,976,214,22189⟩,10469104680960,25322947818⟩,1,4,1,514971,12⟩
private theorem rank1 : P3_7_1.BankOK row1.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row1.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (700-2*214) 214=6*10469104680960 := by decide +kernel
    change 6*P1_7_1.nodeRows row1.bank.shape = 262144*P1_7_1_2.sixPerNode (700-2*214) 214 at h
    change P1_7_1.nodeRows row1.bank.shape = 10469104680960
    omega
  · exact ZPoleFast.certified_of_fast 976 214 25322947818 (by decide) (by decide +kernel)
private theorem covers1 : Cover (Triangular row1) 2328 2295 [2296, 2302, 2321, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row2 : Request := ⟨⟨⟨750,1046,230,24275⟩,12901097144320,33461766028⟩,2,4,1,514971,12⟩
private theorem rank2 : P3_7_1.BankOK row2.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row2.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (750-2*230) 230=6*12901097144320 := by decide +kernel
    change 6*P1_7_1.nodeRows row2.bank.shape = 262144*P1_7_1_2.sixPerNode (750-2*230) 230 at h
    change P1_7_1.nodeRows row2.bank.shape = 12901097144320
    omega
  · exact ZPoleFast.certified_of_fast 1046 230 33461766028 (by decide) (by decide +kernel)
private theorem covers2 : Cover (Triangular row2) 2328 2295 [2295, 2299, 2311, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row3 : Request := ⟨⟨⟨800,1116,245,26435⟩,15634922209280,43283555522⟩,3,4,1,514971,12⟩
private theorem rank3 : P3_7_1.BankOK row3.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row3.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (800-2*245) 245=6*15634922209280 := by decide +kernel
    change 6*P1_7_1.nodeRows row3.bank.shape = 262144*P1_7_1_2.sixPerNode (800-2*245) 245 at h
    change P1_7_1.nodeRows row3.bank.shape = 15634922209280
    omega
  · exact ZPoleFast.certified_of_fast 1116 245 43283555522 (by decide) (by decide +kernel)
private theorem covers3 : Cover (Triangular row3) 2328 2295 [2295, 2299, 2311, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row4 : Request := ⟨⟨⟨840,1172,257,28835⟩,18080990494720,52581870028⟩,4,4,1,514971,12⟩
private theorem rank4 : P3_7_1.BankOK row4.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row4.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (840-2*257) 257=6*18080990494720 := by decide +kernel
    change 6*P1_7_1.nodeRows row4.bank.shape = 262144*P1_7_1_2.sixPerNode (840-2*257) 257 at h
    change P1_7_1.nodeRows row4.bank.shape = 18080990494720
    omega
  · exact ZPoleFast.certified_of_fast 1172 257 52581870028 (by decide) (by decide +kernel)
private theorem covers4 : Cover (Triangular row4) 2328 2295 [2295, 2299, 2311, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row5 : Request := ⟨⟨⟨900,1255,275,30713⟩,22208669286400,69063706767⟩,5,4,1,514971,12⟩
private theorem rank5 : P3_7_1.BankOK row5.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row5.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (900-2*275) 275=6*22208669286400 := by decide +kernel
    change 6*P1_7_1.nodeRows row5.bank.shape = 262144*P1_7_1_2.sixPerNode (900-2*275) 275 at h
    change P1_7_1.nodeRows row5.bank.shape = 22208669286400
    omega
  · exact ZPoleFast.certified_of_fast 1255 275 69063706767 (by decide) (by decide +kernel)
private theorem covers5 : Cover (Triangular row5) 2328 2295 [2295, 2299, 2311, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row6 : Request := ⟨⟨⟨940,1311,288,33088⟩,25349622071296,82379090487⟩,6,4,1,514971,12⟩
private theorem rank6 : P3_7_1.BankOK row6.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row6.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (940-2*288) 288=6*25349622071296 := by decide +kernel
    change 6*P1_7_1.nodeRows row6.bank.shape = 262144*P1_7_1_2.sixPerNode (940-2*288) 288 at h
    change P1_7_1.nodeRows row6.bank.shape = 25349622071296
    omega
  · exact ZPoleFast.certified_of_fast 1311 288 82379090487 (by decide) (by decide +kernel)
private theorem covers6 : Cover (Triangular row6) 2328 2295 [2295, 2298, 2308, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row7 : Request := ⟨⟨⟨980,1367,300,35617⟩,28701029826560,97280887191⟩,7,4,1,514971,12⟩
private theorem rank7 : P3_7_1.BankOK row7.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row7.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (980-2*300) 300=6*28701029826560 := by decide +kernel
    change 6*P1_7_1.nodeRows row7.bank.shape = 262144*P1_7_1_2.sixPerNode (980-2*300) 300 at h
    change P1_7_1.nodeRows row7.bank.shape = 28701029826560
    omega
  · exact ZPoleFast.certified_of_fast 1367 300 97280887191 (by decide) (by decide +kernel)
private theorem covers7 : Cover (Triangular row7) 2328 2295 [2295, 2298, 2308, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row8 : Request := ⟨⟨⟨1050,1465,321,37324⟩,35254032400384,128113210998⟩,8,4,1,514971,12⟩
private theorem rank8 : P3_7_1.BankOK row8.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row8.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1050-2*321) 321=6*35254032400384 := by decide +kernel
    change 6*P1_7_1.nodeRows row8.bank.shape = 262144*P1_7_1_2.sixPerNode (1050-2*321) 321 at h
    change P1_7_1.nodeRows row8.bank.shape = 35254032400384
    omega
  · exact ZPoleFast.certified_of_fast 1465 321 128113210998 (by decide) (by decide +kernel)
private theorem covers8 : Cover (Triangular row8) 2328 2295 [2295, 2298, 2307, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row9 : Request := ⟨⟨⟨1300,1813,398,36443⟩,66922020601856,300603734788⟩,9,4,1,514971,12⟩
private theorem rank9 : P3_7_1.BankOK row9.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row9.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1300-2*398) 398=6*66922020601856 := by decide +kernel
    change 6*P1_7_1.nodeRows row9.bank.shape = 262144*P1_7_1_2.sixPerNode (1300-2*398) 398 at h
    change P1_7_1.nodeRows row9.bank.shape = 66922020601856
    omega
  · exact ZPoleFast.certified_of_fast 1813 398 300603734788 (by decide) (by decide +kernel)
private theorem covers9 : Cover (Triangular row9) 2328 2295 [2296, 2302, 2319, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row10 : Request := ⟨⟨⟨1450,2023,444,42446⟩,92840432762880,465695909195⟩,12,4,1,514971,12⟩
private theorem rank10 : P3_7_1.BankOK row10.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row10.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1450-2*444) 444=6*92840432762880 := by decide +kernel
    change 6*P1_7_1.nodeRows row10.bank.shape = 262144*P1_7_1_2.sixPerNode (1450-2*444) 444 at h
    change P1_7_1.nodeRows row10.bank.shape = 92840432762880
    omega
  · exact ZPoleFast.certified_of_fast 2023 444 465695909195 (by decide) (by decide +kernel)
private theorem covers10 : Cover (Triangular row10) 2328 2295 [2296, 2301, 2316, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row11 : Request := ⟨⟨⟨1750,2441,536,49597⟩,163151106801664,986837836851⟩,16,4,1,514971,12⟩
private theorem rank11 : P3_7_1.BankOK row11.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row11.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1750-2*536) 536=6*163151106801664 := by decide +kernel
    change 6*P1_7_1.nodeRows row11.bank.shape = 262144*P1_7_1_2.sixPerNode (1750-2*536) 536 at h
    change P1_7_1.nodeRows row11.bank.shape = 163151106801664
    omega
  · exact ZPoleFast.certified_of_fast 2441 536 986837836851 (by decide) (by decide +kernel)
private theorem covers11 : Cover (Triangular row11) 2328 2295 [2296, 2301, 2316, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row12 : Request := ⟨⟨⟨2100,2929,643,61113⟩,281732011524096,2044194325116⟩,22,4,1,514971,12⟩
private theorem rank12 : P3_7_1.BankOK row12.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row12.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2100-2*643) 643=6*281732011524096 := by decide +kernel
    change 6*P1_7_1.nodeRows row12.bank.shape = 262144*P1_7_1_2.sixPerNode (2100-2*643) 643 at h
    change P1_7_1.nodeRows row12.bank.shape = 281732011524096
    omega
  · exact ZPoleFast.certified_of_fast 2929 643 2044194325116 (by decide) (by decide +kernel)
private theorem covers12 : Cover (Triangular row12) 2328 2295 [2296, 2301, 2316, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row13 : Request := ⟨⟨⟨1550,2162,474,82932⟩,113267664486400,606827165117⟩,22,4,1,514971,12⟩
private theorem rank13 : P3_7_1.BankOK row13.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row13.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1550-2*474) 474=6*113267664486400 := by decide +kernel
    change 6*P1_7_1.nodeRows row13.bank.shape = 262144*P1_7_1_2.sixPerNode (1550-2*474) 474 at h
    change P1_7_1.nodeRows row13.bank.shape = 113267664486400
    omega
  · exact ZPoleFast.certified_of_fast 2162 474 606827165117 (by decide) (by decide +kernel)
private theorem covers13 : Cover (Triangular row13) 2328 2295 [2295, 2298, 2307, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row14 : Request := ⟨⟨⟨2950,4115,903,83188⟩,780310718447616,7954835517079⟩,34,4,1,514971,12⟩
private theorem rank14 : P3_7_1.BankOK row14.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row14.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2950-2*903) 903=6*780310718447616 := by decide +kernel
    change 6*P1_7_1.nodeRows row14.bank.shape = 262144*P1_7_1_2.sixPerNode (2950-2*903) 903 at h
    change P1_7_1.nodeRows row14.bank.shape = 780310718447616
    omega
  · exact ZPoleFast.certified_of_fast 4115 903 7954835517079 (by decide) (by decide +kernel)
private theorem covers14 : Cover (Triangular row14) 2328 2295 [2296, 2301, 2316, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row15 : Request := ⟨⟨⟨4500,6278,1377,121840⟩,2767515419934720,43049959899151⟩,55,4,1,514971,12⟩
private theorem rank15 : P3_7_1.BankOK row15.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row15.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (4500-2*1377) 1377=6*2767515419934720 := by decide +kernel
    change 6*P1_7_1.nodeRows row15.bank.shape = 262144*P1_7_1_2.sixPerNode (4500-2*1377) 1377 at h
    change P1_7_1.nodeRows row15.bank.shape = 2767515419934720
    omega
  · exact ZPoleFast.certified_of_fast 6278 1377 43049959899151 (by decide) (by decide +kernel)
private theorem covers15 : Cover (Triangular row15) 2328 2295 [2296, 2301, 2316, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row16 : Request := ⟨⟨⟨2850,3975,872,219686⟩,703417311559680,6925061388592⟩,55,4,1,514971,12⟩
private theorem rank16 : P3_7_1.BankOK row16.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row16.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2850-2*872) 872=6*703417311559680 := by decide +kernel
    change 6*P1_7_1.nodeRows row16.bank.shape = 262144*P1_7_1_2.sixPerNode (2850-2*872) 872 at h
    change P1_7_1.nodeRows row16.bank.shape = 703417311559680
    omega
  · exact ZPoleFast.certified_of_fast 3975 872 6925061388592 (by decide) (by decide +kernel)
private theorem covers16 : Cover (Triangular row16) 2328 2295 [2295, 2298, 2306, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row17 : Request := ⟨⟨⟨7500,10463,2295,216899⟩,12807194023034880,331964316579791⟩,105,4,1,514971,12⟩
private theorem rank17 : P3_7_1.BankOK row17.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row17.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (7500-2*2295) 2295=6*12807194023034880 := by decide +kernel
    change 6*P1_7_1.nodeRows row17.bank.shape = 262144*P1_7_1_2.sixPerNode (7500-2*2295) 2295 at h
    change P1_7_1.nodeRows row17.bank.shape = 12807194023034880
    omega
  · exact ZPoleFast.certified_of_fast 10463 2295 331964316579791 (by decide) (by decide +kernel)
private theorem covers17 : Cover (Triangular row17) 2328 2295 [2296, 2301, 2315, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row18 : Request := ⟨⟨⟨5750,8020,1760,507481⟩,5773653936701440,114666065879865⟩,125,4,1,514971,12⟩
private theorem rank18 : P3_7_1.BankOK row18.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row18.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (5750-2*1760) 1760=6*5773653936701440 := by decide +kernel
    change 6*P1_7_1.nodeRows row18.bank.shape = 262144*P1_7_1_2.sixPerNode (5750-2*1760) 1760 at h
    change P1_7_1.nodeRows row18.bank.shape = 5773653936701440
    omega
  · exact ZPoleFast.certified_of_fast 8020 1760 114666065879865 (by decide) (by decide +kernel)
private theorem covers18 : Cover (Triangular row18) 2328 2295 [2295, 2298, 2306, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row19 : Request := ⟨⟨⟨7500,10463,2295,216899⟩,12807194023034880,331964316579791⟩,105,4,1,514971,12⟩
private theorem rank19 : P3_7_1.BankOK row19.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row19.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (7500-2*2295) 2295=6*12807194023034880 := by decide +kernel
    change 6*P1_7_1.nodeRows row19.bank.shape = 262144*P1_7_1_2.sixPerNode (7500-2*2295) 2295 at h
    change P1_7_1.nodeRows row19.bank.shape = 12807194023034880
    omega
  · exact ZPoleFast.certified_of_fast 10463 2295 331964316579791 (by decide) (by decide +kernel)
private theorem covers19 : Cover (Triangular row19) 2328 2295 [2296, 2301, 2315, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

def plan : Plan where
  count := 20
  positive := by decide
  primeShape := graphShape 4 12
  bank i := ![row0.bank, row1.bank, row2.bank, row3.bank, row4.bank, row5.bank, row6.bank, row7.bank, row8.bank, row9.bank, row10.bank, row11.bank, row12.bank, row13.bank, row14.bank, row15.bank, row16.bank, row17.bank, row18.bank, row19.bank] i
  reserve i := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 22, 22, 34, 55, 55, 105, 125, 105] i
  reserve_zero := by decide
  reserve_small := by intro i; fin_cases i <;> decide
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide
  initial_small := by intro k; fin_cases k <;> decide
  degree := 4
  slopeFloor := 1
  physicalFloor := 514971
  seedFloor := 12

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
  [1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482], ![21807984689604, 10904053053528, 0, 0], 29504982457531512⟩

theorem priced : Priced price plan 4 12 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_, ?_, by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · funext k; fin_cases k <;> decide +kernel

def certificate : Certified 4 4 12 12 where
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

end Checkpoint.HelperRescue.Graph.Quart12To12

end Merged_CP_HelperRescueGraphQuart12To12

-- merge9 module CP_HelperRescueGraphQuartic
section Merged_CP_HelperRescueGraphQuartic

set_option autoImplicit false
set_option Elab.async false

namespace Checkpoint.HelperRescue.Graph
noncomputable section
open Finset Polynomial
open K1 (K I)
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open LightPacketGeometry (Model Family)
open scoped Classical

/-- Direct price for the actual roots of a slope-one quartic at every
positive seed degree through twelve. -/
theorem quartic_count {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
    (F : Family M Γ) {D : PoleData M.overhead.toNat} (crt : CRTLift D)
    (lo : 2295 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2328)
    (nodes : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z))
    {G : Jet} (prime : Prime G) (slope : G.natDegree = 1)
    (degree : jetDegree G = 4) (seedLo : 1 ≤ seedDegree G) (seedHi : seedDegree G ≤ 12) :
    (marks F G).card ≤ 29603551300518614 := by
  by_cases a : seedDegree G ≤ 3
  · exact (Quart1To3.certificate.count F crt lo hi nodes res prime slope degree.ge degree.le seedLo a).trans
      (by decide)
  by_cases b : seedDegree G ≤ 6
  · exact (Quart4To6.certificate.count F crt lo hi nodes res prime slope degree.ge degree.le (by omega) b).trans
      (by decide)
  by_cases c : seedDegree G ≤ 9
  · exact (Quart7To9.certificate.count F crt lo hi nodes res prime slope degree.ge degree.le (by omega) c).trans
      (by decide)
  by_cases d : seedDegree G ≤ 11
  · exact Quart10To11.certificate.count F crt lo hi nodes res prime slope degree.ge degree.le (by omega) d
  exact (Quart12To12.certificate.count F crt lo hi nodes res prime slope degree.ge degree.le (by omega) seedHi).trans
    (by decide)

#print axioms quartic_count

end
end Checkpoint.HelperRescue.Graph

end Merged_CP_HelperRescueGraphQuartic
