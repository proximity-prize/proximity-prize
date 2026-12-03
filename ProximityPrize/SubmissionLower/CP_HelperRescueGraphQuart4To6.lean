import ProximityPrize.SubmissionLower.CP_HelperRescueGraphQuart1To3
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Checkpoint.HelperRescue.Graph.Quart4To6
open Checkpoint.MidJoinStockWindow
open Lower6960.EarlyJoinRescue (Plan graphShape)
open Checkpoint.LightPacket (Pricing)

private def row0 : Request := ⟨⟨⟨650,907,199,28173⟩,8395607244800,18907987461⟩,0,4,1,514971,4⟩
private theorem rank0 : P3_7_1.BankOK row0.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row0.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (650-2*199) 199=6*8395607244800 := by decide +kernel
    change 6*P1_7_1.nodeRows row0.bank.shape = 262144*P1_7_1_2.sixPerNode (650-2*199) 199 at h
    change P1_7_1.nodeRows row0.bank.shape = 8395607244800
    omega
  · exact ZPoleFast.certified_of_fast 907 199 18907987461 (by decide) (by decide +kernel)
private theorem covers0 : Cover (Triangular row0) 2328 2295 [2296, 2302, 2321, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row1 : Request := ⟨⟨⟨700,976,214,31694⟩,10469104680960,25322947818⟩,1,4,1,514971,4⟩
private theorem rank1 : P3_7_1.BankOK row1.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row1.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (700-2*214) 214=6*10469104680960 := by decide +kernel
    change 6*P1_7_1.nodeRows row1.bank.shape = 262144*P1_7_1_2.sixPerNode (700-2*214) 214 at h
    change P1_7_1.nodeRows row1.bank.shape = 10469104680960
    omega
  · exact ZPoleFast.certified_of_fast 976 214 25322947818 (by decide) (by decide +kernel)
private theorem covers1 : Cover (Triangular row1) 2328 2295 [2300, 2319, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row2 : Request := ⟨⟨⟨700,976,214,35655⟩,10469104680960,25322947818⟩,2,4,1,514971,4⟩
private theorem rank2 : P3_7_1.BankOK row2.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row2.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (700-2*214) 214=6*10469104680960 := by decide +kernel
    change 6*P1_7_1.nodeRows row2.bank.shape = 262144*P1_7_1_2.sixPerNode (700-2*214) 214 at h
    change P1_7_1.nodeRows row2.bank.shape = 10469104680960
    omega
  · exact ZPoleFast.certified_of_fast 976 214 25322947818 (by decide) (by decide +kernel)
private theorem covers2 : Cover (Triangular row2) 2328 2295 [2296, 2302, 2321, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row3 : Request := ⟨⟨⟨750,1046,230,40111⟩,12901097144320,33461766028⟩,3,4,1,514971,4⟩
private theorem rank3 : P3_7_1.BankOK row3.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row3.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (750-2*230) 230=6*12901097144320 := by decide +kernel
    change 6*P1_7_1.nodeRows row3.bank.shape = 262144*P1_7_1_2.sixPerNode (750-2*230) 230 at h
    change P1_7_1.nodeRows row3.bank.shape = 12901097144320
    omega
  · exact ZPoleFast.certified_of_fast 1046 230 33461766028 (by decide) (by decide +kernel)
private theorem covers3 : Cover (Triangular row3) 2328 2295 [2301, 2323, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row4 : Request := ⟨⟨⟨840,1172,257,40111⟩,18080990494720,52581870028⟩,4,4,1,514971,4⟩
private theorem rank4 : P3_7_1.BankOK row4.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row4.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (840-2*257) 257=6*18080990494720 := by decide +kernel
    change 6*P1_7_1.nodeRows row4.bank.shape = 262144*P1_7_1_2.sixPerNode (840-2*257) 257 at h
    change P1_7_1.nodeRows row4.bank.shape = 18080990494720
    omega
  · exact ZPoleFast.certified_of_fast 1172 257 52581870028 (by decide) (by decide +kernel)
private theorem covers4 : Cover (Triangular row4) 2328 2295 [2295, 2298, 2307, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row5 : Request := ⟨⟨⟨900,1255,275,45124⟩,22208669286400,69063706767⟩,5,4,1,514971,4⟩
private theorem rank5 : P3_7_1.BankOK row5.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row5.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (900-2*275) 275=6*22208669286400 := by decide +kernel
    change 6*P1_7_1.nodeRows row5.bank.shape = 262144*P1_7_1_2.sixPerNode (900-2*275) 275 at h
    change P1_7_1.nodeRows row5.bank.shape = 22208669286400
    omega
  · exact ZPoleFast.certified_of_fast 1255 275 69063706767 (by decide) (by decide +kernel)
private theorem covers5 : Cover (Triangular row5) 2328 2295 [2305, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row6 : Request := ⟨⟨⟨980,1367,300,45124⟩,28701029826560,97280887191⟩,6,4,1,514971,4⟩
private theorem rank6 : P3_7_1.BankOK row6.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row6.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (980-2*300) 300=6*28701029826560 := by decide +kernel
    change 6*P1_7_1.nodeRows row6.bank.shape = 262144*P1_7_1_2.sixPerNode (980-2*300) 300 at h
    change P1_7_1.nodeRows row6.bank.shape = 28701029826560
    omega
  · exact ZPoleFast.certified_of_fast 1367 300 97280887191 (by decide) (by decide +kernel)
private theorem covers6 : Cover (Triangular row6) 2328 2295 [2296, 2302, 2320, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row7 : Request := ⟨⟨⟨980,1367,300,50764⟩,28701029826560,97280887191⟩,7,4,1,514971,4⟩
private theorem rank7 : P3_7_1.BankOK row7.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row7.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (980-2*300) 300=6*28701029826560 := by decide +kernel
    change 6*P1_7_1.nodeRows row7.bank.shape = 262144*P1_7_1_2.sixPerNode (980-2*300) 300 at h
    change P1_7_1.nodeRows row7.bank.shape = 28701029826560
    omega
  · exact ZPoleFast.certified_of_fast 1367 300 97280887191 (by decide) (by decide +kernel)
private theorem covers7 : Cover (Triangular row7) 2328 2295 [2299, 2314, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row8 : Request := ⟨⟨⟨1100,1534,337,50764⟩,40590907801600,154282558649⟩,8,4,1,514971,4⟩
private theorem rank8 : P3_7_1.BankOK row8.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row8.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1100-2*337) 337=6*40590907801600 := by decide +kernel
    change 6*P1_7_1.nodeRows row8.bank.shape = 262144*P1_7_1_2.sixPerNode (1100-2*337) 337 at h
    change P1_7_1.nodeRows row8.bank.shape = 40590907801600
    omega
  · exact ZPoleFast.certified_of_fast 1534 337 154282558649 (by decide) (by decide +kernel)
private theorem covers8 : Cover (Triangular row8) 2328 2295 [2297, 2306, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row9 : Request := ⟨⟨⟨980,1367,300,57109⟩,28701029826560,97280887191⟩,8,4,1,514971,4⟩
private theorem rank9 : P3_7_1.BankOK row9.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row9.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (980-2*300) 300=6*28701029826560 := by decide +kernel
    change 6*P1_7_1.nodeRows row9.bank.shape = 262144*P1_7_1_2.sixPerNode (980-2*300) 300 at h
    change P1_7_1.nodeRows row9.bank.shape = 28701029826560
    omega
  · exact ZPoleFast.certified_of_fast 1367 300 97280887191 (by decide) (by decide +kernel)
private theorem covers9 : Cover (Triangular row9) 2328 2295 [2299, 2314, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row10 : Request := ⟨⟨⟨1300,1813,398,50764⟩,66922020601856,300603734788⟩,9,4,1,514971,4⟩
private theorem rank10 : P3_7_1.BankOK row10.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row10.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1300-2*398) 398=6*66922020601856 := by decide +kernel
    change 6*P1_7_1.nodeRows row10.bank.shape = 262144*P1_7_1_2.sixPerNode (1300-2*398) 398 at h
    change P1_7_1.nodeRows row10.bank.shape = 66922020601856
    omega
  · exact ZPoleFast.certified_of_fast 1813 398 300603734788 (by decide) (by decide +kernel)
private theorem covers10 : Cover (Triangular row10) 2328 2295 [2295, 2298, 2307, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row11 : Request := ⟨⟨⟨1400,1953,428,57109⟩,83471319433216,404101318588⟩,11,4,1,514971,4⟩
private theorem rank11 : P3_7_1.BankOK row11.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row11.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1400-2*428) 428=6*83471319433216 := by decide +kernel
    change 6*P1_7_1.nodeRows row11.bank.shape = 262144*P1_7_1_2.sixPerNode (1400-2*428) 428 at h
    change P1_7_1.nodeRows row11.bank.shape = 83471319433216
    omega
  · exact ZPoleFast.certified_of_fast 1953 428 404101318588 (by decide) (by decide +kernel)
private theorem covers11 : Cover (Triangular row11) 2328 2295 [2298, 2310, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row12 : Request := ⟨⟨⟨1400,1953,428,64247⟩,83471319433216,404101318588⟩,13,4,1,514971,4⟩
private theorem rank12 : P3_7_1.BankOK row12.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row12.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1400-2*428) 428=6*83471319433216 := by decide +kernel
    change 6*P1_7_1.nodeRows row12.bank.shape = 262144*P1_7_1_2.sixPerNode (1400-2*428) 428 at h
    change P1_7_1.nodeRows row12.bank.shape = 83471319433216
    omega
  · exact ZPoleFast.certified_of_fast 1953 428 404101318588 (by decide) (by decide +kernel)
private theorem covers12 : Cover (Triangular row12) 2328 2295 [2296, 2302, 2320, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row13 : Request := ⟨⟨⟨1650,2302,505,72277⟩,136696169758720,780128565159⟩,16,4,1,514971,4⟩
private theorem rank13 : P3_7_1.BankOK row13.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row13.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1650-2*505) 505=6*136696169758720 := by decide +kernel
    change 6*P1_7_1.nodeRows row13.bank.shape = 262144*P1_7_1_2.sixPerNode (1650-2*505) 505 at h
    change P1_7_1.nodeRows row13.bank.shape = 136696169758720
    omega
  · exact ZPoleFast.certified_of_fast 2302 505 780128565159 (by decide) (by decide +kernel)
private theorem covers13 : Cover (Triangular row13) 2328 2295 [2300, 2318, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row14 : Request := ⟨⟨⟨1900,2650,581,81311⟩,208501785493504,1368743462251⟩,20,4,1,514971,4⟩
private theorem rank14 : P3_7_1.BankOK row14.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row14.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (1900-2*581) 581=6*208501785493504 := by decide +kernel
    change 6*P1_7_1.nodeRows row14.bank.shape = 262144*P1_7_1_2.sixPerNode (1900-2*581) 581 at h
    change P1_7_1.nodeRows row14.bank.shape = 208501785493504
    omega
  · exact ZPoleFast.certified_of_fast 2650 581 1368743462251 (by decide) (by decide +kernel)
private theorem covers14 : Cover (Triangular row14) 2328 2295 [2296, 2302, 2319, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row15 : Request := ⟨⟨⟨2450,3418,750,91474⟩,447161001574400,3787894644150⟩,25,4,1,514971,4⟩
private theorem rank15 : P3_7_1.BankOK row15.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row15.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2450-2*750) 750=6*447161001574400 := by decide +kernel
    change 6*P1_7_1.nodeRows row15.bank.shape = 262144*P1_7_1_2.sixPerNode (2450-2*750) 750 at h
    change P1_7_1.nodeRows row15.bank.shape = 447161001574400
    omega
  · exact ZPoleFast.certified_of_fast 3418 750 3787894644150 (by decide) (by decide +kernel)
private theorem covers15 : Cover (Triangular row15) 2328 2295 [2295, 2297, 2303, 2321, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row16 : Request := ⟨⟨⟨2950,4115,903,115771⟩,780310718447616,7954835517079⟩,34,4,1,514971,4⟩
private theorem rank16 : P3_7_1.BankOK row16.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row16.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2950-2*903) 903=6*780310718447616 := by decide +kernel
    change 6*P1_7_1.nodeRows row16.bank.shape = 262144*P1_7_1_2.sixPerNode (2950-2*903) 903 at h
    change P1_7_1.nodeRows row16.bank.shape = 780310718447616
    omega
  · exact ZPoleFast.certified_of_fast 4115 903 7954835517079 (by decide) (by decide +kernel)
private theorem covers16 : Cover (Triangular row16) 2328 2295 [2295, 2298, 2307, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row17 : Request := ⟨⟨⟨4500,6277,1377,208621⟩,2767515419934720,43027884820762⟩,65,4,1,514971,4⟩
private theorem rank17 : P3_7_1.BankOK row17.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row17.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (4500-2*1377) 1377=6*2767515419934720 := by decide +kernel
    change 6*P1_7_1.nodeRows row17.bank.shape = 262144*P1_7_1_2.sixPerNode (4500-2*1377) 1377 at h
    change P1_7_1.nodeRows row17.bank.shape = 2767515419934720
    omega
  · exact ZPoleFast.certified_of_fast 6277 1377 43027884820762 (by decide) (by decide +kernel)
private theorem covers17 : Cover (Triangular row17) 2328 2295 [2299, 2313, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row18 : Request := ⟨⟨⟨2450,3417,750,334168⟩,447161001574400,3784328185704⟩,48,4,1,514971,4⟩
private theorem rank18 : P3_7_1.BankOK row18.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row18.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (2450-2*750) 750=6*447161001574400 := by decide +kernel
    change 6*P1_7_1.nodeRows row18.bank.shape = 262144*P1_7_1_2.sixPerNode (2450-2*750) 750 at h
    change P1_7_1.nodeRows row18.bank.shape = 447161001574400
    omega
  · exact ZPoleFast.certified_of_fast 3417 750 3784328185704 (by decide) (by decide +kernel)
private theorem covers18 : Cover (Triangular row18) 2328 2295 [2295, 2298, 2307, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

private def row19 : Request := ⟨⟨⟨6500,9068,1989,264035⟩,8337816712642560,187311117098827⟩,90,4,1,514971,4⟩
private theorem rank19 : P3_7_1.BankOK row19.bank := by
  refine ⟨?_, ?_, by decide⟩
  · have h := P1_7_1_2.six_nodeRows row19.bank.shape (by decide) (by decide)
    have eq : 262144*P1_7_1_2.sixPerNode (6500-2*1989) 1989=6*8337816712642560 := by decide +kernel
    change 6*P1_7_1.nodeRows row19.bank.shape = 262144*P1_7_1_2.sixPerNode (6500-2*1989) 1989 at h
    change P1_7_1.nodeRows row19.bank.shape = 8337816712642560
    omega
  · exact ZPoleFast.certified_of_fast 9068 1989 187311117098827 (by decide) (by decide +kernel)
private theorem covers19 : Cover (Triangular row19) 2328 2295 [2296, 2302, 2319, 2328] := by
  exact ⟨by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel),
    by decide, by decide, triangular_of_fast _ _ _ (by decide +kernel), rfl⟩

def plan : Plan where
  count := 20
  positive := by decide
  primeShape := graphShape 4 6
  bank i := ![row0.bank, row1.bank, row2.bank, row3.bank, row4.bank, row5.bank, row6.bank, row7.bank, row8.bank, row9.bank, row10.bank, row11.bank, row12.bank, row13.bank, row14.bank, row15.bank, row16.bank, row17.bank, row18.bank, row19.bank] i
  reserve i := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 11, 13, 16, 20, 25, 34, 65, 48, 90] i
  reserve_zero := by decide
  reserve_small := by intro i; fin_cases i <;> decide
  prime_fit := by decide
  stage_fit := by intro i; fin_cases i <;> decide
  initial_small := by intro k; fin_cases k <;> decide
  degree := 4
  slopeFloor := 1
  physicalFloor := 514971
  seedFloor := 4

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

def price : Pricing := ⟨19/20, 4/5,
  [2334953, 2334953, 2334953, 2334953, 2334953, 2334953, 2334953, 2334953, 2334953, 2334953, 2334953, 2334953, 2334953, 2334953, 2334953, 2334953, 2334953, 2334953, 2334953],
  [1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482, 1167482], ![5452005512209, 5452031196692, 0, 0], 20060116111362581⟩

theorem priced : Priced price plan 4 6 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_, ?_, by decide +kernel⟩
  · intro i; fin_cases i <;> decide +kernel
  · funext k; fin_cases k <;> decide +kernel

def certificate : Certified 4 4 4 6 where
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

end Checkpoint.HelperRescue.Graph.Quart4To6
