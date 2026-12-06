import ProximityPrize.SubmissionLower.Z6969Pack0642_73
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalGeometry_73

section ZMerged_Bundle6970_570ed6352981c4e3
section Pack_R6970Height2308MainRank00

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Research6970.Height2308.MainFreeRank

private theorem pack_R6970Height2308MainRank00_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ := by
  let shape : K1_14.Shape := ⟨m,b,j,u⟩
  have actual := P1_7_1_2.six_nodeRows shape jm mb
  change 6*P1_7_1.nodeRows shape = 262144*P1_7_1_2.sixPerNode (m-2*j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows shape = N; omega, pole, small⟩

private theorem pole_459_103 :
    P1_7_1.groupedPoleMoment 459 103 ≤ 1273186793 :=
  _root_.PoleAffine6970.certified 459 103 1273186793 (by decide) (by decide +kernel)

private theorem pole_460_103 :
    P1_7_1.groupedPoleMoment 460 103 ≤ 1282119717 :=
  _root_.PoleAffine6970.certified 460 103 1282119717 (by decide) (by decide +kernel)

private theorem pole_462_104 :
    P1_7_1.groupedPoleMoment 462 104 ≤ 1309815439 :=
  _root_.PoleAffine6970.certified 462 104 1309815439 (by decide) (by decide +kernel)

private theorem pole_476_107 :
    P1_7_1.groupedPoleMoment 476 107 ≤ 1473567056 :=
  _root_.PoleAffine6970.certified 476 107 1473567056 (by decide) (by decide +kernel)

private theorem pole_478_107 :
    P1_7_1.groupedPoleMoment 478 107 ≤ 1493553518 :=
  _root_.PoleAffine6970.certified 478 107 1493553518 (by decide) (by decide +kernel)

private theorem pole_484_108 :
    P1_7_1.groupedPoleMoment 484 108 ≤ 1565802843 :=
  _root_.PoleAffine6970.certified 484 108 1565802843 (by decide) (by decide +kernel)

private theorem pole_485_108 :
    P1_7_1.groupedPoleMoment 485 108 ≤ 1576220082 :=
  _root_.PoleAffine6970.certified 485 108 1576220082 (by decide) (by decide +kernel)

private theorem pole_485_109 :
    P1_7_1.groupedPoleMoment 485 109 ≤ 1587445741 :=
  _root_.PoleAffine6970.certified 485 109 1587445741 (by decide) (by decide +kernel)

private theorem pole_508_114 :
    P1_7_1.groupedPoleMoment 508 114 ≤ 1907029968 :=
  _root_.PoleAffine6970.certified 508 114 1907029968 (by decide) (by decide +kernel)

private theorem pole_512_115 :
    P1_7_1.groupedPoleMoment 512 115 ≤ 1968907529 :=
  _root_.PoleAffine6970.certified 512 115 1968907529 (by decide) (by decide +kernel)

theorem bank_331_459_103 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨331,459,103,u⟩,1130132144128,1273186793⟩ :=
  pack_R6970Height2308MainRank00_bank_checked 331 459 103 u 1130132144128 1273186793
    (by decide) (by decide) (by decide) (by decide) pole_459_103

theorem bank_332_460_103 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨332,460,103,u⟩,1137779408896,1282119717⟩ :=
  pack_R6970Height2308MainRank00_bank_checked 332 460 103 u 1137779408896 1282119717
    (by decide) (by decide) (by decide) (by decide) pole_460_103

theorem bank_333_462_104 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨333,462,104,u⟩,1153788805120,1309815439⟩ :=
  pack_R6970Height2308MainRank00_bank_checked 333 462 104 u 1153788805120 1309815439
    (by decide) (by decide) (by decide) (by decide) pole_462_104

theorem bank_343_476_107 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨343,476,107,u⟩,1259288395776,1473567056⟩ :=
  pack_R6970Height2308MainRank00_bank_checked 343 476 107 u 1259288395776 1473567056
    (by decide) (by decide) (by decide) (by decide) pole_476_107

theorem bank_345_478_107 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨345,478,107,u⟩,1275765719040,1493553518⟩ :=
  pack_R6970Height2308MainRank00_bank_checked 345 478 107 u 1275765719040 1493553518
    (by decide) (by decide) (by decide) (by decide) pole_478_107

theorem bank_349_484_108 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨349,484,108,u⟩,1318247464960,1565802843⟩ :=
  pack_R6970Height2308MainRank00_bank_checked 349 484 108 u 1318247464960 1565802843
    (by decide) (by decide) (by decide) (by decide) pole_484_108

theorem bank_350_485_108 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨350,485,108,u⟩,1326705278976,1576220082⟩ :=
  pack_R6970Height2308MainRank00_bank_checked 350 485 108 u 1326705278976 1576220082
    (by decide) (by decide) (by decide) (by decide) pole_485_108

theorem bank_350_485_109 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨350,485,109,u⟩,1335921213440,1587445741⟩ :=
  pack_R6970Height2308MainRank00_bank_checked 350 485 109 u 1335921213440 1587445741
    (by decide) (by decide) (by decide) (by decide) pole_485_109

theorem bank_366_508_114 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨366,508,114,u⟩,1526923264000,1907029968⟩ :=
  pack_R6970Height2308MainRank00_bank_checked 366 508 114 u 1526923264000 1907029968
    (by decide) (by decide) (by decide) (by decide) pole_508_114

theorem bank_369_512_115 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨369,512,115,u⟩,1565288038400,1968907529⟩ :=
  pack_R6970Height2308MainRank00_bank_checked 369 512 115 u 1565288038400 1968907529
    (by decide) (by decide) (by decide) (by decide) pole_512_115

end Research6970.Height2308.MainFreeRank
end Pack_R6970Height2308MainRank00

section Pack_R6970Height2308MainRank01

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Research6970.Height2308.MainFreeRank

private theorem pack_R6970Height2308MainRank01_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.MainFreeRank.pack_R6970Height2308MainRank00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_526_118 :
    P1_7_1.groupedPoleMoment 526 118 ≤ 2190246695 :=
  _root_.PoleAffine6970.certified 526 118 2190246695 (by decide) (by decide +kernel)

private theorem pole_531_120 :
    P1_7_1.groupedPoleMoment 531 120 ≤ 2287289170 :=
  _root_.PoleAffine6970.certified 531 120 2287289170 (by decide) (by decide +kernel)

private theorem pole_534_120 :
    P1_7_1.groupedPoleMoment 534 120 ≤ 2329089104 :=
  _root_.PoleAffine6970.certified 534 120 2329089104 (by decide) (by decide +kernel)

private theorem pole_536_123 :
    P1_7_1.groupedPoleMoment 536 123 ≤ 2402469105 :=
  _root_.PoleAffine6970.certified 536 123 2402469105 (by decide) (by decide +kernel)

private theorem pole_537_121 :
    P1_7_1.groupedPoleMoment 537 121 ≤ 2386617493 :=
  _root_.PoleAffine6970.certified 537 121 2386617493 (by decide) (by decide +kernel)

private theorem pole_539_123 :
    P1_7_1.groupedPoleMoment 539 123 ≤ 2445981139 :=
  _root_.PoleAffine6970.certified 539 123 2445981139 (by decide) (by decide +kernel)

private theorem pole_540_122 :
    P1_7_1.groupedPoleMoment 540 122 ≤ 2445193095 :=
  _root_.PoleAffine6970.certified 540 122 2445193095 (by decide) (by decide +kernel)

private theorem pole_543_122 :
    P1_7_1.groupedPoleMoment 543 122 ≤ 2489131032 :=
  _root_.PoleAffine6970.certified 543 122 2489131032 (by decide) (by decide +kernel)

private theorem pole_546_123 :
    P1_7_1.groupedPoleMoment 546 123 ≤ 2549591695 :=
  _root_.PoleAffine6970.certified 546 123 2549591695 (by decide) (by decide +kernel)

theorem bank_379_526_118 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨379,526,118,u⟩,1694207836160,2190246695⟩ :=
  pack_R6970Height2308MainRank01_bank_checked 379 526 118 u 1694207836160 2190246695
    (by decide) (by decide) (by decide) (by decide) pole_526_118

theorem bank_383_531_120 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨383,531,120,u⟩,1756494823424,2287289170⟩ :=
  pack_R6970Height2308MainRank01_bank_checked 383 531 120 u 1756494823424 2287289170
    (by decide) (by decide) (by decide) (by decide) pole_531_120

theorem bank_385_534_120 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨385,534,120,u⟩,1777080729600,2329089104⟩ :=
  pack_R6970Height2308MainRank01_bank_checked 385 534 120 u 1777080729600 2329089104
    (by decide) (by decide) (by decide) (by decide) pole_534_120

theorem bank_387_537_121 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨387,537,121,u⟩,1809037393920,2386617493⟩ :=
  pack_R6970Height2308MainRank01_bank_checked 387 537 121 u 1809037393920 2386617493
    (by decide) (by decide) (by decide) (by decide) pole_537_121

theorem bank_387_536_123 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨387,536,123,u⟩,1831412432896,2402469105⟩ :=
  pack_R6970Height2308MainRank01_bank_checked 387 536 123 u 1831412432896 2402469105
    (by decide) (by decide) (by decide) (by decide) pole_536_123

theorem bank_389_539_123 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨389,539,123,u⟩,1852671262720,2445981139⟩ :=
  pack_R6970Height2308MainRank01_bank_checked 389 539 123 u 1852671262720 2445981139
    (by decide) (by decide) (by decide) (by decide) pole_539_123

theorem bank_390_540_122 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨390,540,122,u⟩,1851971338240,2445193095⟩ :=
  pack_R6970Height2308MainRank01_bank_checked 390 540 122 u 1851971338240 2445193095
    (by decide) (by decide) (by decide) (by decide) pole_540_122

theorem bank_392_543_122 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨392,543,122,u⟩,1873284431872,2489131032⟩ :=
  pack_R6970Height2308MainRank01_bank_checked 392 543 122 u 1873284431872 2489131032
    (by decide) (by decide) (by decide) (by decide) pole_543_122

theorem bank_394_546_123 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨394,546,123,u⟩,1906387189760,2549591695⟩ :=
  pack_R6970Height2308MainRank01_bank_checked 394 546 123 u 1906387189760 2549591695
    (by decide) (by decide) (by decide) (by decide) pole_546_123

end Research6970.Height2308.MainFreeRank
end Pack_R6970Height2308MainRank01

section Pack_R6970Height2308MainRank02

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Research6970.Height2308.MainFreeRank

private theorem pack_R6970Height2308MainRank02_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.MainFreeRank.pack_R6970Height2308MainRank00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_549_124 :
    P1_7_1.groupedPoleMoment 549 124 ≤ 2611134733 :=
  _root_.PoleAffine6970.certified 549 124 2611134733 (by decide) (by decide +kernel)

private theorem pole_552_124 :
    P1_7_1.groupedPoleMoment 552 124 ≤ 2657282358 :=
  _root_.PoleAffine6970.certified 552 124 2657282358 (by decide) (by decide +kernel)

private theorem pole_567_128 :
    P1_7_1.groupedPoleMoment 567 128 ≤ 2968208542 :=
  _root_.PoleAffine6970.certified 567 128 2968208542 (by decide) (by decide +kernel)

private theorem pole_568_127 :
    P1_7_1.groupedPoleMoment 568 127 ≤ 2967080184 :=
  _root_.PoleAffine6970.certified 568 127 2967080184 (by decide) (by decide +kernel)

private theorem pole_578_130 :
    P1_7_1.groupedPoleMoment 578 130 ≤ 3195302144 :=
  _root_.PoleAffine6970.certified 578 130 3195302144 (by decide) (by decide +kernel)

private theorem pole_632_142 :
    P1_7_1.groupedPoleMoment 632 142 ≤ 4558241801 :=
  _root_.PoleAffine6970.certified 632 142 4558241801 (by decide) (by decide +kernel)

private theorem pole_664_150 :
    P1_7_1.groupedPoleMoment 664 150 ≤ 5573688426 :=
  _root_.PoleAffine6970.certified 664 150 5573688426 (by decide) (by decide +kernel)

private theorem pole_671_150 :
    P1_7_1.groupedPoleMoment 671 150 ≤ 5764871187 :=
  _root_.PoleAffine6970.certified 671 150 5764871187 (by decide) (by decide +kernel)

private theorem pole_742_167 :
    P1_7_1.groupedPoleMoment 742 167 ≤ 8655196727 :=
  _root_.PoleAffine6970.certified 742 167 8655196727 (by decide) (by decide +kernel)

private theorem pole_743_167 :
    P1_7_1.groupedPoleMoment 743 167 ≤ 8692774911 :=
  _root_.PoleAffine6970.certified 743 167 8692774911 (by decide) (by decide +kernel)

theorem bank_396_549_124 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨396,549,124,u⟩,1939865600000,2611134733⟩ :=
  pack_R6970Height2308MainRank02_bank_checked 396 549 124 u 1939865600000 2611134733
    (by decide) (by decide) (by decide) (by decide) pole_549_124

theorem bank_398_552_124 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨398,552,124,u⟩,1961852928000,2657282358⟩ :=
  pack_R6970Height2308MainRank02_bank_checked 398 552 124 u 1961852928000 2657282358
    (by decide) (by decide) (by decide) (by decide) pole_552_124

theorem bank_410_568_127 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨410,568,127,u⟩,2134649077760,2967080184⟩ :=
  pack_R6970Height2308MainRank02_bank_checked 410 568 127 u 2134649077760 2967080184
    (by decide) (by decide) (by decide) (by decide) pole_568_127

theorem bank_409_567_128 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨409,567,128,u⟩,2135573135360,2968208542⟩ :=
  pack_R6970Height2308MainRank02_bank_checked 409 567 128 u 2135573135360 2968208542
    (by decide) (by decide) (by decide) (by decide) pole_567_128

theorem bank_417_578_130 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨417,578,130,u⟩,2256297787392,3195302144⟩ :=
  pack_R6970Height2308MainRank02_bank_checked 417 578 130 u 2256297787392 3195302144
    (by decide) (by decide) (by decide) (by decide) pole_578_130

theorem bank_456_632_142 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨456,632,142,u⟩,2945134100480,4558241801⟩ :=
  pack_R6970Height2308MainRank02_bank_checked 456 632 142 u 2945134100480 4558241801
    (by decide) (by decide) (by decide) (by decide) pole_632_142

theorem bank_479_664_150 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨479,664,150,u⟩,3426368880640,5573688426⟩ :=
  pack_R6970Height2308MainRank02_bank_checked 479 664 150 u 3426368880640 5573688426
    (by decide) (by decide) (by decide) (by decide) pole_664_150

theorem bank_484_671_150 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨484,671,150,u⟩,3506921799680,5764871187⟩ :=
  pack_R6970Height2308MainRank02_bank_checked 484 671 150 u 3506921799680 5764871187
    (by decide) (by decide) (by decide) (by decide) pole_671_150

theorem bank_535_742_167 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨535,742,167,u⟩,4757735342080,8655196727⟩ :=
  pack_R6970Height2308MainRank02_bank_checked 535 742 167 u 4757735342080 8655196727
    (by decide) (by decide) (by decide) (by decide) pole_742_167

theorem bank_536_743_167 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨536,743,167,u⟩,4777663528960,8692774911⟩ :=
  pack_R6970Height2308MainRank02_bank_checked 536 743 167 u 4777663528960 8692774911
    (by decide) (by decide) (by decide) (by decide) pole_743_167

end Research6970.Height2308.MainFreeRank
end Pack_R6970Height2308MainRank02

section Pack_R6970Height2308MainRank03

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Research6970.Height2308.MainFreeRank

private theorem pack_R6970Height2308MainRank03_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.MainFreeRank.pack_R6970Height2308MainRank00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_754_170 :
    P1_7_1.groupedPoleMoment 754 170 ≤ 9239757637 :=
  _root_.PoleAffine6970.certified 754 170 9239757637 (by decide) (by decide +kernel)

private theorem pole_757_170 :
    P1_7_1.groupedPoleMoment 757 170 ≤ 9358541761 :=
  _root_.PoleAffine6970.certified 757 170 9358541761 (by decide) (by decide +kernel)

private theorem pole_768_173 :
    P1_7_1.groupedPoleMoment 768 173 ≤ 9936429387 :=
  _root_.PoleAffine6970.certified 768 173 9936429387 (by decide) (by decide +kernel)

private theorem pole_772_174 :
    P1_7_1.groupedPoleMoment 772 174 ≤ 10148954503 :=
  _root_.PoleAffine6970.certified 772 174 10148954503 (by decide) (by decide +kernel)

private theorem pole_773_175 :
    P1_7_1.groupedPoleMoment 773 175 ≤ 10236498384 :=
  _root_.PoleAffine6970.certified 773 175 10236498384 (by decide) (by decide +kernel)

private theorem pole_783_179 :
    P1_7_1.groupedPoleMoment 783 179 ≤ 10856426485 :=
  _root_.PoleAffine6970.certified 783 179 10856426485 (by decide) (by decide +kernel)

private theorem pole_784_176 :
    P1_7_1.groupedPoleMoment 784 176 ≤ 10759819420 :=
  _root_.PoleAffine6970.certified 784 176 10759819420 (by decide) (by decide +kernel)

private theorem pole_789_178 :
    P1_7_1.groupedPoleMoment 789 178 ≤ 11078415799 :=
  _root_.PoleAffine6970.certified 789 178 11078415799 (by decide) (by decide +kernel)

private theorem pole_790_178 :
    P1_7_1.groupedPoleMoment 790 178 ≤ 11123653753 :=
  _root_.PoleAffine6970.certified 790 178 11123653753 (by decide) (by decide +kernel)

private theorem pole_792_179 :
    P1_7_1.groupedPoleMoment 792 179 ≤ 11263133155 :=
  _root_.PoleAffine6970.certified 792 179 11263133155 (by decide) (by decide +kernel)

theorem bank_544_754_170 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨544,754,170,u⟩,5005415546880,9239757637⟩ :=
  pack_R6970Height2308MainRank03_bank_checked 544 754 170 u 5005415546880 9239757637
    (by decide) (by decide) (by decide) (by decide) pole_754_170

theorem bank_546_757_170 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨546,757,170,u⟩,5046700867584,9358541761⟩ :=
  pack_R6970Height2308MainRank03_bank_checked 546 757 170 u 5046700867584 9358541761
    (by decide) (by decide) (by decide) (by decide) pole_757_170

theorem bank_554_768_173 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨554,768,173,u⟩,5282866135040,9936429387⟩ :=
  pack_R6970Height2308MainRank03_bank_checked 554 768 173 u 5282866135040 9936429387
    (by decide) (by decide) (by decide) (by decide) pole_768_173

theorem bank_557_772_174 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨557,772,174,u⟩,5370380288000,10148954503⟩ :=
  pack_R6970Height2308MainRank03_bank_checked 557 772 174 u 5370380288000 10148954503
    (by decide) (by decide) (by decide) (by decide) pole_772_174

theorem bank_558_773_175 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨558,773,175,u⟩,5415301545984,10236498384⟩ :=
  pack_R6970Height2308MainRank03_bank_checked 558 773 175 u 5415301545984 10236498384
    (by decide) (by decide) (by decide) (by decide) pole_773_175

theorem bank_565_783_179 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨565,783,179,u⟩,5664087736320,10856426485⟩ :=
  pack_R6970Height2308MainRank03_bank_checked 565 783 179 u 5664087736320 10856426485
    (by decide) (by decide) (by decide) (by decide) pole_783_179

theorem bank_565_784_176 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨565,784,176,u⟩,5592514822144,10759819420⟩ :=
  pack_R6970Height2308MainRank03_bank_checked 565 784 176 u 5592514822144 10759819420
    (by decide) (by decide) (by decide) (by decide) pole_784_176

theorem bank_569_789_178 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨569,789,178,u⟩,5730096906240,11078415799⟩ :=
  pack_R6970Height2308MainRank03_bank_checked 569 789 178 u 5730096906240 11078415799
    (by decide) (by decide) (by decide) (by decide) pole_789_178

theorem bank_570_790_178 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨570,790,178,u⟩,5752667242496,11123653753⟩ :=
  pack_R6970Height2308MainRank03_bank_checked 570 790 178 u 5752667242496 11123653753
    (by decide) (by decide) (by decide) (by decide) pole_790_178

theorem bank_571_792_179 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨571,792,179,u⟩,5799700070400,11263133155⟩ :=
  pack_R6970Height2308MainRank03_bank_checked 571 792 179 u 5799700070400 11263133155
    (by decide) (by decide) (by decide) (by decide) pole_792_179

end Research6970.Height2308.MainFreeRank
end Pack_R6970Height2308MainRank03

section Pack_R6970Height2308MainRank04

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Research6970.Height2308.MainFreeRank

private theorem pack_R6970Height2308MainRank04_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.MainFreeRank.pack_R6970Height2308MainRank00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_804_183 :
    P1_7_1.groupedPoleMoment 804 183 ≤ 12024934101 :=
  _root_.PoleAffine6970.certified 804 183 12024934101 (by decide) (by decide +kernel)

private theorem pole_808_182 :
    P1_7_1.groupedPoleMoment 808 182 ≤ 12166928347 :=
  _root_.PoleAffine6970.certified 808 182 12166928347 (by decide) (by decide +kernel)

private theorem pole_808_183 :
    P1_7_1.groupedPoleMoment 808 183 ≤ 12218519581 :=
  _root_.PoleAffine6970.certified 808 183 12218519581 (by decide) (by decide +kernel)

private theorem pole_822_186 :
    P1_7_1.groupedPoleMoment 822 186 ≤ 13076073849 :=
  _root_.PoleAffine6970.certified 822 186 13076073849 (by decide) (by decide +kernel)

private theorem pole_827_186 :
    P1_7_1.groupedPoleMoment 827 186 ≤ 13333726189 :=
  _root_.PoleAffine6970.certified 827 186 13333726189 (by decide) (by decide +kernel)

private theorem pole_869_191 :
    P1_7_1.groupedPoleMoment 869 191 ≤ 15961181802 :=
  _root_.PoleAffine6970.certified 869 191 15961181802 (by decide) (by decide +kernel)

private theorem pole_872_199 :
    P1_7_1.groupedPoleMoment 872 199 ≤ 16659415961 :=
  _root_.PoleAffine6970.certified 872 199 16659415961 (by decide) (by decide +kernel)

private theorem pole_873_189 :
    P1_7_1.groupedPoleMoment 873 189 ≤ 16066866815 :=
  _root_.PoleAffine6970.certified 873 189 16066866815 (by decide) (by decide +kernel)

private theorem pole_874_192 :
    P1_7_1.groupedPoleMoment 874 192 ≤ 16324293630 :=
  _root_.PoleAffine6970.certified 874 192 16324293630 (by decide) (by decide +kernel)

private theorem pole_876_193 :
    P1_7_1.groupedPoleMoment 876 193 ≤ 16511045844 :=
  _root_.PoleAffine6970.certified 876 193 16511045844 (by decide) (by decide +kernel)

theorem bank_583_808_182 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨583,808,182,u⟩,6152678014976,12166928347⟩ :=
  pack_R6970Height2308MainRank04_bank_checked 583 808 182 u 6152678014976 12166928347
    (by decide) (by decide) (by decide) (by decide) pole_808_182

theorem bank_583_808_183 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨583,808,183,u⟩,6178115420160,12218519581⟩ :=
  pack_R6970Height2308MainRank04_bank_checked 583 808 183 u 6178115420160 12218519581
    (by decide) (by decide) (by decide) (by decide) pole_808_183

theorem bank_593_822_186 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨593,822,186,u⟩,6496988692480,13076073849⟩ :=
  pack_R6970Height2308MainRank04_bank_checked 593 822 186 u 6496988692480 13076073849
    (by decide) (by decide) (by decide) (by decide) pole_822_186

theorem bank_596_827_186 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨596,827,186,u⟩,6570814210048,13333726189⟩ :=
  pack_R6970Height2308MainRank04_bank_checked 596 827 186 u 6570814210048 13333726189
    (by decide) (by decide) (by decide) (by decide) pole_827_186

theorem bank_580_804_183 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨580,804,183,u⟩,6107138359296,12024934101⟩ :=
  pack_R6970Height2308MainRank04_bank_checked 580 804 183 u 6107138359296 12024934101
    (by decide) (by decide) (by decide) (by decide) pole_804_183

theorem bank_626_869_191 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨626,869,191,u⟩,7482311180288,15961181802⟩ :=
  pack_R6970Height2308MainRank04_bank_checked 626 869 191 u 7482311180288 15961181802
    (by decide) (by decide) (by decide) (by decide) pole_869_191

theorem bank_630_874_192 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨630,874,192,u⟩,7619678044160,16324293630⟩ :=
  pack_R6970Height2308MainRank04_bank_checked 630 874 192 u 7619678044160 16324293630
    (by decide) (by decide) (by decide) (by decide) pole_874_192

theorem bank_628_873_189 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨628,873,189,u⟩,7476010024960,16066866815⟩ :=
  pack_R6970Height2308MainRank04_bank_checked 628 873 189 u 7476010024960 16066866815
    (by decide) (by decide) (by decide) (by decide) pole_873_189

theorem bank_629_872_199 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨629,872,199,u⟩,7800514150400,16659415961⟩ :=
  pack_R6970Height2308MainRank04_bank_checked 629 872 199 u 7800514150400 16659415961
    (by decide) (by decide) (by decide) (by decide) pole_872_199

theorem bank_631_876_193 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨631,876,193,u⟩,7676856107008,16511045844⟩ :=
  pack_R6970Height2308MainRank04_bank_checked 631 876 193 u 7676856107008 16511045844
    (by decide) (by decide) (by decide) (by decide) pole_876_193

end Research6970.Height2308.MainFreeRank
end Pack_R6970Height2308MainRank04

section Pack_R6970Height2308MainRank05

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Research6970.Height2308.MainFreeRank

private theorem pack_R6970Height2308MainRank05_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.MainFreeRank.pack_R6970Height2308MainRank00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_880_193 :
    P1_7_1.groupedPoleMoment 880 193 ≤ 16754705382 :=
  _root_.PoleAffine6970.certified 880 193 16754705382 (by decide) (by decide +kernel)

private theorem pole_886_195 :
    P1_7_1.groupedPoleMoment 886 195 ≤ 17262193306 :=
  _root_.PoleAffine6970.certified 886 195 17262193306 (by decide) (by decide +kernel)

private theorem pole_889_195 :
    P1_7_1.groupedPoleMoment 889 195 ≤ 17450849480 :=
  _root_.PoleAffine6970.certified 889 195 17450849480 (by decide) (by decide +kernel)

private theorem pole_892_196 :
    P1_7_1.groupedPoleMoment 892 196 ≤ 17710998789 :=
  _root_.PoleAffine6970.certified 892 196 17710998789 (by decide) (by decide +kernel)

private theorem pole_895_196 :
    P1_7_1.groupedPoleMoment 895 196 ≤ 17903245967 :=
  _root_.PoleAffine6970.certified 895 196 17903245967 (by decide) (by decide +kernel)

private theorem pole_901_198 :
    P1_7_1.groupedPoleMoment 901 198 ≤ 18436579771 :=
  _root_.PoleAffine6970.certified 901 198 18436579771 (by decide) (by decide +kernel)

private theorem pole_904_199 :
    P1_7_1.groupedPoleMoment 904 199 ≤ 18707612761 :=
  _root_.PoleAffine6970.certified 904 199 18707612761 (by decide) (by decide +kernel)

private theorem pole_907_199 :
    P1_7_1.groupedPoleMoment 907 199 ≤ 18907987461 :=
  _root_.PoleAffine6970.certified 907 199 18907987461 (by decide) (by decide +kernel)

private theorem pole_912_201 :
    P1_7_1.groupedPoleMoment 912 201 ≤ 19394973127 :=
  _root_.PoleAffine6970.certified 912 201 19394973127 (by decide) (by decide +kernel)

private theorem pole_914_201 :
    P1_7_1.groupedPoleMoment 914 201 ≤ 19532087394 :=
  _root_.PoleAffine6970.certified 914 201 19532087394 (by decide) (by decide +kernel)

theorem bank_634_880_193 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨634,880,193,u⟩,7758708736000,16754705382⟩ :=
  pack_R6970Height2308MainRank05_bank_checked 634 880 193 u 7758708736000 16754705382
    (by decide) (by decide) (by decide) (by decide) pole_880_193

theorem bank_638_886_195 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨638,886,195,u⟩,7930203602944,17262193306⟩ :=
  pack_R6970Height2308MainRank05_bank_checked 638 886 195 u 7930203602944 17262193306
    (by decide) (by decide) (by decide) (by decide) pole_886_195

theorem bank_640_889_195 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨640,889,195,u⟩,7985899765760,17450849480⟩ :=
  pack_R6970Height2308MainRank05_bank_checked 640 889 195 u 7985899765760 17450849480
    (by decide) (by decide) (by decide) (by decide) pole_889_195

theorem bank_643_892_196 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨643,892,196,u⟩,8101138268160,17710998789⟩ :=
  pack_R6970Height2308MainRank05_bank_checked 643 892 196 u 8101138268160 17710998789
    (by decide) (by decide) (by decide) (by decide) pole_892_196

theorem bank_645_895_196 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨645,895,196,u⟩,8157583376384,17903245967⟩ :=
  pack_R6970Height2308MainRank05_bank_checked 645 895 196 u 8157583376384 17903245967
    (by decide) (by decide) (by decide) (by decide) pole_895_196

theorem bank_649_901_198 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨649,901,198,u⟩,8334927462400,18436579771⟩ :=
  pack_R6970Height2308MainRank05_bank_checked 649 901 198 u 8334927462400 18436579771
    (by decide) (by decide) (by decide) (by decide) pole_901_198

theorem bank_651_904_199 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨651,904,199,u⟩,8424521728000,18707612761⟩ :=
  pack_R6970Height2308MainRank05_bank_checked 651 904 199 u 8424521728000 18707612761
    (by decide) (by decide) (by decide) (by decide) pole_904_199

theorem bank_653_907_199 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨653,907,199,u⟩,8482507980800,18907987461⟩ :=
  pack_R6970Height2308MainRank05_bank_checked 653 907 199 u 8482507980800 18907987461
    (by decide) (by decide) (by decide) (by decide) pole_907_199

theorem bank_657_912_201 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨657,912,201,u⟩,8664449024000,19394973127⟩ :=
  pack_R6970Height2308MainRank05_bank_checked 657 912 201 u 8664449024000 19394973127
    (by decide) (by decide) (by decide) (by decide) pole_912_201

theorem bank_658_914_201 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨658,914,201,u⟩,8693970370560,19532087394⟩ :=
  pack_R6970Height2308MainRank05_bank_checked 658 914 201 u 8693970370560 19532087394
    (by decide) (by decide) (by decide) (by decide) pole_914_201

end Research6970.Height2308.MainFreeRank
end Pack_R6970Height2308MainRank05

section Pack_R6970Height2308MainRank06

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Research6970.Height2308.MainFreeRank

private theorem pack_R6970Height2308MainRank06_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.MainFreeRank.pack_R6970Height2308MainRank00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_922_207 :
    P1_7_1.groupedPoleMoment 922 207 ≤ 20550046594 :=
  _root_.PoleAffine6970.certified 922 207 20550046594 (by decide) (by decide +kernel)

private theorem pole_928_204 :
    P1_7_1.groupedPoleMoment 928 204 ≤ 20747512695 :=
  _root_.PoleAffine6970.certified 928 204 20747512695 (by decide) (by decide +kernel)

private theorem pole_931_204 :
    P1_7_1.groupedPoleMoment 931 204 ≤ 20963968915 :=
  _root_.PoleAffine6970.certified 931 204 20963968915 (by decide) (by decide +kernel)

private theorem pole_934_205 :
    P1_7_1.groupedPoleMoment 934 205 ≤ 21262440153 :=
  _root_.PoleAffine6970.certified 934 205 21262440153 (by decide) (by decide +kernel)

private theorem pole_1084_243 :
    P1_7_1.groupedPoleMoment 1084 243 ≤ 39166240361 :=
  _root_.PoleAffine6970.certified 1084 243 39166240361 (by decide) (by decide +kernel)

private theorem pole_1140_256 :
    P1_7_1.groupedPoleMoment 1140 256 ≤ 47955479838 :=
  _root_.PoleAffine6970.certified 1140 256 47955479838 (by decide) (by decide +kernel)

private theorem pole_1203_270 :
    P1_7_1.groupedPoleMoment 1203 270 ≤ 59420041004 :=
  _root_.PoleAffine6970.certified 1203 270 59420041004 (by decide) (by decide +kernel)

private theorem pole_1236_275 :
    P1_7_1.groupedPoleMoment 1236 275 ≤ 65755659593 :=
  _root_.PoleAffine6970.certified 1236 275 65755659593 (by decide) (by decide +kernel)

private theorem pole_1236_277 :
    P1_7_1.groupedPoleMoment 1236 277 ≤ 66125876916 :=
  _root_.PoleAffine6970.certified 1236 277 66125876916 (by decide) (by decide +kernel)

private theorem pole_1257_281 :
    P1_7_1.groupedPoleMoment 1257 281 ≤ 70590385272 :=
  _root_.PoleAffine6970.certified 1257 281 70590385272 (by decide) (by decide +kernel)

theorem bank_665_922_207 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨665,922,207,u⟩,9102289797120,20550046594⟩ :=
  pack_R6970Height2308MainRank06_bank_checked 665 922 207 u 9102289797120 20550046594
    (by decide) (by decide) (by decide) (by decide) pole_922_207

theorem bank_669_928_204 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨669,928,204,u⟩,9124056924160,20747512695⟩ :=
  pack_R6970Height2308MainRank06_bank_checked 669 928 204 u 9124056924160 20747512695
    (by decide) (by decide) (by decide) (by decide) pole_928_204

theorem bank_671_931_204 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨671,931,204,u⟩,9185158758400,20963968915⟩ :=
  pack_R6970Height2308MainRank06_bank_checked 671 931 204 u 9185158758400 20963968915
    (by decide) (by decide) (by decide) (by decide) pole_931_204

theorem bank_673_934_205 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨673,934,205,u⟩,9280779976704,21262440153⟩ :=
  pack_R6970Height2308MainRank06_bank_checked 673 934 205 u 9280779976704 21262440153
    (by decide) (by decide) (by decide) (by decide) pole_934_205

theorem bank_782_1084_243 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨782,1084,243,u⟩,14766753447936,39166240361⟩ :=
  pack_R6970Height2308MainRank06_bank_checked 782 1084 243 u 14766753447936 39166240361
    (by decide) (by decide) (by decide) (by decide) pole_1084_243

theorem bank_822_1140_256 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨822,1140,256,u⟩,17174554214400,47955479838⟩ :=
  pack_R6970Height2308MainRank06_bank_checked 822 1140 256 u 17174554214400 47955479838
    (by decide) (by decide) (by decide) (by decide) pole_1140_256

theorem bank_867_1203_270 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨867,1203,270,u⟩,20145671503872,59420041004⟩ :=
  pack_R6970Height2308MainRank06_bank_checked 867 1203 270 u 20145671503872 59420041004
    (by decide) (by decide) (by decide) (by decide) pole_1203_270

theorem bank_891_1236_275 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨891,1236,275,u⟩,21714760105984,65755659593⟩ :=
  pack_R6970Height2308MainRank06_bank_checked 891 1236 275 u 21714760105984 65755659593
    (by decide) (by decide) (by decide) (by decide) pole_1236_275

theorem bank_891_1236_277 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨891,1236,277,u⟩,21834023567360,66125876916⟩ :=
  pack_R6970Height2308MainRank06_bank_checked 891 1236 277 u 21834023567360 66125876916
    (by decide) (by decide) (by decide) (by decide) pole_1236_277

theorem bank_906_1257_281 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨906,1257,281,u⟩,22912574947328,70590385272⟩ :=
  pack_R6970Height2308MainRank06_bank_checked 906 1257 281 u 22912574947328 70590385272
    (by decide) (by decide) (by decide) (by decide) pole_1257_281

end Research6970.Height2308.MainFreeRank
end Pack_R6970Height2308MainRank06

section Pack_R6970Height2308MainRank07

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Research6970.Height2308.MainFreeRank

private theorem pack_R6970Height2308MainRank07_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.MainFreeRank.pack_R6970Height2308MainRank00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_242_53 :
    P1_7_1.groupedPoleMoment 242 53 ≤ 98129954 :=
  _root_.PoleAffine6970.certified 242 53 98129954 (by decide) (by decide +kernel)

private theorem pole_242_54 :
    P1_7_1.groupedPoleMoment 242 54 ≤ 99540078 :=
  _root_.PoleAffine6970.certified 242 54 99540078 (by decide) (by decide +kernel)

private theorem pole_264_59 :
    P1_7_1.groupedPoleMoment 264 59 ≤ 140746391 :=
  _root_.PoleAffine6970.certified 264 59 140746391 (by decide) (by decide +kernel)

private theorem pole_1270_285 :
    P1_7_1.groupedPoleMoment 1270 285 ≤ 73770661510 :=
  _root_.PoleAffine6970.certified 1270 285 73770661510 (by decide) (by decide +kernel)

private theorem pole_1282_288 :
    P1_7_1.groupedPoleMoment 1282 288 ≤ 76657247691 :=
  _root_.PoleAffine6970.certified 1282 288 76657247691 (by decide) (by decide +kernel)

private theorem pole_1324_297 :
    P1_7_1.groupedPoleMoment 1324 297 ≤ 87090668127 :=
  _root_.PoleAffine6970.certified 1324 297 87090668127 (by decide) (by decide +kernel)

private theorem pole_1335_300 :
    P1_7_1.groupedPoleMoment 1335 300 ≤ 90140497767 :=
  _root_.PoleAffine6970.certified 1335 300 90140497767 (by decide) (by decide +kernel)

private theorem pole_1346_304 :
    P1_7_1.groupedPoleMoment 1346 304 ≤ 93507755861 :=
  _root_.PoleAffine6970.certified 1346 304 93507755861 (by decide) (by decide +kernel)

private theorem pole_1751_393 :
    P1_7_1.groupedPoleMoment 1751 393 ≤ 266125640712 :=
  _root_.PoleAffine6970.certified 1751 393 266125640712 (by decide) (by decide +kernel)

theorem bank_916_1270_285 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨916,1270,285,u⟩,23734898130944,73770661510⟩ :=
  pack_R6970Height2308MainRank07_bank_checked 916 1270 285 u 23734898130944 73770661510
    (by decide) (by decide) (by decide) (by decide) pole_1270_285

theorem bank_924_1282_288 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨924,1282,288,u⟩,24393838755840,76657247691⟩ :=
  pack_R6970Height2308MainRank07_bank_checked 924 1282 288 u 24393838755840 76657247691
    (by decide) (by decide) (by decide) (by decide) pole_1282_288

theorem bank_955_1324_297 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨955,1324,297,u⟩,26882670592000,87090668127⟩ :=
  pack_R6970Height2308MainRank07_bank_checked 955 1324 297 u 26882670592000 87090668127
    (by decide) (by decide) (by decide) (by decide) pole_1324_297

theorem bank_963_1335_300 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨963,1335,300,u⟩,27598406549504,90140497767⟩ :=
  pack_R6970Height2308MainRank07_bank_checked 963 1335 300 u 27598406549504 90140497767
    (by decide) (by decide) (by decide) (by decide) pole_1335_300

theorem bank_971_1346_304 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨971,1346,304,u⟩,28397233766400,93507755861⟩ :=
  pack_R6970Height2308MainRank07_bank_checked 971 1346 304 u 28397233766400 93507755861
    (by decide) (by decide) (by decide) (by decide) pole_1346_304

theorem bank_1262_1751_393 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨1262,1751,393,u⟩,62024394735616,266125640712⟩ :=
  pack_R6970Height2308MainRank07_bank_checked 1262 1751 393 u 62024394735616 266125640712
    (by decide) (by decide) (by decide) (by decide) pole_1751_393

theorem bank_174_242_53 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨174,242,53,u⟩,163628974080,98129954⟩ :=
  pack_R6970Height2308MainRank07_bank_checked 174 242 53 u 163628974080 98129954
    (by decide) (by decide) (by decide) (by decide) pole_242_53

theorem bank_175_242_54 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨175,242,54,u⟩,168055275520,99540078⟩ :=
  pack_R6970Height2308MainRank07_bank_checked 175 242 54 u 168055275520 99540078
    (by decide) (by decide) (by decide) (by decide) pole_242_54

theorem bank_190_264_59 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨190,264,59,u⟩,215642275840,140746391⟩ :=
  pack_R6970Height2308MainRank07_bank_checked 190 264 59 u 215642275840 140746391
    (by decide) (by decide) (by decide) (by decide) pole_264_59

end Research6970.Height2308.MainFreeRank
end Pack_R6970Height2308MainRank07

section Pack_R6970Height2308MainRank08

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Research6970.Height2308.MainFreeRank

private theorem pack_R6970Height2308MainRank08_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.MainFreeRank.pack_R6970Height2308MainRank00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_269_60 :
    P1_7_1.groupedPoleMoment 269 60 ≤ 151401819 :=
  _root_.PoleAffine6970.certified 269 60 151401819 (by decide) (by decide +kernel)

private theorem pole_284_63 :
    P1_7_1.groupedPoleMoment 284 63 ≤ 187015104 :=
  _root_.PoleAffine6970.certified 284 63 187015104 (by decide) (by decide +kernel)

private theorem pole_285_64 :
    P1_7_1.groupedPoleMoment 285 64 ≤ 191426557 :=
  _root_.PoleAffine6970.certified 285 64 191426557 (by decide) (by decide +kernel)

private theorem pole_299_67 :
    P1_7_1.groupedPoleMoment 299 67 ≤ 231211938 :=
  _root_.PoleAffine6970.certified 299 67 231211938 (by decide) (by decide +kernel)

private theorem pole_309_69 :
    P1_7_1.groupedPoleMoment 309 69 ≤ 262793893 :=
  _root_.PoleAffine6970.certified 309 69 262793893 (by decide) (by decide +kernel)

private theorem pole_313_70 :
    P1_7_1.groupedPoleMoment 313 70 ≤ 276897427 :=
  _root_.PoleAffine6970.certified 313 70 276897427 (by decide) (by decide +kernel)

private theorem pole_316_71 :
    P1_7_1.groupedPoleMoment 316 71 ≤ 288620195 :=
  _root_.PoleAffine6970.certified 316 71 288620195 (by decide) (by decide +kernel)

private theorem pole_329_74 :
    P1_7_1.groupedPoleMoment 329 74 ≤ 339056834 :=
  _root_.PoleAffine6970.certified 329 74 339056834 (by decide) (by decide +kernel)

private theorem pole_333_74 :
    P1_7_1.groupedPoleMoment 333 74 ≤ 352462234 :=
  _root_.PoleAffine6970.certified 333 74 352462234 (by decide) (by decide +kernel)

private theorem pole_351_78 :
    P1_7_1.groupedPoleMoment 351 78 ≤ 434522864 :=
  _root_.PoleAffine6970.certified 351 78 434522864 (by decide) (by decide +kernel)

theorem bank_194_269_60 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨194,269,60,u⟩,228748165120,151401819⟩ :=
  pack_R6970Height2308MainRank08_bank_checked 194 269 60 u 228748165120 151401819
    (by decide) (by decide) (by decide) (by decide) pole_269_60

theorem bank_205_284_63 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨205,284,63,u⟩,268284461056,187015104⟩ :=
  pack_R6970Height2308MainRank08_bank_checked 205 284 63 u 268284461056 187015104
    (by decide) (by decide) (by decide) (by decide) pole_284_63

theorem bank_206_285_64 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨206,285,64,u⟩,274418892800,191426557⟩ :=
  pack_R6970Height2308MainRank08_bank_checked 206 285 64 u 274418892800 191426557
    (by decide) (by decide) (by decide) (by decide) pole_285_64

theorem bank_216_299_67 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨216,299,67,u⟩,315650211840,231211938⟩ :=
  pack_R6970Height2308MainRank08_bank_checked 216 299 67 u 315650211840 231211938
    (by decide) (by decide) (by decide) (by decide) pole_299_67

theorem bank_223_309_69 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨223,309,69,u⟩,346467860480,262793893⟩ :=
  pack_R6970Height2308MainRank08_bank_checked 223 309 69 u 346467860480 262793893
    (by decide) (by decide) (by decide) (by decide) pole_309_69

theorem bank_226_313_70 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨226,313,70,u⟩,360816574464,276897427⟩ :=
  pack_R6970Height2308MainRank08_bank_checked 226 313 70 u 360816574464 276897427
    (by decide) (by decide) (by decide) (by decide) pole_313_70

theorem bank_228_316_71 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨228,316,71,u⟩,371903692800,288620195⟩ :=
  pack_R6970Height2308MainRank08_bank_checked 228 316 71 u 371903692800 288620195
    (by decide) (by decide) (by decide) (by decide) pole_316_71

theorem bank_237_329_74 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨237,329,74,u⟩,418217984000,339056834⟩ :=
  pack_R6970Height2308MainRank08_bank_checked 237 329 74 u 418217984000 339056834
    (by decide) (by decide) (by decide) (by decide) pole_329_74

theorem bank_240_333_74 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨240,333,74,u⟩,430132428800,352462234⟩ :=
  pack_R6970Height2308MainRank08_bank_checked 240 333 74 u 430132428800 352462234
    (by decide) (by decide) (by decide) (by decide) pole_333_74

theorem bank_253_351_78 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨253,351,78,u⟩,503341383680,434522864⟩ :=
  pack_R6970Height2308MainRank08_bank_checked 253 351 78 u 503341383680 434522864
    (by decide) (by decide) (by decide) (by decide) pole_351_78

end Research6970.Height2308.MainFreeRank
end Pack_R6970Height2308MainRank08

section Pack_R6970Height2308MainRank09

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Research6970.Height2308.MainFreeRank

private theorem pack_R6970Height2308MainRank09_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.MainFreeRank.pack_R6970Height2308MainRank00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_356_79 :
    P1_7_1.groupedPoleMoment 356 79 ≤ 459168566 :=
  _root_.PoleAffine6970.certified 356 79 459168566 (by decide) (by decide +kernel)

private theorem pole_356_80 :
    P1_7_1.groupedPoleMoment 356 80 ≤ 463622231 :=
  _root_.PoleAffine6970.certified 356 80 463622231 (by decide) (by decide +kernel)

private theorem pole_361_82 :
    P1_7_1.groupedPoleMoment 361 82 ≤ 494119366 :=
  _root_.PoleAffine6970.certified 361 82 494119366 (by decide) (by decide +kernel)

private theorem pole_364_82 :
    P1_7_1.groupedPoleMoment 364 82 ≤ 507425511 :=
  _root_.PoleAffine6970.certified 364 82 507425511 (by decide) (by decide +kernel)

private theorem pole_370_83 :
    P1_7_1.groupedPoleMoment 370 83 ≤ 539766907 :=
  _root_.PoleAffine6970.certified 370 83 539766907 (by decide) (by decide +kernel)

private theorem pole_374_84 :
    P1_7_1.groupedPoleMoment 374 84 ≤ 563884763 :=
  _root_.PoleAffine6970.certified 374 84 563884763 (by decide) (by decide +kernel)

private theorem pole_375_83 :
    P1_7_1.groupedPoleMoment 375 83 ≤ 563531627 :=
  _root_.PoleAffine6970.certified 375 83 563531627 (by decide) (by decide +kernel)

private theorem pole_379_84 :
    P1_7_1.groupedPoleMoment 379 84 ≤ 588443813 :=
  _root_.PoleAffine6970.certified 379 84 588443813 (by decide) (by decide +kernel)

theorem bank_257_356_79 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨257,356,79,u⟩,526280294400,459168566⟩ :=
  pack_R6970Height2308MainRank09_bank_checked 257 356 79 u 526280294400 459168566
    (by decide) (by decide) (by decide) (by decide) pole_356_79

theorem bank_257_356_80 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨257,356,80,u⟩,531259195392,463622231⟩ :=
  pack_R6970Height2308MainRank09_bank_checked 257 356 80 u 531259195392 463622231
    (by decide) (by decide) (by decide) (by decide) pole_356_80

theorem bank_261_361_82 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨261,361,82,u⟩,560158474240,494119366⟩ :=
  pack_R6970Height2308MainRank09_bank_checked 261 361 82 u 560158474240 494119366
    (by decide) (by decide) (by decide) (by decide) pole_361_82

theorem bank_263_364_82 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨263,364,82,u⟩,569797246976,507425511⟩ :=
  pack_R6970Height2308MainRank09_bank_checked 263 364 82 u 569797246976 507425511
    (by decide) (by decide) (by decide) (by decide) pole_364_82

theorem bank_267_370_83 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨267,370,83,u⟩,594711412736,539766907⟩ :=
  pack_R6970Height2308MainRank09_bank_checked 267 370 83 u 594711412736 539766907
    (by decide) (by decide) (by decide) (by decide) pole_370_83

theorem bank_270_375_83 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨270,375,83,u⟩,609740128256,563531627⟩ :=
  pack_R6970Height2308MainRank09_bank_checked 270 375 83 u 609740128256 563531627
    (by decide) (by decide) (by decide) (by decide) pole_375_83

theorem bank_270_374_84 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨270,374,84,u⟩,615234928640,563884763⟩ :=
  pack_R6970Height2308MainRank09_bank_checked 270 374 84 u 615234928640 563884763
    (by decide) (by decide) (by decide) (by decide) pole_374_84

theorem bank_273_379_84 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨273,379,84,u⟩,630609674240,588443813⟩ :=
  pack_R6970Height2308MainRank09_bank_checked 273 379 84 u 630609674240 588443813
    (by decide) (by decide) (by decide) (by decide) pole_379_84

end Research6970.Height2308.MainFreeRank
end Pack_R6970Height2308MainRank09

section Pack_R6970Height2308MainRank10

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Research6970.Height2308.MainFreeRank

private theorem pack_R6970Height2308MainRank10_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.MainFreeRank.pack_R6970Height2308MainRank00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_378_85 :
    P1_7_1.groupedPoleMoment 378 85 ≤ 588801451 :=
  _root_.PoleAffine6970.certified 378 85 588801451 (by decide) (by decide +kernel)

private theorem pole_385_86 :
    P1_7_1.groupedPoleMoment 385 86 ≤ 630165165 :=
  _root_.PoleAffine6970.certified 385 86 630165165 (by decide) (by decide +kernel)

private theorem pole_393_87 :
    P1_7_1.groupedPoleMoment 393 87 ≤ 679182041 :=
  _root_.PoleAffine6970.certified 393 87 679182041 (by decide) (by decide +kernel)

private theorem pole_396_89 :
    P1_7_1.groupedPoleMoment 396 89 ≤ 708231392 :=
  _root_.PoleAffine6970.certified 396 89 708231392 (by decide) (by decide +kernel)

private theorem pole_399_90 :
    P1_7_1.groupedPoleMoment 399 90 ≤ 731859035 :=
  _root_.PoleAffine6970.certified 399 90 731859035 (by decide) (by decide +kernel)

private theorem pole_400_89 :
    P1_7_1.groupedPoleMoment 400 89 ≤ 731459642 :=
  _root_.PoleAffine6970.certified 400 89 731459642 (by decide) (by decide +kernel)

private theorem pole_410_92 :
    P1_7_1.groupedPoleMoment 410 92 ≤ 812253080 :=
  _root_.PoleAffine6970.certified 410 92 812253080 (by decide) (by decide +kernel)

private theorem pack_R6970Height2308MainRank10_pole_412_92 :
    P1_7_1.groupedPoleMoment 412 92 ≤ 825046098 :=
  _root_.PoleAffine6970.certified 412 92 825046098 (by decide) (by decide +kernel)

theorem bank_273_378_85 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨273,378,85,u⟩,636225060864,588801451⟩ :=
  pack_R6970Height2308MainRank10_bank_checked 273 378 85 u 636225060864 588801451
    (by decide) (by decide) (by decide) (by decide) pole_378_85

theorem bank_278_385_86 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨278,385,86,u⟩,668383313920,630165165⟩ :=
  pack_R6970Height2308MainRank10_bank_checked 278 385 86 u 668383313920 630165165
    (by decide) (by decide) (by decide) (by decide) pole_385_86

theorem bank_283_393_87 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨283,393,87,u⟩,701587521536,679182041⟩ :=
  pack_R6970Height2308MainRank10_bank_checked 283 393 87 u 701587521536 679182041
    (by decide) (by decide) (by decide) (by decide) pole_393_87

theorem bank_286_396_89 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨286,396,89,u⟩,730654310400,708231392⟩ :=
  pack_R6970Height2308MainRank10_bank_checked 286 396 89 u 730654310400 708231392
    (by decide) (by decide) (by decide) (by decide) pole_396_89

theorem bank_288_400_89 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨288,400,89,u⟩,742120488960,731459642⟩ :=
  pack_R6970Height2308MainRank10_bank_checked 288 400 89 u 742120488960 731459642
    (by decide) (by decide) (by decide) (by decide) pole_400_89

theorem bank_288_399_90 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨288,399,90,u⟩,748358467584,731859035⟩ :=
  pack_R6970Height2308MainRank10_bank_checked 288 399 90 u 748358467584 731859035
    (by decide) (by decide) (by decide) (by decide) pole_399_90

theorem bank_296_410_92 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨296,410,92,u⟩,808826961920,812253080⟩ :=
  pack_R6970Height2308MainRank10_bank_checked 296 410 92 u 808826961920 812253080
    (by decide) (by decide) (by decide) (by decide) pole_410_92

theorem bank_297_412_92 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨297,412,92,u⟩,814946189312,825046098⟩ :=
  pack_R6970Height2308MainRank10_bank_checked 297 412 92 u 814946189312 825046098
    (by decide) (by decide) (by decide) (by decide) pack_R6970Height2308MainRank10_pole_412_92

end Research6970.Height2308.MainFreeRank
end Pack_R6970Height2308MainRank10

section Pack_R6970Height2308MainRank11

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Research6970.Height2308.MainFreeRank

private theorem pack_R6970Height2308MainRank11_bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ :=
  Research6970.Height2308.MainFreeRank.pack_R6970Height2308MainRank00_bank_checked m b j u N P jm mb small rows pole

private theorem pole_417_94 :
    P1_7_1.groupedPoleMoment 417 94 ≤ 871929152 :=
  _root_.PoleAffine6970.certified 417 94 871929152 (by decide) (by decide +kernel)

private theorem pole_420_95 :
    P1_7_1.groupedPoleMoment 420 95 ≤ 899521910 :=
  _root_.PoleAffine6970.certified 420 95 899521910 (by decide) (by decide +kernel)

private theorem pole_432_95 :
    P1_7_1.groupedPoleMoment 432 95 ≤ 984695894 :=
  _root_.PoleAffine6970.certified 432 95 984695894 (by decide) (by decide +kernel)

private theorem pole_436_97 :
    P1_7_1.groupedPoleMoment 436 97 ≤ 1030674998 :=
  _root_.PoleAffine6970.certified 436 97 1030674998 (by decide) (by decide +kernel)

private theorem pole_437_98 :
    P1_7_1.groupedPoleMoment 437 98 ≤ 1046511290 :=
  _root_.PoleAffine6970.certified 437 98 1046511290 (by decide) (by decide +kernel)

private theorem pole_439_99 :
    P1_7_1.groupedPoleMoment 439 99 ≤ 1070296326 :=
  _root_.PoleAffine6970.certified 439 99 1070296326 (by decide) (by decide +kernel)

private theorem pole_444_100 :
    P1_7_1.groupedPoleMoment 444 100 ≤ 1118563842 :=
  _root_.PoleAffine6970.certified 444 100 1118563842 (by decide) (by decide +kernel)

private theorem pole_448_101 :
    P1_7_1.groupedPoleMoment 448 101 ≤ 1160104080 :=
  _root_.PoleAffine6970.certified 448 101 1160104080 (by decide) (by decide +kernel)

theorem bank_301_417_94 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨301,417,94,u⟩,853324595200,871929152⟩ :=
  pack_R6970Height2308MainRank11_bank_checked 301 417 94 u 853324595200 871929152
    (by decide) (by decide) (by decide) (by decide) pole_417_94

theorem bank_303_420_95 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨303,420,95,u⟩,872943714304,899521910⟩ :=
  pack_R6970Height2308MainRank11_bank_checked 303 420 95 u 872943714304 899521910
    (by decide) (by decide) (by decide) (by decide) pole_420_95

theorem bank_311_432_95 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨311,432,95,u⟩,925288628224,984695894⟩ :=
  pack_R6970Height2308MainRank11_bank_checked 311 432 95 u 925288628224 984695894
    (by decide) (by decide) (by decide) (by decide) pole_432_95

theorem bank_314_436_97 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨314,436,97,u⟩,960257851392,1030674998⟩ :=
  pack_R6970Height2308MainRank11_bank_checked 314 436 97 u 960257851392 1030674998
    (by decide) (by decide) (by decide) (by decide) pole_436_97

theorem bank_315_437_98 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨315,437,98,u⟩,974576418816,1046511290⟩ :=
  pack_R6970Height2308MainRank11_bank_checked 315 437 98 u 974576418816 1046511290
    (by decide) (by decide) (by decide) (by decide) pole_437_98

theorem bank_317_439_99 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨317,439,99,u⟩,996016128000,1070296326⟩ :=
  pack_R6970Height2308MainRank11_bank_checked 317 439 99 u 996016128000 1070296326
    (by decide) (by decide) (by decide) (by decide) pole_439_99

theorem bank_320_444_100 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨320,444,100,u⟩,1024907018240,1118563842⟩ :=
  pack_R6970Height2308MainRank11_bank_checked 320 444 100 u 1024907018240 1118563842
    (by decide) (by decide) (by decide) (by decide) pole_444_100

theorem bank_323_448_101 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨323,448,101,u⟩,1054351032320,1160104080⟩ :=
  pack_R6970Height2308MainRank11_bank_checked 323 448 101 u 1054351032320 1160104080
    (by decide) (by decide) (by decide) (by decide) pole_448_101

end Research6970.Height2308.MainFreeRank
end Pack_R6970Height2308MainRank11

end ZMerged_Bundle6970_570ed6352981c4e3

section ZMerged_Bundle6970_4f52f67781c8c087
section Pack_R6970Height2308MainFree00

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Research6970.Height2308.MainFree
open Research6969

abbrev bankfree103_0 : P1_7.Bank := ⟨⟨331,459,103,3392⟩,1130132144128,1273186793⟩
theorem free103_0 : TransitionSources.Free 2372 18 bankfree103_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 18 bankfree103_0) 2372 = 514195333866864 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 18 bankfree103_0) 2373 = 558918472153158 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_331_459_103 3392, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree103_1 : P1_7.Bank := ⟨⟨332,460,103,5602⟩,1137779408896,1282119717⟩
theorem free103_1 : TransitionSources.Free 2372 25 bankfree103_1 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 25 bankfree103_1) 2372 = 1406174248208184 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 25 bankfree103_1) 2373 = 1528638551906778 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_332_460_103 5602, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree104_0 : P1_7.Bank := ⟨⟨333,462,104,3377⟩,1153788805120,1309815439⟩
theorem free104_0 : TransitionSources.Free 2372 18 bankfree104_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 18 bankfree104_0) 2372 = 525307841411292 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 18 bankfree104_0) 2373 = 570613837042683 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_333_462_104 3377, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree105_0 : P1_7.Bank := ⟨⟨343,476,107,3324⟩,1259288395776,1473567056⟩
theorem free105_0 : TransitionSources.Free 2372 18 bankfree105_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 18 bankfree105_0) 2372 = 547362296423950 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 18 bankfree105_0) 2373 = 595125374727450 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_343_476_107 3324, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree106_0 : P1_7.Bank := ⟨⟨345,478,107,3500⟩,1275765719040,1493553518⟩
theorem free106_0 : TransitionSources.Free 2372 19 bankfree106_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 19 bankfree106_0) 2372 = 600589101335418 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 19 bankfree106_0) 2373 = 653968853600922 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_345_478_107 3500, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree108_0 : P1_7.Bank := ⟨⟨349,484,108,3885⟩,1318247464960,1565802843⟩
theorem free108_0 : TransitionSources.Free 2372 21 bankfree108_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 21 bankfree108_0) 2372 = 760252878570035 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 21 bankfree108_0) 2373 = 828216957462837 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_349_484_108 3885, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree108_1 : P1_7.Bank := ⟨⟨350,485,108,8138⟩,1326705278976,1576220082⟩
theorem free108_1 : TransitionSources.Free 2372 30 bankfree108_1 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 30 bankfree108_1) 2372 = 3326911180707798 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 30 bankfree108_1) 2373 = 3626249377854132 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_350_485_108 8138, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree109_0 : P1_7.Bank := ⟨⟨350,485,109,3655⟩,1335921213440,1587445741⟩
theorem free109_0 : TransitionSources.Free 2372 20 bankfree109_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 20 bankfree109_0) 2372 = 685398255470476 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 20 bankfree109_0) 2373 = 746320585363764 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_350_485_109 3655, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree10_0 : P1_7.Bank := ⟨⟨119,165,36,1603⟩,52725547008,21484793⟩
theorem free10_0 : TransitionSources.Free 2372 1 bankfree10_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 1 bankfree10_0) 2372 = 11478263018102 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 1 bankfree10_0) 2373 = 12037489271688 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank10 1603, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree110_0 : P1_7.Bank := ⟨⟨354,491,109,3854⟩,1370293534720,1651411016⟩
theorem free110_0 : TransitionSources.Free 2372 21 bankfree110_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 21 bankfree110_0) 2372 = 773015751343080 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 21 bankfree110_0) 2373 = 842407300621320 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank110 3854, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree111_0 : P1_7.Bank := ⟨⟨357,495,111,3609⟩,1415598571520,1718934918⟩
theorem free111_0 : TransitionSources.Free 2372 20 bankfree111_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 20 bankfree111_0) 2372 = 695262997022240 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 20 bankfree111_0) 2373 = 758118912169080 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank111 3609, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree112_0 : P1_7.Bank := ⟨⟨365,506,113,3572⟩,1507599056896,1870272531⟩
theorem free112_0 : TransitionSources.Free 2372 20 bankfree112_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 20 bankfree112_0) 2372 = 712550492809875 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 20 bankfree112_0) 2373 = 777900158973999 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank112 3572, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree113_0 : P1_7.Bank := ⟨⟨366,508,114,3741⟩,1526923264000,1907029968⟩
theorem free113_0 : TransitionSources.Free 2372 21 bankfree113_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 21 bankfree113_0) 2372 = 804838057233111 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 21 bankfree113_0) 2373 = 877669836414824 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_366_508_114 3741, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree114_0 : P1_7.Bank := ⟨⟨367,509,114,3737⟩,1536268697600,1919120263⟩
theorem free114_0 : TransitionSources.Free 2372 21 bankfree114_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 21 bankfree114_0) 2372 = 796181772190854 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 21 bankfree114_0) 2373 = 869127626626896 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank114 3737, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree115_0 : P1_7.Bank := ⟨⟨369,512,115,3544⟩,1565288038400,1968907529⟩
theorem free115_0 : TransitionSources.Free 2372 20 bankfree115_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 20 bankfree115_0) 2372 = 735427958671730 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 20 bankfree115_0) 2373 = 802341593785500 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_369_512_115 3544, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree116_0 : P1_7.Bank := ⟨⟨378,524,118,3505⟩,1684225392640,2163592004⟩
theorem free116_0 : TransitionSources.Free 2372 20 bankfree116_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 20 bankfree116_0) 2372 = 753128226006023 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 20 bankfree116_0) 2373 = 823266484870116 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank116 3505, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree116_1 : P1_7.Bank := ⟨⟨379,526,118,3669⟩,1694207836160,2190246695⟩
theorem free116_1 : TransitionSources.Free 2372 21 bankfree116_1 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 21 bankfree116_1) 2372 = 836472369636680 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 21 bankfree116_1) 2373 = 913899878972640 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_379_526_118 3669, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree118_0 : P1_7.Bank := ⟨⟨380,527,118,3667⟩,1704221474816,2203657519⟩
theorem free118_0 : TransitionSources.Free 2372 21 bankfree118_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 21 bankfree118_0) 2372 = 833098145672884 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 21 bankfree118_0) 2373 = 910722525321546 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank118 3667, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree119_0 : P1_7.Bank := ⟨⟨383,531,120,40774⟩,1756494823424,2287289170⟩
theorem free119_0 : TransitionSources.Free 2372 41 bankfree119_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 41 bankfree119_0) 2372 = 105538644700615000 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 41 bankfree119_0) 2373 = 115427392287162900 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_383_531_120 40774, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree11_0 : P1_7.Bank := ⟨⟨119,165,37,1580⟩,53801910272,21934618⟩
theorem free11_0 : TransitionSources.Free 2372 1 bankfree11_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 1 bankfree11_0) 2372 = 11471678464248 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 1 bankfree11_0) 2373 = 12028562138376 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank11 1580, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree120_0 : P1_7.Bank := ⟨⟨385,534,120,35956⟩,1777080729600,2329089104⟩
theorem free120_0 : TransitionSources.Free 2372 41 bankfree120_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 41 bankfree120_0) 2372 = 82650438032615228 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 41 bankfree120_0) 2373 = 90423749658673617 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_385_534_120 35956, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree121_0 : P1_7.Bank := ⟨⟨387,537,121,32001⟩,1809037393920,2386617493⟩
theorem free121_0 : TransitionSources.Free 2372 41 bankfree121_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 41 bankfree121_0) 2372 = 66777247740831480 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 41 bankfree121_0) 2373 = 73051670193742856 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_387_537_121 32001, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree122_0 : P1_7.Bank := ⟨⟨387,536,123,24164⟩,1831412432896,2402469105⟩
theorem free122_0 : TransitionSources.Free 2372 40 bankfree122_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 40 bankfree122_0) 2372 = 38903258883834270 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 40 bankfree122_0) 2373 = 42529966183347120 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_387_536_123 24164, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree123_0 : P1_7.Bank := ⟨⟨385,534,120,3640⟩,1777080729600,2329089104⟩
theorem free123_0 : TransitionSources.Free 2372 21 bankfree123_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 21 bankfree123_0) 2372 = 848564633285204 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 21 bankfree123_0) 2373 = 928288760864091 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_385_534_120 3640, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree124_0 : P1_7.Bank := ⟨⟨389,539,123,22070⟩,1852671262720,2445981139⟩
theorem free124_0 : TransitionSources.Free 2372 40 bankfree124_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 40 bankfree124_0) 2372 = 32536155458032632 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 40 bankfree124_0) 2373 = 35591957652109950 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_389_539_123 22070, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree125_0 : P1_7.Bank := ⟨⟨390,540,122,28891⟩,1851971338240,2445193095⟩
theorem free125_0 : TransitionSources.Free 2372 41 bankfree125_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 41 bankfree125_0) 2372 = 54784250685885666 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 41 bankfree125_0) 2373 = 59995006076889288 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_390_540_122 28891, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree126_0 : P1_7.Bank := ⟨⟨392,543,122,26529⟩,1873284431872,2489131032⟩
theorem free126_0 : TransitionSources.Free 2372 41 bankfree126_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 41 bankfree126_0) 2372 = 46509580531579970 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 41 bankfree126_0) 2373 = 50949988082540085 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_392_543_122 26529, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree127_0 : P1_7.Bank := ⟨⟨391,542,122,3616⟩,1862611763200,2474425808⟩
theorem free127_0 : TransitionSources.Free 2372 21 bankfree127_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 21 bankfree127_0) 2372 = 866155546734848 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 21 bankfree127_0) 2373 = 948412810437234 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank127 3616, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree128_0 : P1_7.Bank := ⟨⟨392,544,123,25724⟩,1884803301376,2519689529⟩
private theorem rankfree128_0 : P3_7_1.BankOK bankfree128_0 := by
  have h := P1_7_1_2.six_nodeRows bankfree128_0.shape (by decide) (by decide)
  have eq : 262144 * P1_7_1_2.sixPerNode (392-2*123) 123 = 6*1884803301376 := by decide +kernel
  change 6*P1_7_1.nodeRows bankfree128_0.shape = 262144 * P1_7_1_2.sixPerNode (392-2*123) 123 at h
  rw [eq] at h
  refine ⟨?_, (_root_.Research6969.TransitionBanks.rank129 25724).moment⟩
  change P1_7_1.nodeRows bankfree128_0.shape = 1884803301376
  omega
theorem free128_0 : TransitionSources.Free 2372 41 bankfree128_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 41 bankfree128_0) 2372 = 44776819639530300 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 41 bankfree128_0) 2373 = 49000315000363650 := by decide +kernel
  refine ⟨rankfree128_0, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree129_0 : P1_7.Bank := ⟨⟨394,546,123,24348⟩,1906387189760,2549591695⟩
theorem free129_0 : TransitionSources.Free 2372 41 bankfree129_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 41 bankfree129_0) 2372 = 39919633272471680 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 41 bankfree129_0) 2373 = 43729458017229270 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_394_546_123 24348, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree12_0 : P1_7.Bank := ⟨⟨120,166,37,1569⟩,54812999680,22362213⟩
theorem free12_0 : TransitionSources.Free 2372 1 bankfree12_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 1 bankfree12_0) 2372 = 11380275759020 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 1 bankfree12_0) 2373 = 11935303622260 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank12 1569, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree130_0 : P1_7.Bank := ⟨⟨396,549,124,22602⟩,1939865600000,2611134733⟩
theorem free130_0 : TransitionSources.Free 2372 41 bankfree130_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 41 bankfree130_0) 2372 = 35068767191924494 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 41 bankfree130_0) 2373 = 38412741972084746 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_396_549_124 22602, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.MainFree
end Pack_R6970Height2308MainFree00

section Pack_R6970Height2308MainFree01

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Research6970.Height2308.MainFree
open Research6969

abbrev bankfree131_0 : P1_7.Bank := ⟨⟨398,552,124,21251⟩,1961852928000,2657282358⟩
theorem free131_0 : TransitionSources.Free 2372 41 bankfree131_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 41 bankfree131_0) 2372 = 31216190626378296 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 41 bankfree131_0) 2373 = 34203499838217864 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_398_552_124 21251, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree136_0 : P1_7.Bank := ⟨⟨410,568,127,13791⟩,2134649077760,2967080184⟩
theorem free136_0 : TransitionSources.Free 2372 40 bankfree136_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 40 bankfree136_0) 2372 = 13917438910842880 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 40 bankfree136_0) 2373 = 15278188543680000 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_410_568_127 13791, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree137_0 : P1_7.Bank := ⟨⟨409,567,128,3564⟩,2135573135360,2968208542⟩
theorem free137_0 : TransitionSources.Free 2372 21 bankfree137_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 21 bankfree137_0) 2372 = 951545740770420 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 21 bankfree137_0) 2373 = 1042842525594180 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_409_567_128 3564, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree138_0 : P1_7.Bank := ⟨⟨417,578,130,3839⟩,2256297787392,3195302144⟩
theorem free138_0 : TransitionSources.Free 2372 23 bankfree138_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 23 bankfree138_0) 2372 = 1143383198135040 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 23 bankfree138_0) 2373 = 1254957393250560 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_417_578_130 3839, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree139_0 : P1_7.Bank := ⟨⟨456,632,142,4894⟩,2945134100480,4558241801⟩
theorem free139_0 : TransitionSources.Free 2372 30 bankfree139_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 30 bankfree139_0) 2372 = 2293167152322200 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 30 bankfree139_0) 2373 = 2527803086395290 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_456_632_142 4894, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree13_0 : P1_7.Bank := ⟨⟨121,168,37,1554⟩,55834050560,23234370⟩
theorem free13_0 : TransitionSources.Free 2372 1 bankfree13_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 1 bankfree13_0) 2372 = 11423739213730 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 1 bankfree13_0) 2373 = 11980055752490 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank13 1554, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree140_0 : P1_7.Bank := ⟨⟨455,631,142,4025⟩,2930701762560,4535089958⟩
theorem free140_0 : TransitionSources.Free 2372 25 bankfree140_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 25 bankfree140_0) 2372 = 1560386702334801 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 25 bankfree140_0) 2373 = 1718627567290722 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank140 4025, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree144_0 : P1_7.Bank := ⟨⟨479,664,150,4732⟩,3426368880640,5573688426⟩
theorem free144_0 : TransitionSources.Free 2372 30 bankfree144_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 30 bankfree144_0) 2372 = 2448574822042623 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 30 bankfree144_0) 2373 = 2703111814846062 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_479_664_150 4732, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree145_0 : P1_7.Bank := ⟨⟨484,671,150,7957⟩,3506921799680,5764871187⟩
theorem free145_0 : TransitionSources.Free 2372 41 bankfree145_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 41 bankfree145_0) 2372 = 6936675208063122 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 41 bankfree145_0) 2373 = 7671140788597377 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_484_671_150 7957, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree147_0 : P1_7.Bank := ⟨⟨535,742,167,6423⟩,4757735342080,8655196727⟩
theorem free147_0 : TransitionSources.Free 2372 40 bankfree147_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 40 bankfree147_0) 2372 = 5869382236196688 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 40 bankfree147_0) 2373 = 6514938763324992 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_535_742_167 6423, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree148_0 : P1_7.Bank := ⟨⟨536,743,167,6691⟩,4777663528960,8692774911⟩
theorem free148_0 : TransitionSources.Free 2372 41 bankfree148_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 41 bankfree148_0) 2372 = 6351318089657688 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 41 bankfree148_0) 2373 = 7053710591372256 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_536_743_167 6691, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree149_0 : P1_7.Bank := ⟨⟨544,754,170,6313⟩,5005415546880,9239757637⟩
theorem free149_0 : TransitionSources.Free 2372 40 bankfree149_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 40 bankfree149_0) 2372 = 5899722648304408 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 40 bankfree149_0) 2373 = 6554348148466272 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_544_754_170 6313, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree14_0 : P1_7.Bank := ⟨⟨124,172,38,1832⟩,60131901440,25559185⟩
theorem free14_0 : TransitionSources.Free 2372 2 bankfree14_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 2 bankfree14_0) 2372 = 16559309280813 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 2 bankfree14_0) 2373 = 17385173063622 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank14 1832, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree150_0 : P1_7.Bank := ⟨⟨546,757,170,6551⟩,5046700867584,9358541761⟩
theorem free150_0 : TransitionSources.Free 2372 41 bankfree150_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 41 bankfree150_0) 2372 = 6377172596013492 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 41 bankfree150_0) 2373 = 7087585318727004 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_546_757_170 6551, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree151_0 : P1_7.Bank := ⟨⟨554,768,173,6206⟩,5282866135040,9936429387⟩
theorem free151_0 : TransitionSources.Free 2372 40 bankfree151_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 40 bankfree151_0) 2372 = 5953055717685144 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 40 bankfree151_0) 2373 = 6619982796753966 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_554_768_173 6206, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree152_0 : P1_7.Bank := ⟨⟨557,772,174,6411⟩,5370380288000,10148954503⟩
theorem free152_0 : TransitionSources.Free 2372 41 bankfree152_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 41 bankfree152_0) 2372 = 6412850825948266 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 41 bankfree152_0) 2373 = 7135822051939644 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_557_772_174 6411, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree153_0 : P1_7.Bank := ⟨⟨558,773,175,6399⟩,5415301545984,10236498384⟩
theorem free153_0 : TransitionSources.Free 2372 41 bankfree153_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 41 bankfree153_0) 2372 = 6474552143027200 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 41 bankfree153_0) 2373 = 7200742950937600 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_558_773_175 6399, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree158_0 : P1_7.Bank := ⟨⟨565,783,179,50591⟩,5664087736320,10856426485⟩
theorem free158_0 : TransitionSources.Free 2372 65 bankfree158_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 65 bankfree158_0) 2372 = 424187147953104000 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 65 bankfree158_0) 2373 = 471773952717462720 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_565_783_179 50591, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree159_0 : P1_7.Bank := ⟨⟨565,784,176,6109⟩,5592514822144,10759819420⟩
theorem free159_0 : TransitionSources.Free 2372 40 bankfree159_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 40 bankfree159_0) 2372 = 6063256423867825 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 40 bankfree159_0) 2373 = 6747393263909025 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_565_784_176 6109, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree160_0 : P1_7.Bank := ⟨⟨569,789,178,43140⟩,5730096906240,11078415799⟩
theorem free160_0 : TransitionSources.Free 2372 65 bankfree160_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 65 bankfree160_0) 2372 = 307048644965495972 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 65 bankfree160_0) 2373 = 341952348787748160 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_569_789_178 43140, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree161_0 : P1_7.Bank := ⟨⟨570,790,178,6280⟩,5752667242496,11123653753⟩
theorem free161_0 : TransitionSources.Free 2372 41 bankfree161_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 41 bankfree161_0) 2372 = 6539263643192698 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 41 bankfree161_0) 2373 = 7281077467928682 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_570_790_178 6280, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree162_0 : P1_7.Bank := ⟨⟨571,792,179,40439⟩,5799700070400,11263133155⟩
theorem free162_0 : TransitionSources.Free 2372 65 bankfree162_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 65 bankfree162_0) 2372 = 273737549458451400 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 65 bankfree162_0) 2373 = 304805275710780600 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_571_792_179 40439, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree164_0 : P1_7.Bank := ⟨⟨583,808,182,6170⟩,6152678014976,12166928347⟩
theorem free164_0 : TransitionSources.Free 2372 41 bankfree164_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 41 bankfree164_0) 2372 = 6639800161870986 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 41 bankfree164_0) 2373 = 7404342247575306 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_583_808_182 6170, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree165_0 : P1_7.Bank := ⟨⟨583,808,183,6163⟩,6178115420160,12218519581⟩
theorem free165_0 : TransitionSources.Free 2372 41 bankfree165_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 41 bankfree165_0) 2372 = 6689138870792104 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 41 bankfree165_0) 2373 = 7456059755521536 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_583_808_183 6163, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree166_0 : P1_7.Bank := ⟨⟨593,822,186,6091⟩,6496988692480,13076073849⟩
theorem free166_0 : TransitionSources.Free 2372 41 bankfree166_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 41 bankfree166_0) 2372 = 6823224897902112 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 41 bankfree166_0) 2373 = 7610188775238684 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_593_822_186 6091, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree167_0 : P1_7.Bank := ⟨⟨596,827,186,24512⟩,6570814210048,13333726189⟩
theorem free167_0 : TransitionSources.Free 2372 65 bankfree167_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 65 bankfree167_0) 2372 = 111358975989797172 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 65 bankfree167_0) 2373 = 124251145343533089 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_596_827_186 24512, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree168_0 : P1_7.Bank := ⟨⟨580,804,183,4510⟩,6107138359296,12024934101⟩
theorem free168_0 : TransitionSources.Free 2372 30 bankfree168_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 30 bankfree168_0) 2372 = 3578216089035432 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 30 bankfree168_0) 2373 = 3985140284178066 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_580_804_183 4510, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree169_0 : P1_7.Bank := ⟨⟨626,869,191,348328⟩,7482311180288,15961181802⟩
theorem free169_0 : TransitionSources.Free 2372 76 bankfree169_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree169_0) 2372 = 25045163728505967888 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree169_0) 2373 = 27995465442204548892 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_626_869_191 348328, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree16_0 : P1_7.Bank := ⟨⟨126,175,39,1779⟩,63517491200,27547813⟩
theorem free16_0 : TransitionSources.Free 2372 2 bankfree16_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 2 bankfree16_0) 2372 = 16479956446440 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 2 bankfree16_0) 2373 = 17302950329360 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank16 1779, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree170_0 : P1_7.Bank := ⟨⟨630,874,192,198775⟩,7619678044160,16324293630⟩
theorem free170_0 : TransitionSources.Free 2372 76 bankfree170_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree170_0) 2372 = 8241495394822422636 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree170_0) 2373 = 9218185444038572016 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_630_874_192 198775, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree171_0 : P1_7.Bank := ⟨⟨628,873,189,169132⟩,7476010024960,16066866815⟩
theorem free171_0 : TransitionSources.Free 2372 75 bankfree171_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 75 bankfree171_0) 2372 = 6059206393438544915 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 75 bankfree171_0) 2373 = 6756685329744992985 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_628_873_189 169132, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree172_0 : P1_7.Bank := ⟨⟨629,872,199,87314⟩,7800514150400,16659415961⟩
theorem free172_0 : TransitionSources.Free 2372 75 bankfree172_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 75 bankfree172_0) 2372 = 1647337954253819040 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 75 bankfree172_0) 2373 = 1841155277564093610 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_629_872_199 87314, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.MainFree
end Pack_R6970Height2308MainFree01

section Pack_R6970Height2308MainFree02

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Research6970.Height2308.MainFree
open Research6969

abbrev bankfree173_0 : P1_7.Bank := ⟨⟨631,876,193,154746⟩,7676856107008,16511045844⟩
theorem free173_0 : TransitionSources.Free 2372 76 bankfree173_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree173_0) 2372 = 5047370833749350270 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree173_0) 2373 = 5644605309335825582 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_631_876_193 154746, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree174_0 : P1_7.Bank := ⟨⟨634,880,193,134824⟩,7758708736000,16754705382⟩
theorem free174_0 : TransitionSources.Free 2372 76 bankfree174_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree174_0) 2372 = 3869083666751541450 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree174_0) 2373 = 4326927220407288150 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_634_880_193 134824, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree175_0 : P1_7.Bank := ⟨⟨635,882,194,113640⟩,7816601927680,16945191716⟩
private theorem rankfree175_0 : P3_7_1.BankOK bankfree175_0 := by
  have h := P1_7_1_2.six_nodeRows bankfree175_0.shape (by decide) (by decide)
  have eq : 262144 * P1_7_1_2.sixPerNode (635-2*194) 194 = 6*7816601927680 := by decide +kernel
  change 6*P1_7_1.nodeRows bankfree175_0.shape = 262144 * P1_7_1_2.sixPerNode (635-2*194) 194 at h
  rw [eq] at h
  refine ⟨?_, (_root_.Research6969.TransitionBanks.rank176 113640).moment⟩
  change P1_7_1.nodeRows bankfree175_0.shape = 7816601927680
  omega
theorem free175_0 : TransitionSources.Free 2372 76 bankfree175_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree175_0) 2372 = 2778069217009530246 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree175_0) 2373 = 3106244793964070814 := by decide +kernel
  refine ⟨rankfree175_0, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree176_0 : P1_7.Bank := ⟨⟨638,886,195,93980⟩,7930203602944,17262193306⟩
theorem free176_0 : TransitionSources.Free 2372 76 bankfree176_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree176_0) 2372 = 1919236299640222176 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree176_0) 2373 = 2146784906777069916 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_638_886_195 93980, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree177_0 : P1_7.Bank := ⟨⟨640,889,195,88516⟩,7985899765760,17450849480⟩
theorem free177_0 : TransitionSources.Free 2372 76 bankfree177_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree177_0) 2372 = 1719614303514059810 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree177_0) 2373 = 1922957490435391410 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_640_889_195 88516, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree178_0 : P1_7.Bank := ⟨⟨643,892,196,77735⟩,8101138268160,17710998789⟩
theorem free178_0 : TransitionSources.Free 2372 76 bankfree178_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree178_0) 2372 = 1326147354449805492 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree178_0) 2373 = 1484742110187241620 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_643_892_196 77735, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree179_0 : P1_7.Bank := ⟨⟨645,895,196,74199⟩,8157583376384,17903245967⟩
theorem free179_0 : TransitionSources.Free 2372 76 bankfree179_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree179_0) 2372 = 1220656572397526600 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree179_0) 2373 = 1366210578368641600 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_645_895_196 74199, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree17_0 : P1_7.Bank := ⟨⟨127,176,39,1762⟩,64644710400,28054113⟩
theorem free17_0 : TransitionSources.Free 2372 2 bankfree17_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 2 bankfree17_0) 2372 = 16217904501744 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 2 bankfree17_0) 2373 = 17033243508666 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank17 1762, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree180_0 : P1_7.Bank := ⟨⟨648,900,198,61157⟩,8306235801600,18370859424⟩
private theorem rankfree180_0 : P3_7_1.BankOK bankfree180_0 := by
  have h := P1_7_1_2.six_nodeRows bankfree180_0.shape (by decide) (by decide)
  have eq : 262144 * P1_7_1_2.sixPerNode (648-2*198) 198 = 6*8306235801600 := by decide +kernel
  change 6*P1_7_1.nodeRows bankfree180_0.shape = 262144 * P1_7_1_2.sixPerNode (648-2*198) 198 at h
  rw [eq] at h
  refine ⟨?_, (_root_.Research6969.TransitionBanks.rank182 61157).moment⟩
  change P1_7_1.nodeRows bankfree180_0.shape = 8306235801600
  omega
theorem free180_0 : TransitionSources.Free 2372 76 bankfree180_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree180_0) 2372 = 846075841302509697 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree180_0) 2373 = 946935529358107968 := by decide +kernel
  refine ⟨rankfree180_0, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree181_0 : P1_7.Bank := ⟨⟨649,901,198,60325⟩,8334927462400,18436579771⟩
theorem free181_0 : TransitionSources.Free 2372 76 bankfree181_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree181_0) 2372 = 822940839956242714 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree181_0) 2373 = 921308141974152828 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_649_901_198 60325, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree182_0 : P1_7.Bank := ⟨⟨651,904,199,55400⟩,8424521728000,18707612761⟩
theorem free182_0 : TransitionSources.Free 2372 76 bankfree182_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree182_0) 2372 = 701194958731799316 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree182_0) 2373 = 785080746638006394 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_651_904_199 55400, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree183_0 : P1_7.Bank := ⟨⟨653,907,199,53670⟩,8482507980800,18907987461⟩
theorem free183_0 : TransitionSources.Free 2372 76 bankfree183_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree183_0) 2372 = 664609058702968936 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree183_0) 2373 = 743905093125523074 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_653_907_199 53670, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree184_0 : P1_7.Bank := ⟨⟨656,910,200,49798⟩,8602464026624,19184229663⟩
private theorem rankfree184_0 : P3_7_1.BankOK bankfree184_0 := by
  have h := P1_7_1_2.six_nodeRows bankfree184_0.shape (by decide) (by decide)
  have eq : 262144 * P1_7_1_2.sixPerNode (656-2*200) 200 = 6*8602464026624 := by decide +kernel
  change 6*P1_7_1.nodeRows bankfree184_0.shape = 262144 * P1_7_1_2.sixPerNode (656-2*200) 200 at h
  rw [eq] at h
  refine ⟨?_, (_root_.Research6969.TransitionBanks.rank186 49798).moment⟩
  change P1_7_1.nodeRows bankfree184_0.shape = 8602464026624
  omega
theorem free184_0 : TransitionSources.Free 2372 76 bankfree184_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree184_0) 2372 = 572120612742501972 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree184_0) 2373 = 641143242454314798 := by decide +kernel
  refine ⟨rankfree184_0, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree185_0 : P1_7.Bank := ⟨⟨657,912,201,46852⟩,8664449024000,19394973127⟩
theorem free185_0 : TransitionSources.Free 2372 76 bankfree185_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree185_0) 2372 = 511560343919987119 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree185_0) 2373 = 573183303611453193 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_657_912_201 46852, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree186_0 : P1_7.Bank := ⟨⟨658,914,201,46067⟩,8693970370560,19532087394⟩
theorem free186_0 : TransitionSources.Free 2372 76 bankfree186_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree186_0) 2372 = 499543292925272772 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree186_0) 2373 = 559402532389448880 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_658_914_201 46067, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree187_0 : P1_7.Bank := ⟨⟨665,922,207,32063⟩,9102289797120,20550046594⟩
theorem free187_0 : TransitionSources.Free 2372 75 bankfree187_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 75 bankfree187_0) 2372 = 247861625392947456 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 75 bankfree187_0) 2373 = 278137248699492864 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_665_922_207 32063, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree188_0 : P1_7.Bank := ⟨⟨666,924,203,39653⟩,8999288700928,20383503144⟩
private theorem rankfree188_0 : P3_7_1.BankOK bankfree188_0 := by
  have h := P1_7_1_2.six_nodeRows bankfree188_0.shape (by decide) (by decide)
  have eq : 262144 * P1_7_1_2.sixPerNode (666-2*203) 203 = 6*8999288700928 := by decide +kernel
  change 6*P1_7_1.nodeRows bankfree188_0.shape = 262144 * P1_7_1_2.sixPerNode (666-2*203) 203 at h
  rw [eq] at h
  refine ⟨?_, (_root_.Research6969.TransitionBanks.rank189 39653).moment⟩
  change P1_7_1.nodeRows bankfree188_0.shape = 8999288700928
  omega
theorem free188_0 : TransitionSources.Free 2372 76 bankfree188_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree188_0) 2372 = 377273756332199376 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree188_0) 2373 = 423028207399991004 := by decide +kernel
  refine ⟨rankfree188_0, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree189_0 : P1_7.Bank := ⟨⟨669,928,204,37404⟩,9124056924160,20747512695⟩
theorem free189_0 : TransitionSources.Free 2372 76 bankfree189_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree189_0) 2372 = 338999329715925775 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree189_0) 2373 = 380249436402771575 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_669_928_204 37404, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree18_0 : P1_7.Bank := ⟨⟨130,180,40,1705⟩,69377720320,30727249⟩
theorem free18_0 : TransitionSources.Free 2372 2 bankfree18_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 2 bankfree18_0) 2372 = 15958668764536 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 2 bankfree18_0) 2373 = 16772354835594 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank18 1705, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree190_0 : P1_7.Bank := ⟨⟨671,931,204,36748⟩,9185158758400,20963968915⟩
theorem free190_0 : TransitionSources.Free 2372 76 bankfree190_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree190_0) 2372 = 330460596208812760 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree190_0) 2373 = 370556981483268090 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_671_931_204 36748, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree191_0 : P1_7.Bank := ⟨⟨673,934,205,34990⟩,9280779976704,21262440153⟩
theorem free191_0 : TransitionSources.Free 2372 76 bankfree191_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree191_0) 2372 = 302410862502934944 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree191_0) 2373 = 339152357660721858 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_673_934_205 34990, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree198_0 : P1_7.Bank := ⟨⟨782,1084,243,9831⟩,14766753447936,39166240361⟩
theorem free198_0 : TransitionSources.Free 2372 65 bankfree198_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 65 bankfree198_0) 2372 = 35086349378834144 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 65 bankfree198_0) 2373 = 39659358997391088 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_782_1084_243 9831, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree199_0 : P1_7.Bank := ⟨⟨822,1140,256,9304⟩,17174554214400,47955479838⟩
theorem free199_0 : TransitionSources.Free 2372 65 bankfree199_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 65 bankfree199_0) 2372 = 35975357301597720 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 65 bankfree199_0) 2373 = 40733254516671540 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_822_1140_256 9304, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree19_0 : P1_7.Bank := ⟨⟨133,184,41,1659⟩,74336174080,33586892⟩
theorem free19_0 : TransitionSources.Free 2372 2 bankfree19_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 2 bankfree19_0) 2372 = 15901367414190 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 2 bankfree19_0) 2373 = 16721432310870 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank19 1659, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree1_0 : P1_7.Bank := ⟨⟨104,144,32,1559⟩,35837181952,12729182⟩
theorem free1_0 : TransitionSources.Free 2372 0 bankfree1_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 0 bankfree1_0) 2372 = 8498487304320 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 0 bankfree1_0) 2373 = 8871609801600 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank1 1559, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree206_0 : P1_7.Bank := ⟨⟨867,1203,270,8925⟩,20145671503872,59420041004⟩
theorem free206_0 : TransitionSources.Free 2372 65 bankfree206_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 65 bankfree206_0) 2372 = 38029060167654761 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 65 bankfree206_0) 2373 = 43156369213011054 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_867_1203_270 8925, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree208_0 : P1_7.Bank := ⟨⟨891,1236,275,11385⟩,21714760105984,65755659593⟩
theorem free208_0 : TransitionSources.Free 2372 76 bankfree208_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree208_0) 2372 = 65752435060138674 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree208_0) 2373 = 74718013336534650 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_891_1236_275 11385, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree209_0 : P1_7.Bank := ⟨⟨891,1236,277,11315⟩,21834023567360,66125876916⟩
theorem free209_0 : TransitionSources.Free 2372 76 bankfree209_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree209_0) 2372 = 65276177086435770 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree209_0) 2373 = 74188658477587674 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_891_1236_277 11315, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree20_0 : P1_7.Bank := ⟨⟨134,186,41,1974⟩,75585814528,34768135⟩
theorem free20_0 : TransitionSources.Free 2372 3 bankfree20_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 3 bankfree20_0) 2372 = 22863252002800 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 3 bankfree20_0) 2373 = 24046916748750 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank20 1974, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree210_0 : P1_7.Bank := ⟨⟨906,1257,281,11106⟩,22912574947328,70590385272⟩
theorem free210_0 : TransitionSources.Free 2372 76 bankfree210_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree210_0) 2372 = 65435822053271614 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree210_0) 2373 = 74438980078702554 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_906_1257_281 11106, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree211_0 : P1_7.Bank := ⟨⟨916,1270,285,10695⟩,23734898130944,73770661510⟩
theorem free211_0 : TransitionSources.Free 2372 75 bankfree211_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 75 bankfree211_0) 2372 = 62368340549092032 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 75 bankfree211_0) 2373 = 71004963467579232 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_916_1270_285 10695, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree212_0 : P1_7.Bank := ⟨⟨924,1282,288,10838⟩,24393838755840,76657247691⟩
theorem free212_0 : TransitionSources.Free 2372 76 bankfree212_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree212_0) 2372 = 66198744461654004 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree212_0) 2373 = 75326466105325686 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_924_1282_288 10838, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.MainFree
end Pack_R6970Height2308MainFree02

section Pack_R6970Height2308MainFree03

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Research6970.Height2308.MainFree
open Research6969

abbrev bankfree213_0 : P1_7.Bank := ⟨⟨924,1282,288,10838⟩,24393838755840,76657247691⟩
theorem free213_0 : TransitionSources.Free 2372 76 bankfree213_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree213_0) 2372 = 66198744461654004 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree213_0) 2373 = 75326466105325686 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_924_1282_288 10838, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree214_0 : P1_7.Bank := ⟨⟨955,1324,297,10526⟩,26882670592000,87090668127⟩
theorem free214_0 : TransitionSources.Free 2372 76 bankfree214_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree214_0) 2372 = 67352781911287752 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree214_0) 2373 = 76808898097690374 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_955_1324_297 10526, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree215_0 : P1_7.Bank := ⟨⟨963,1335,300,10233⟩,27598406549504,90140497767⟩
theorem free215_0 : TransitionSources.Free 2372 75 bankfree215_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 75 bankfree215_0) 2372 = 64987325162759398 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 75 bankfree215_0) 2373 = 74160346541499792 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_963_1335_300 10233, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree216_0 : P1_7.Bank := ⟨⟨971,1346,304,10359⟩,28397233766400,93507755861⟩
theorem free216_0 : TransitionSources.Free 2372 76 bankfree216_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 76 bankfree216_0) 2372 = 68741171695392560 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 76 bankfree216_0) 2373 = 78418378895414740 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_971_1346_304 10359, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree21_0 : P1_7.Bank := ⟨⟨135,187,41,1967⟩,76846465024,35369225⟩
theorem free21_0 : TransitionSources.Free 2372 3 bankfree21_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 3 bankfree21_0) 2372 = 22729548599904 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 3 bankfree21_0) 2373 = 23916717966960 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank21 1967, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree22_0 : P1_7.Bank := ⟨⟨135,187,42,1940⟩,78229012480,36021740⟩
theorem free22_0 : TransitionSources.Free 2372 3 bankfree22_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 3 bankfree22_0) 2372 = 22616881079145 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 3 bankfree22_0) 2373 = 23797147156062 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank22 1940, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree230_0 : P1_7.Bank := ⟨⟨1262,1751,393,14137⟩,62024394735616,266125640712⟩
theorem free230_0 : TransitionSources.Free 2372 105 bankfree230_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 105 bankfree230_0) 2372 = 255389110457120907 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 105 bankfree230_0) 2373 = 294393082473867825 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_1262_1751_393 14137, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree23_0 : P1_7.Bank := ⟨⟨137,190,42,1901⟩,80832888832,37902732⟩
theorem free23_0 : TransitionSources.Free 2372 3 bankfree23_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 3 bankfree23_0) 2372 = 22109406126684 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 3 bankfree23_0) 2373 = 23275546837758 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank23 1901, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree24_0 : P1_7.Bank := ⟨⟨140,194,43,1842⟩,86317203456,41244492⟩
theorem free24_0 : TransitionSources.Free 2372 3 bankfree24_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 3 bankfree24_0) 2372 = 21733847772264 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 3 bankfree24_0) 2373 = 22895697972904 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank24 1842, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree25_0 : P1_7.Bank := ⟨⟨143,198,44,2135⟩,92044001280,44802338⟩
theorem free25_0 : TransitionSources.Free 2372 4 bankfree25_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 4 bankfree25_0) 2372 = 30652324366728 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 4 bankfree25_0) 2373 = 32306489377452 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank25 2135, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree26_0 : P1_7.Bank := ⟨⟨145,201,44,2108⟩,94934138880,47009993⟩
theorem free26_0 : TransitionSources.Free 2372 4 bankfree26_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 4 bankfree26_0) 2372 = 30421185893247 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 4 bankfree26_0) 2373 = 32079778444998 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank26 2108, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree28_0 : P1_7.Bank := ⟨⟨148,205,46,2011⟩,102693601280,51790020⟩
theorem free28_0 : TransitionSources.Free 2372 4 bankfree28_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 4 bankfree28_0) 2372 = 29610459116886 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 4 bankfree28_0) 2373 = 31239575402202 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank28 2011, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree29_0 : P1_7.Bank := ⟨⟨150,208,46,1981⟩,105810755584,54254747⟩
theorem free29_0 : TransitionSources.Free 2372 4 bankfree29_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 4 bankfree29_0) 2372 = 29210771833931 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 4 bankfree29_0) 2373 = 30833990704296 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank29 1981, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree2_0 : P1_7.Bank := ⟨⟨106,147,32,1529⟩,37385666560,13594640⟩
theorem free2_0 : TransitionSources.Free 2372 0 bankfree2_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 0 bankfree2_0) 2372 = 8384170972770 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 0 bankfree2_0) 2373 = 8756616958740 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank2 1529, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree30_0 : P1_7.Bank := ⟨⟨151,209,47,1959⟩,109114818560,56002200⟩
theorem free30_0 : TransitionSources.Free 2372 4 bankfree30_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 4 bankfree30_0) 2372 = 29473847609920 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 4 bankfree30_0) 2373 = 31107775863360 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank30 1959, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree30_1 : P1_7.Bank := ⟨⟨151,209,47,2323⟩,109114818560,56002200⟩
theorem free30_1 : TransitionSources.Free 2372 5 bankfree30_1 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 5 bankfree30_1) 2372 = 41306677927200 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 5 bankfree30_1) 2373 = 43603610299200 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank30 2323, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree31_0 : P1_7.Bank := ⟨⟨153,212,47,1931⟩,112361209856,58616088⟩
theorem free31_0 : TransitionSources.Free 2372 4 bankfree31_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 4 bankfree31_0) 2372 = 29148241921680 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 4 bankfree31_0) 2373 = 30777226160688 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank31 1931, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree31_1 : P1_7.Bank := ⟨⟨153,212,47,2271⟩,112361209856,58616088⟩
theorem free31_1 : TransitionSources.Free 2372 5 bankfree31_1 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 5 bankfree31_1) 2372 = 40010874521728 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 5 bankfree31_1) 2373 = 42263357896320 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank31 2271, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree32_0 : P1_7.Bank := ⟨⟨155,215,47,2251⟩,115657932800,61311840⟩
theorem free32_0 : TransitionSources.Free 2372 5 bankfree32_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 5 bankfree32_0) 2372 = 40321248217056 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 5 bankfree32_0) 2373 = 42594317064288 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank32 2251, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree33_0 : P1_7.Bank := ⟨⟨156,216,48,1888⟩,119176429568,63235028⟩
theorem free33_0 : TransitionSources.Free 2372 4 bankfree33_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 4 bankfree33_0) 2372 = 28891331596352 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 4 bankfree33_0) 2373 = 30534437300388 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank33 1888, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree33_1 : P1_7.Bank := ⟨⟨156,216,48,2199⟩,119176429568,63235028⟩
theorem free33_1 : TransitionSources.Free 2372 5 bankfree33_1 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 5 bankfree33_1) 2372 = 39162908320800 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 5 bankfree33_1) 2373 = 41391408504600 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank33 2199, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree34_0 : P1_7.Bank := ⟨⟨159,220,49,2139⟩,126261657600,68121522⟩
theorem free34_0 : TransitionSources.Free 2372 5 bankfree34_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 5 bankfree34_0) 2372 = 38747104331730 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 5 bankfree34_0) 2373 = 40970117673070 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank34 2139, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree35_0 : P1_7.Bank := ⟨⟨163,226,50,2069⟩,135467106304,75401397⟩
theorem free35_0 : TransitionSources.Free 2372 5 bankfree35_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 5 bankfree35_0) 2372 = 38418300255870 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 5 bankfree35_0) 2373 = 40644787792950 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank35 2069, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree36_0 : P1_7.Bank := ⟨⟨163,226,50,2069⟩,135467106304,75401397⟩
private theorem rankfree36_0 : P3_7_1.BankOK bankfree36_0 := by
  have h := P1_7_1_2.six_nodeRows bankfree36_0.shape (by decide) (by decide)
  have eq : 262144 * P1_7_1_2.sixPerNode (163-2*50) 50 = 6*135467106304 := by decide +kernel
  change 6*P1_7_1.nodeRows bankfree36_0.shape = 262144 * P1_7_1_2.sixPerNode (163-2*50) 50 at h
  rw [eq] at h
  refine ⟨?_, (_root_.Research6969.TransitionBanks.rank35 2069).moment⟩
  change P1_7_1.nodeRows bankfree36_0.shape = 135467106304
  omega
theorem free36_0 : TransitionSources.Free 2372 5 bankfree36_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 5 bankfree36_0) 2372 = 38418300255870 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 5 bankfree36_0) 2373 = 40644787792950 := by decide +kernel
  refine ⟨rankfree36_0, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree37_0 : P1_7.Bank := ⟨⟨164,227,51,2046⟩,139361517568,77637159⟩
theorem free37_0 : TransitionSources.Free 2372 5 bankfree37_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 5 bankfree37_0) 2372 = 38163173968568 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 5 bankfree37_0) 2373 = 40398947952390 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank37 2046, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree38_0 : P1_7.Bank := ⟨⟨166,230,51,2336⟩,143178334208,80971087⟩
theorem free38_0 : TransitionSources.Free 2372 6 bankfree38_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 6 bankfree38_0) 2372 = 50487142827336 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 6 bankfree38_0) 2373 = 53471849243442 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank38 2336, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree39_0 : P1_7.Bank := ⟨⟨168,233,52,1990⟩,149189820416,85660533⟩
theorem free39_0 : TransitionSources.Free 2372 5 bankfree39_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 5 bankfree39_0) 2372 = 38276311176708 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 5 bankfree39_0) 2373 = 40535302297314 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank39 1990, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree3_0 : P1_7.Bank := ⟨⟨107,148,33,1490⟩,39047397376,14217978⟩
theorem free3_0 : TransitionSources.Free 2372 0 bankfree3_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 0 bankfree3_0) 2372 = 8195825926722 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 0 bankfree3_0) 2373 = 8563750221726 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank3 1490, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree40_0 : P1_7.Bank := ⟨⟨171,237,53,2227⟩,157407510528,91783289⟩
theorem free40_0 : TransitionSources.Free 2372 6 bankfree40_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 6 bankfree40_0) 2372 = 49673489185448 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 6 bankfree40_0) 2373 = 52644273324900 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank40 2227, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree41_0 : P1_7.Bank := ⟨⟨174,242,53,3005⟩,163628974080,98129954⟩
theorem free41_0 : TransitionSources.Free 2372 8 bankfree41_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 8 bankfree41_0) 2372 = 93772418995998 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 8 bankfree41_0) 2373 = 99400879695492 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_174_242_53 3005, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree42_0 : P1_7.Bank := ⟨⟨174,241,54,2180⟩,165921423360,98228328⟩
theorem free42_0 : TransitionSources.Free 2372 6 bankfree42_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 6 bankfree42_0) 2372 = 49599509518383 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 6 bankfree42_0) 2373 = 52587291655767 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank42 2180, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree42_1 : P1_7.Bank := ⟨⟨174,241,54,2509⟩,165921423360,98228328⟩
theorem free42_1 : TransitionSources.Free 2372 7 bankfree42_1 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 7 bankfree42_1) 2372 = 65265391870305 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 7 bankfree42_1) 2373 = 69222148915095 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank42 2509, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.MainFree
end Pack_R6970Height2308MainFree03

section Pack_R6970Height2308MainFree04

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Research6970.Height2308.MainFree
open Research6969

abbrev bankfree42_2 : P1_7.Bank := ⟨⟨175,242,54,4539⟩,168055275520,99540078⟩
theorem free42_2 : TransitionSources.Free 2372 10 bankfree42_2 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 10 bankfree42_2) 2372 = 213823518152420 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 10 bankfree42_2) 2373 = 226869914617280 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_175_242_54 4539, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree43_0 : P1_7.Bank := ⟨⟨176,244,54,2161⟩,170203545600,102199273⟩
theorem free43_0 : TransitionSources.Free 2372 6 bankfree43_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 6 bankfree43_0) 2372 = 49381047787951 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 6 bankfree43_0) 2373 = 52385263550004 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank43 2161, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree44_0 : P1_7.Bank := ⟨⟨178,247,55,2421⟩,176946151424,107778015⟩
theorem free44_0 : TransitionSources.Free 2372 7 bankfree44_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 7 bankfree44_0) 2372 = 64400499150652 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 7 bankfree44_0) 2373 = 68322571617720 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank44 2421, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree45_0 : P1_7.Bank := ⟨⟨183,254,57,2327⟩,193292926976,121131076⟩
theorem free45_0 : TransitionSources.Free 2372 7 bankfree45_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 7 bankfree45_0) 2372 = 64016826213156 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 7 bankfree45_0) 2373 = 67962667042836 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank45 2327, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree46_0 : P1_7.Bank := ⟨⟨189,262,58,2257⟩,210421678080,135575420⟩
theorem free46_0 : TransitionSources.Free 2372 7 bankfree46_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 7 bankfree46_0) 2372 = 62942921486528 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 7 bankfree46_0) 2373 = 66939087239682 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank46 2257, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree47_0 : P1_7.Bank := ⟨⟨190,264,59,3369⟩,215642275840,140746391⟩
theorem free47_0 : TransitionSources.Free 2372 10 bankfree47_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 10 bankfree47_0) 2372 = 145098940519320 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 10 bankfree47_0) 2373 = 154272196811280 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_190_264_59 3369, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree48_0 : P1_7.Bank := ⟨⟨192,266,59,2495⟩,220738355200,144192301⟩
theorem free48_0 : TransitionSources.Free 2372 8 bankfree48_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 8 bankfree48_0) 2372 = 79587694682496 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 8 bankfree48_0) 2373 = 84690424076544 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank48 2495, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree49_0 : P1_7.Bank := ⟨⟨194,269,59,2827⟩,225897349120,149468191⟩
private theorem rankfree49_0 : P3_7_1.BankOK bankfree49_0 := by
  have h := P1_7_1_2.six_nodeRows bankfree49_0.shape (by decide) (by decide)
  have eq : 262144 * P1_7_1_2.sixPerNode (194-2*59) 59 = 6*225897349120 := by decide +kernel
  change 6*P1_7_1.nodeRows bankfree49_0.shape = 262144 * P1_7_1_2.sixPerNode (194-2*59) 59 at h
  rw [eq] at h
  refine ⟨?_, (_root_.Research6969.TransitionBanks.rank51 2827).moment⟩
  change P1_7_1.nodeRows bankfree49_0.shape = 225897349120
  omega
theorem free49_0 : TransitionSources.Free 2372 9 bankfree49_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 9 bankfree49_0) 2372 = 104268162184228 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 9 bankfree49_0) 2373 = 110962918393572 := by decide +kernel
  refine ⟨rankfree49_0, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree4_0 : P1_7.Bank := ⟨⟨108,150,33,1470⟩,39862927360,14840297⟩
theorem free4_0 : TransitionSources.Free 2372 0 bankfree4_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 0 bankfree4_0) 2372 = 8144798764104 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 0 bankfree4_0) 2373 = 8511536689626 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank4 1470, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree50_0 : P1_7.Bank := ⟨⟨194,269,60,2451⟩,228748165120,151401819⟩
theorem free50_0 : TransitionSources.Free 2372 8 bankfree50_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 8 bankfree50_0) 2372 = 79822218464078 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 8 bankfree50_0) 2373 = 84929049043032 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_194_269_60 2451, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree51_0 : P1_7.Bank := ⟨⟨194,269,59,2827⟩,225897349120,149468191⟩
theorem free51_0 : TransitionSources.Free 2372 9 bankfree51_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 9 bankfree51_0) 2372 = 104268162184228 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 9 bankfree51_0) 2373 = 110962918393572 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank51 2827, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree52_0 : P1_7.Bank := ⟨⟨205,284,63,2910⟩,268284461056,187015104⟩
theorem free52_0 : TransitionSources.Free 2372 10 bankfree52_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 10 bankfree52_0) 2372 = 125373679216640 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 10 bankfree52_0) 2373 = 133710843206528 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_205_284_63 2910, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree53_0 : P1_7.Bank := ⟨⟨206,285,64,2879⟩,274418892800,191426557⟩
theorem free53_0 : TransitionSources.Free 2372 10 bankfree53_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 10 bankfree53_0) 2372 = 124894539329760 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 10 bankfree53_0) 2373 = 133230887346240 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_206_285_64 2879, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree54_0 : P1_7.Bank := ⟨⟨212,294,65,2772⟩,295979712512,214017359⟩
theorem free54_0 : TransitionSources.Free 2372 10 bankfree54_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 10 bankfree54_0) 2372 = 122563298299820 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 10 bankfree54_0) 2373 = 130875697151136 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank54 2772, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree55_0 : P1_7.Bank := ⟨⟨216,299,67,2436⟩,315650211840,231211938⟩
theorem free55_0 : TransitionSources.Free 2372 9 bankfree55_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 9 bankfree55_0) 2372 = 99396507085058 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 9 bankfree55_0) 2373 = 106211718921310 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_216_299_67 2436, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree56_0 : P1_7.Bank := ⟨⟨223,309,69,2600⟩,346467860480,262793893⟩
theorem free56_0 : TransitionSources.Free 2372 10 bankfree56_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 10 bankfree56_0) 2372 = 121659367639248 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 10 bankfree56_0) 2373 = 130146944139072 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_223_309_69 2600, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree57_0 : P1_7.Bank := ⟨⟨225,312,70,2835⟩,357261639680,274069426⟩
private theorem rankfree57_0 : P3_7_1.BankOK bankfree57_0 := by
  have h := P1_7_1_2.six_nodeRows bankfree57_0.shape (by decide) (by decide)
  have eq : 262144 * P1_7_1_2.sixPerNode (225-2*70) 70 = 6*357261639680 := by decide +kernel
  change 6*P1_7_1.nodeRows bankfree57_0.shape = 262144 * P1_7_1_2.sixPerNode (225-2*70) 70 at h
  rw [eq] at h
  refine ⟨?_, (_root_.Research6969.TransitionBanks.rank58 2835).moment⟩
  change P1_7_1.nodeRows bankfree57_0.shape = 357261639680
  omega
theorem free57_0 : TransitionSources.Free 2372 11 bankfree57_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 11 bankfree57_0) 2372 = 149611993685602 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 11 bankfree57_0) 2373 = 160027095329132 := by decide +kernel
  refine ⟨rankfree57_0, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree58_0 : P1_7.Bank := ⟨⟨226,313,70,2568⟩,360816574464,276897427⟩
theorem free58_0 : TransitionSources.Free 2372 10 bankfree58_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 10 bankfree58_0) 2372 = 122814783401093 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 10 bankfree58_0) 2373 = 131413351783707 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_226_313_70 2568, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree5_0 : P1_7.Bank := ⟨⟨109,151,33,1462⟩,40687370240,15158299⟩
theorem free5_0 : TransitionSources.Free 2372 0 bankfree5_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 0 bankfree5_0) 2372 = 8032871651728 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 0 bankfree5_0) 2373 = 8399964396054 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank5 1462, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree61_0 : P1_7.Bank := ⟨⟨228,316,71,2542⟩,371903692800,288620195⟩
theorem free61_0 : TransitionSources.Free 2372 10 bankfree61_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 10 bankfree61_0) 2372 = 124113636292952 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 10 bankfree61_0) 2373 = 132806515178814 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_228_316_71 2542, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree62_0 : P1_7.Bank := ⟨⟨237,329,74,3629⟩,418217984000,339056834⟩
theorem free62_0 : TransitionSources.Free 2372 14 bankfree62_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 14 bankfree62_0) 2372 = 277600725738270 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 14 bankfree62_0) 2373 = 297470615589180 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_237_329_74 3629, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree63_0 : P1_7.Bank := ⟨⟨240,333,74,2909⟩,430132428800,352462234⟩
theorem free63_0 : TransitionSources.Free 2372 12 bankfree63_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 12 bankfree63_0) 2372 = 179698287819765 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 12 bankfree63_0) 2373 = 192762204311385 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_240_333_74 2909, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree64_0 : P1_7.Bank := ⟨⟨243,337,74,3542⟩,442223820800,366224034⟩
theorem free64_0 : TransitionSources.Free 2372 14 bankfree64_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 14 bankfree64_0) 2372 = 271783013799072 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 14 bankfree64_0) 2373 = 291612724676748 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank64 3542, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree65_0 : P1_7.Bank := ⟨⟨253,351,78,3626⟩,503341383680,434522864⟩
theorem free65_0 : TransitionSources.Free 2372 15 bankfree65_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 15 bankfree65_0) 2372 = 314467422035130 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 15 bankfree65_0) 2373 = 338023818923544 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_253_351_78 3626, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree66_0 : P1_7.Bank := ⟨⟨257,356,79,3553⟩,526280294400,459168566⟩
theorem free66_0 : TransitionSources.Free 2372 15 bankfree66_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 15 bankfree66_0) 2372 = 311343410468984 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 15 bankfree66_0) 2373 = 334861684429056 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_257_356_79 3553, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree67_0 : P1_7.Bank := ⟨⟨257,356,80,3906⟩,531259195392,463622231⟩
theorem free67_0 : TransitionSources.Free 2372 16 bankfree67_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 16 bankfree67_0) 2372 = 380810351419162 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 16 bankfree67_0) 2373 = 409558793521404 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_257_356_80 3906, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree68_0 : P1_7.Bank := ⟨⟨259,359,80,3190⟩,540538306560,476279615⟩
theorem free68_0 : TransitionSources.Free 2372 14 bankfree68_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 14 bankfree68_0) 2372 = 256287247957160 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 14 bankfree68_0) 2373 = 275773958079270 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank68 3190, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree69_0 : P1_7.Bank := ⟨⟨261,361,82,4802⟩,560158474240,494119366⟩
theorem free69_0 : TransitionSources.Free 2372 18 bankfree69_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 18 bankfree69_0) 2372 = 598094979570108 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 18 bankfree69_0) 2373 = 643790545857156 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_261_361_82 4802, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree6_0 : P1_7.Bank := ⟨⟨111,154,34,1414⟩,43306188800,16508386⟩
theorem free6_0 : TransitionSources.Free 2372 0 bankfree6_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 0 bankfree6_0) 2372 = 7930945125640 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 0 bankfree6_0) 2373 = 8296154740860 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank6 1414, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree70_0 : P1_7.Bank := ⟨⟨260,361,79,3538⟩,540090040320,480182166⟩
theorem free70_0 : TransitionSources.Free 2372 15 bankfree70_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 15 bankfree70_0) 2372 = 316462048988544 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 15 bankfree70_0) 2373 = 340444146431196 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank70 3538, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree71_0 : P1_7.Bank := ⟨⟨263,364,82,2685⟩,569797246976,507425511⟩
theorem free71_0 : TransitionSources.Free 2372 12 bankfree71_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 12 bankfree71_0) 2372 = 188802899772379 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 12 bankfree71_0) 2373 = 203313326408328 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_263_364_82 2685, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree72_0 : P1_7.Bank := ⟨⟨267,370,83,2855⟩,594711412736,539766907⟩
theorem free72_0 : TransitionSources.Free 2372 13 bankfree72_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 13 bankfree72_0) 2372 = 223190992104024 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 13 bankfree72_0) 2373 = 240304579883928 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_267_370_83 2855, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.MainFree
end Pack_R6970Height2308MainFree04

section Pack_R6970Height2308MainFree05

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Research6970.Height2308.MainFree
open Research6969

abbrev bankfree73_0 : P1_7.Bank := ⟨⟨270,375,83,5678⟩,609740128256,563531627⟩
theorem free73_0 : TransitionSources.Free 2372 20 bankfree73_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 20 bankfree73_0) 2372 = 897385707580968 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 20 bankfree73_0) 2373 = 966833502256062 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_270_375_83 5678, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree74_0 : P1_7.Bank := ⟨⟨270,374,84,2832⟩,615234928640,563884763⟩
theorem free74_0 : TransitionSources.Free 2372 13 bankfree74_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 13 bankfree74_0) 2372 = 224016276523169 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 13 bankfree74_0) 2373 = 241398618864936 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_270_374_84 2832, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree74_1 : P1_7.Bank := ⟨⟨270,374,84,3601⟩,615234928640,563884763⟩
theorem free74_1 : TransitionSources.Free 2372 16 bankfree74_1 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 16 bankfree74_1) 2372 = 362701473035411 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 16 bankfree74_1) 2373 = 390799362526044 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_270_374_84 3601, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree74_2 : P1_7.Bank := ⟨⟨270,374,84,6572⟩,615234928640,563884763⟩
theorem free74_2 : TransitionSources.Free 2372 21 bankfree74_2 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 21 bankfree74_2) 2372 = 1200816070998579 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 21 bankfree74_2) 2373 = 1294366486672476 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_270_374_84 6572, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree75_0 : P1_7.Bank := ⟨⟨273,379,84,5472⟩,630609674240,588443813⟩
theorem free75_0 : TransitionSources.Free 2372 20 bankfree75_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 20 bankfree75_0) 2372 = 854145990396764 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 20 bankfree75_0) 2373 = 920698682540546 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_273_379_84 5472, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree76_0 : P1_7.Bank := ⟨⟨273,378,85,4298⟩,636225060864,588801451⟩
theorem free76_0 : TransitionSources.Free 2372 18 bankfree76_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 18 bankfree76_0) 2372 = 526821032837694 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 18 bankfree76_0) 2373 = 568121781189696 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_273_378_85 4298, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree77_0 : P1_7.Bank := ⟨⟨276,383,83,5568⟩,640392101888,603020643⟩
private theorem rankfree77_0 : P3_7_1.BankOK bankfree77_0 := by
  have h := P1_7_1_2.six_nodeRows bankfree77_0.shape (by decide) (by decide)
  have eq : 262144 * P1_7_1_2.sixPerNode (276-2*83) 83 = 6*640392101888 := by decide +kernel
  change 6*P1_7_1.nodeRows bankfree77_0.shape = 262144 * P1_7_1_2.sixPerNode (276-2*83) 83 at h
  rw [eq] at h
  refine ⟨?_, (_root_.Research6969.TransitionBanks.rank78 5568).moment⟩
  change P1_7_1.nodeRows bankfree77_0.shape = 640392101888
  omega
theorem free77_0 : TransitionSources.Free 2372 20 bankfree77_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 20 bankfree77_0) 2372 = 894617119497382 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 20 bankfree77_0) 2373 = 964377903110748 := by decide +kernel
  refine ⟨rankfree77_0, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree81_0 : P1_7.Bank := ⟨⟨276,383,83,5568⟩,640392101888,603020643⟩
theorem free81_0 : TransitionSources.Free 2372 20 bankfree81_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 20 bankfree81_0) 2372 = 894617119497382 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 20 bankfree81_0) 2373 = 964377903110748 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank81 5568, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree82_0 : P1_7.Bank := ⟨⟨278,385,86,2984⟩,668383313920,630165165⟩
theorem free82_0 : TransitionSources.Free 2372 14 bankfree82_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 14 bankfree82_0) 2372 = 263406795384885 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 14 bankfree82_0) 2373 = 284258503111995 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_278_385_86 2984, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree83_0 : P1_7.Bank := ⟨⟨281,390,87,2768⟩,690560696320,662678389⟩
theorem free83_0 : TransitionSources.Free 2372 13 bankfree83_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 13 bankfree83_0) 2372 = 234492994284276 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 13 bankfree83_0) 2373 = 253084651914354 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank83 2768, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree83_1 : P1_7.Bank := ⟨⟨282,391,87,5632⟩,696062574592,668148909⟩
private theorem rankfree83_1 : P3_7_1.BankOK bankfree83_1 := by
  have h := P1_7_1_2.six_nodeRows bankfree83_1.shape (by decide) (by decide)
  have eq : 262144 * P1_7_1_2.sixPerNode (282-2*87) 87 = 6*696062574592 := by decide +kernel
  change 6*P1_7_1.nodeRows bankfree83_1.shape = 262144 * P1_7_1_2.sixPerNode (282-2*87) 87 at h
  rw [eq] at h
  refine ⟨?_, (_root_.Research6969.TransitionBanks.rank84 5632).moment⟩
  change P1_7_1.nodeRows bankfree83_1.shape = 696062574592
  omega
theorem free83_1 : TransitionSources.Free 2372 21 bankfree83_1 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 21 bankfree83_1) 2372 = 968302183887492 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 21 bankfree83_1) 2373 = 1045608799781034 := by decide +kernel
  refine ⟨rankfree83_1, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree84_0 : P1_7.Bank := ⟨⟨283,393,87,5588⟩,701587521536,679182041⟩
theorem free84_0 : TransitionSources.Free 2372 21 bankfree84_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 21 bankfree84_0) 2372 = 969391449929664 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 21 bankfree84_0) 2373 = 1046277175624686 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_283_393_87 5588, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree85_0 : P1_7.Bank := ⟨⟨286,396,89,2920⟩,730654310400,708231392⟩
theorem free85_0 : TransitionSources.Free 2372 14 bankfree85_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 14 bankfree85_0) 2372 = 271864657360022 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 14 bankfree85_0) 2373 = 293626094437518 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_286_396_89 2920, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree86_0 : P1_7.Bank := ⟨⟨288,400,89,3920⟩,742120488960,731459642⟩
theorem free86_0 : TransitionSources.Free 2372 18 bankfree86_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 18 bankfree86_0) 2372 = 501487182487752 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 18 bankfree86_0) 2373 = 541466199497448 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_288_400_89 3920, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree86_1 : P1_7.Bank := ⟨⟨288,400,89,4734⟩,742120488960,731459642⟩
theorem free86_1 : TransitionSources.Free 2372 20 bankfree86_1 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 20 bankfree86_1) 2372 = 728091903271120 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 20 bankfree86_1) 2373 = 786389322118980 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_288_400_89 4734, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree87_0 : P1_7.Bank := ⟨⟨288,399,90,3905⟩,748358467584,731859035⟩
theorem free87_0 : TransitionSources.Free 2372 18 bankfree87_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 18 bankfree87_0) 2372 = 495934313723226 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 18 bankfree87_0) 2373 = 535826314583091 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_288_399_90 3905, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree87_1 : P1_7.Bank := ⟨⟨288,399,90,4719⟩,748358467584,731859035⟩
theorem free87_1 : TransitionSources.Free 2372 20 bankfree87_1 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 20 bankfree87_1) 2372 = 723393885516560 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 20 bankfree87_1) 2373 = 781642260385560 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_288_399_90 4719, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree88_0 : P1_7.Bank := ⟨⟨296,410,92,2864⟩,808826961920,812253080⟩
theorem free88_0 : TransitionSources.Free 2372 14 bankfree88_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 14 bankfree88_0) 2372 = 281018933893665 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 14 bankfree88_0) 2373 = 304099687831770 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_296_410_92 2864, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree89_0 : P1_7.Bank := ⟨⟨297,412,92,3752⟩,814946189312,825046098⟩
theorem free89_0 : TransitionSources.Free 2372 18 bankfree89_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 18 bankfree89_0) 2372 = 489222892147599 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 18 bankfree89_0) 2373 = 529197363091143 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_297_412_92 3752, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree89_1 : P1_7.Bank := ⟨⟨297,412,92,4892⟩,814946189312,825046098⟩
theorem free89_1 : TransitionSources.Free 2372 21 bankfree89_1 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 21 bankfree89_1) 2372 = 831314048010537 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 21 bankfree89_1) 2373 = 899257641950115 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_297_412_92 4892, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree89_2 : P1_7.Bank := ⟨⟨297,412,92,8221⟩,814946189312,825046098⟩
theorem free89_2 : TransitionSources.Free 2372 25 bankfree89_2 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 25 bankfree89_2) 2372 = 2343015478440147 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 25 bankfree89_2) 2373 = 2534844003737949 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_297_412_92 8221, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree8_0 : P1_7.Bank := ⟨⟨114,158,35,1694⟩,46942126080,18313194⟩
theorem free8_0 : TransitionSources.Free 2372 1 bankfree8_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 1 bankfree8_0) 2372 = 11968593708240 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 1 bankfree8_0) 2373 = 12531573849060 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank8 1694, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree90_0 : P1_7.Bank := ⟨⟨301,417,94,3685⟩,853324595200,871929152⟩
theorem free90_0 : TransitionSources.Free 2372 18 bankfree90_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 18 bankfree90_0) 2372 = 486793507132832 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 18 bankfree90_0) 2373 = 527063892918588 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_301_417_94 3685, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree91_0 : P1_7.Bank := ⟨⟨303,420,95,4279⟩,872943714304,899521910⟩
theorem free91_0 : TransitionSources.Free 2372 20 bankfree91_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 20 bankfree91_0) 2372 = 676526073796160 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 20 bankfree91_0) 2373 = 732133224368160 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_303_420_95 4279, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree92_0 : P1_7.Bank := ⟨⟨311,432,95,5478⟩,925288628224,984695894⟩
theorem free92_0 : TransitionSources.Free 2372 23 bankfree92_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 23 bankfree92_0) 2372 = 1155941446162416 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 23 bankfree92_0) 2373 = 1252241631218364 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_311_432_95 5478, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree93_0 : P1_7.Bank := ⟨⟨313,434,97,2960⟩,953437126656,1015567563⟩
private theorem rankfree93_0 : P3_7_1.BankOK bankfree93_0 := by
  have h := P1_7_1_2.six_nodeRows bankfree93_0.shape (by decide) (by decide)
  have eq : 262144 * P1_7_1_2.sixPerNode (313-2*97) 97 = 6*953437126656 := by decide +kernel
  change 6*P1_7_1.nodeRows bankfree93_0.shape = 262144 * P1_7_1_2.sixPerNode (313-2*97) 97 at h
  rw [eq] at h
  refine ⟨?_, (_root_.Research6969.TransitionBanks.rank94 2960).moment⟩
  change P1_7_1.nodeRows bankfree93_0.shape = 953437126656
  omega
theorem free93_0 : TransitionSources.Free 2372 15 bankfree93_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 15 bankfree93_0) 2372 = 346692499647417 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 15 bankfree93_0) 2373 = 375594930494595 := by decide +kernel
  refine ⟨rankfree93_0, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree94_0 : P1_7.Bank := ⟨⟨314,436,97,16578⟩,960257851392,1030674998⟩
theorem free94_0 : TransitionSources.Free 2372 30 bankfree94_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 30 bankfree94_0) 2372 = 10855496791628332 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 30 bankfree94_0) 2373 = 11769600973561368 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_314_436_97 16578, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree95_0 : P1_7.Bank := ⟨⟨314,435,98,3121⟩,967673118720,1031203184⟩
private theorem rankfree95_0 : P3_7_1.BankOK bankfree95_0 := by
  have h := P1_7_1_2.six_nodeRows bankfree95_0.shape (by decide) (by decide)
  have eq : 262144 * P1_7_1_2.sixPerNode (314-2*98) 98 = 6*967673118720 := by decide +kernel
  change 6*P1_7_1.nodeRows bankfree95_0.shape = 262144 * P1_7_1_2.sixPerNode (314-2*98) 98 at h
  rw [eq] at h
  refine ⟨?_, (_root_.Research6969.TransitionBanks.rank96 3121).moment⟩
  change P1_7_1.nodeRows bankfree95_0.shape = 967673118720
  omega
theorem free95_0 : TransitionSources.Free 2372 16 bankfree95_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 16 bankfree95_0) 2372 = 387997593641042 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 16 bankfree95_0) 2373 = 420584646851061 := by decide +kernel
  refine ⟨rankfree95_0, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree96_0 : P1_7.Bank := ⟨⟨315,437,98,3307⟩,974576418816,1046511290⟩
theorem free96_0 : TransitionSources.Free 2372 17 bankfree96_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 17 bankfree96_0) 2372 = 440851878119708 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 17 bankfree96_0) 2373 = 477758679047232 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_315_437_98 3307, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree97_0 : P1_7.Bank := ⟨⟨317,439,99,3292⟩,996016128000,1070296326⟩
theorem free97_0 : TransitionSources.Free 2372 17 bankfree97_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 17 bankfree97_0) 2372 = 439081893244008 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 17 bankfree97_0) 2373 = 476335903711572 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_317_439_99 3292, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree98_0 : P1_7.Bank := ⟨⟨320,444,100,3269⟩,1024907018240,1118563842⟩
theorem free98_0 : TransitionSources.Free 2372 17 bankfree98_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 17 bankfree98_0) 2372 = 448303086385440 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 17 bankfree98_0) 2373 = 486204186589110 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_320_444_100 3269, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

abbrev bankfree99_0 : P1_7.Bank := ⟨⟨323,448,101,3250⟩,1054351032320,1160104080⟩
theorem free99_0 : TransitionSources.Free 2372 17 bankfree99_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 17 bankfree99_0) 2372 = 452676862327110 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 17 bankfree99_0) 2373 = 491149877879754 := by decide +kernel
  refine ⟨Research6970.Height2308.MainFreeRank.bank_323_448_101 3250, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.MainFree
end Pack_R6970Height2308MainFree05

section Pack_R6970Height2308MainFree06

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Research6970.Height2308.MainFree
open Research6969

abbrev bankfree9_0 : P1_7.Bank := ⟨⟨117,162,36,1624⟩,50775982080,20261980⟩
theorem free9_0 : TransitionSources.Free 2372 1 bankfree9_0 := by
  have lo : TransitionArithmetic.value (TransitionSources.request 1 bankfree9_0) 2372 = 11568683317750 := by decide +kernel
  have hi : TransitionArithmetic.value (TransitionSources.request 1 bankfree9_0) 2373 = 12123775165125 := by decide +kernel
  refine ⟨_root_.Research6969.TransitionBanks.rank9 1624, by decide, by decide, by unfold _root_.Lower6960.HelperSource.WidthGuard; decide +kernel, ?_,?_⟩
  · rw [lo]; decide
  · rw [lo,hi]; decide

end Research6970.Height2308.MainFree
end Pack_R6970Height2308MainFree06

end ZMerged_Bundle6970_4f52f67781c8c087

section ZMerged_R6970Height2308MainFree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

end ZMerged_R6970Height2308MainFree
