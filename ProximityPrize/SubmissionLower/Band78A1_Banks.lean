import ProximityPrize.SubmissionLower.Z6969Pack0558
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.Banks

open _root_.Lower6960 _root_.Research6969 Research6966

theorem bank_ok_fast (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (jb : 2 * j ≤ b) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b + 1) (j + 1) (b - j + 1))
      (ZPoleFast.tailSumF b j (Nat.mul 2 j))) P = true) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega,
    ZPoleFast.certified_of_fast b j P jb pole, small⟩

abbrev bankR_99_137_30 (u : ℕ) : P1_7.Bank := ⟨⟨99, 137, 30, u⟩, 30636769280, 10343855⟩
theorem bankR_99_137_30_ok (u : ℕ) : P3_7_1.BankOK (bankR_99_137_30 u) :=
  bank_ok_fast 99 137 30 u 30636769280 10343855 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_106_147_33 (u : ℕ) : P1_7.Bank := ⟨⟨106, 147, 33, u⟩, 38240780288, 13913593⟩
theorem bankR_106_147_33_ok (u : ℕ) : P3_7_1.BankOK (bankR_106_147_33 u) :=
  bank_ok_fast 106 147 33 u 38240780288 13913593 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_121_168_37 (u : ℕ) : P1_7.Bank := ⟨⟨121, 168, 37, u⟩, 55834050560, 23234370⟩
theorem bankR_121_168_37_ok (u : ℕ) : P3_7_1.BankOK (bankR_121_168_37 u) :=
  bank_ok_fast 121 168 37 u 55834050560 23234370 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_131_182_40 (u : ℕ) : P1_7.Bank := ⟨⟨131, 182, 40, u⟩, 70570737664, 31831953⟩
theorem bankR_131_182_40_ok (u : ℕ) : P3_7_1.BankOK (bankR_131_182_40 u) :=
  bank_ok_fast 131 182 40 u 70570737664 31831953 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_139_193_43 (u : ℕ) : P1_7.Bank := ⟨⟨139, 193, 43, u⟩, 84950384640, 40568322⟩
theorem bankR_139_193_43_ok (u : ℕ) : P3_7_1.BankOK (bankR_139_193_43 u) :=
  bank_ok_fast 139 193 43 u 84950384640 40568322 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_148_205_44 (u : ℕ) : P1_7.Bank := ⟨⟨148, 205, 44, u⟩, 99357818880, 50067143⟩
theorem bankR_148_205_44_ok (u : ℕ) : P3_7_1.BankOK (bankR_148_205_44 u) :=
  bank_ok_fast 148 205 44 u 99357818880 50067143 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_166_230_51 (u : ℕ) : P1_7.Bank := ⟨⟨166, 230, 51, u⟩, 143178334208, 80971087⟩
theorem bankR_166_230_51_ok (u : ℕ) : P3_7_1.BankOK (bankR_166_230_51 u) :=
  bank_ok_fast 166 230 51 u 143178334208 80971087 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_169_235_52 (u : ℕ) : P1_7.Bank := ⟨⟨169, 235, 52, u⟩, 151176609792, 88037636⟩
theorem bankR_169_235_52_ok (u : ℕ) : P3_7_1.BankOK (bankR_169_235_52 u) :=
  bank_ok_fast 169 235 52 u 151176609792 88037636 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_176_244_52 (u : ℕ) : P1_7.Bank := ⟨⟨176, 244, 52, u⟩, 165473157120, 99291656⟩
theorem bankR_176_244_52_ok (u : ℕ) : P3_7_1.BankOK (bankR_176_244_52 u) :=
  bank_ok_fast 176 244 52 u 165473157120 99291656 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_198_275_61 (u : ℕ) : P1_7.Bank := ⟨⟨198, 275, 61, u⟩, 242371788800, 164561019⟩
theorem bankR_198_275_61_ok (u : ℕ) : P3_7_1.BankOK (bankR_198_275_61 u) :=
  bank_ok_fast 198 275 61 u 242371788800 164561019 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_205_285_64 (u : ℕ) : P1_7.Bank := ⟨⟨205, 285, 64, u⟩, 271454044160, 191426557⟩
theorem bankR_205_285_64_ok (u : ℕ) : P3_7_1.BankOK (bankR_205_285_64 u) :=
  bank_ok_fast 205 285 64 u 271454044160 191426557 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_207_287_65 (u : ℕ) : P1_7.Bank := ⟨⟨207, 287, 65, u⟩, 280624627712, 198101613⟩
theorem bankR_207_287_65_ok (u : ℕ) : P3_7_1.BankOK (bankR_207_287_65 u) :=
  bank_ok_fast 207 287 65 u 280624627712 198101613 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_217_301_68 (u : ℕ) : P1_7.Bank := ⟨⟨217, 301, 68, u⟩, 322465693696, 238901701⟩
theorem bankR_217_301_68_ok (u : ℕ) : P3_7_1.BankOK (bankR_217_301_68 u) :=
  bank_ok_fast 217 301 68 u 322465693696 238901701 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_243_337_74 (u : ℕ) : P1_7.Bank := ⟨⟨243, 337, 74, u⟩, 442223820800, 366224034⟩
theorem bankR_243_337_74_ok (u : ℕ) : P3_7_1.BankOK (bankR_243_337_74 u) :=
  bank_ok_fast 243 337 74 u 442223820800 366224034 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_248_344_73 (u : ℕ) : P1_7.Bank := ⟨⟨248, 344, 73, u⟩, 458050764800, 387099129⟩
theorem bankR_248_344_73_ok (u : ℕ) : P3_7_1.BankOK (bankR_248_344_73 u) :=
  bank_ok_fast 248 344 73 u 458050764800 387099129 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_261_362_81 (u : ℕ) : P1_7.Bank := ⟨⟨261, 362, 81, u⟩, 555043258368, 493858819⟩
theorem bankR_261_362_81_ok (u : ℕ) : P3_7_1.BankOK (bankR_261_362_81 u) :=
  bank_ok_fast 261 362 81 u 555043258368 493858819 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_271_376_85 (u : ℕ) : P1_7.Bank := ⟨⟨271, 376, 85, u⟩, 625854644224, 578856282⟩
theorem bankR_271_376_85_ok (u : ℕ) : P3_7_1.BankOK (bankR_271_376_85 u) :=
  bank_ok_fast 271 376 85 u 625854644224 578856282 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_293_406_92 (u : ℕ) : P1_7.Bank := ⟨⟨293, 406, 92, u⟩, 790615556096, 787073640⟩
theorem bankR_293_406_92_ok (u : ℕ) : P3_7_1.BankOK (bankR_293_406_92 u) :=
  bank_ok_fast 293 406 92 u 790615556096 787073640 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_330_459_100 (u : ℕ) : P1_7.Bank := ⟨⟨330, 459, 100, u⟩, 1097849896960, 1244516902⟩
theorem bankR_330_459_100_ok (u : ℕ) : P3_7_1.BankOK (bankR_330_459_100 u) :=
  bank_ok_fast 330 459 100 u 1097849896960 1244516902 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_372_516_116 (u : ℕ) : P1_7.Bank := ⟨⟨372, 516, 116, u⟩, 1604289822720, 2032277818⟩
theorem bankR_372_516_116_ok (u : ℕ) : P3_7_1.BankOK (bankR_372_516_116 u) :=
  bank_ok_fast 372 516 116 u 1604289822720 2032277818 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_385_536_117 (u : ℕ) : P1_7.Bank := ⟨⟨385, 536, 117, u⟩, 1743538094080, 2311634372⟩
theorem bankR_385_536_117_ok (u : ℕ) : P3_7_1.BankOK (bankR_385_536_117 u) :=
  bank_ok_fast 385 536 117 u 1743538094080 2311634372 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_417_578_131 (u : ℕ) : P1_7.Bank := ⟨⟨417, 578, 131, u⟩, 2269322936320, 3214222420⟩
theorem bankR_417_578_131_ok (u : ℕ) : P3_7_1.BankOK (bankR_417_578_131 u) :=
  bank_ok_fast 417 578 131 u 2269322936320 3214222420 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_439_610_134 (u : ℕ) : P1_7.Bank := ⟨⟨439, 610, 134, u⟩, 2589610475520, 3889454229⟩
theorem bankR_439_610_134_ok (u : ℕ) : P3_7_1.BankOK (bankR_439_610_134 u) :=
  bank_ok_fast 439 610 134 u 2589610475520 3889454229 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_494_687_148 (u : ℕ) : P1_7.Bank := ⟨⟨494, 687, 148, u⟩, 3633896488960, 6154181443⟩
theorem bankR_494_687_148_ok (u : ℕ) : P3_7_1.BankOK (bankR_494_687_148 u) :=
  bank_ok_fast 494 687 148 u 3633896488960 6154181443 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_550_765_169 (u : ℕ) : P1_7.Bank := ⟨⟨550, 765, 169, u⟩, 5107022561280, 9636294775⟩
theorem bankR_550_765_169_ok (u : ℕ) : P3_7_1.BankOK (bankR_550_765_169 u) :=
  bank_ok_fast 550 765 169 u 5107022561280 9636294775 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_622_863_194 (u : ℕ) : P1_7.Bank := ⟨⟨622, 863, 194, u⟩, 7463069286400, 15798817786⟩
theorem bankR_622_863_194_ok (u : ℕ) : P3_7_1.BankOK (bankR_622_863_194 u) :=
  bank_ok_fast 622 863 194 u 7463069286400 15798817786 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_750_1043_231 (u : ℕ) : P1_7.Bank := ⟨⟨750, 1043, 231, u⟩, 12943495266304, 33265732467⟩
theorem bankR_750_1043_231_ok (u : ℕ) : P3_7_1.BankOK (bankR_750_1043_231 u) :=
  bank_ok_fast 750 1043 231 u 12943495266304 33265732467 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_788_1093_240 (u : ℕ) : P1_7.Bank := ⟨⟨788, 1093, 240, u⟩, 14881019920384, 39836793979⟩
theorem bankR_788_1093_240_ok (u : ℕ) : P3_7_1.BankOK (bankR_788_1093_240 u) :=
  bank_ok_fast 788 1093 240 u 14881019920384 39836793979 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_900_1251_277 (u : ℕ) : P1_7.Bank := ⟨⟨900, 1251, 277, u⟩, 22330855915520, 68743501981⟩
theorem bankR_900_1251_277_ok (u : ℕ) : P3_7_1.BankOK (bankR_900_1251_277 u) :=
  bank_ok_fast 900 1251 277 u 22330855915520 68743501981 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_913_1270_278 (u : ℕ) : P1_7.Bank := ⟨⟨913, 1270, 278, u⟩, 23122024857600, 72361548788⟩
theorem bankR_913_1270_278_ok (u : ℕ) : P3_7_1.BankOK (bankR_913_1270_278 u) :=
  bank_ok_fast 913 1270 278 u 23122024857600 72361548788 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_1000_1391_308 (u : ℕ) : P1_7.Bank := ⟨⟨1000, 1391, 308, u⟩, 30632929918976, 105007672509⟩
theorem bankR_1000_1391_308_ok (u : ℕ) : P3_7_1.BankOK (bankR_1000_1391_308 u) :=
  bank_ok_fast 1000 1391 308 u 30632929918976 105007672509 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_1200_1669_366 (u : ℕ) : P1_7.Bank := ⟨⟨1200, 1669, 366, u⟩, 52501327642624, 215795999824⟩
theorem bankR_1200_1669_366_ok (u : ℕ) : P3_7_1.BankOK (bankR_1200_1669_366 u) :=
  bank_ok_fast 1200 1669 366 u 52501327642624 215795999824 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_1300_1808_400 (u : ℕ) : P1_7.Bank := ⟨⟨1300, 1808, 400, u⟩, 67176772403200, 299106299112⟩
theorem bankR_1300_1808_400_ok (u : ℕ) : P3_7_1.BankOK (bankR_1300_1808_400 u) :=
  bank_ok_fast 1300 1808 400 u 67176772403200 299106299112 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_1500_2086_462 (u : ℕ) : P1_7.Bank := ⟨⟨1500, 2086, 462, u⟩, 103224423219200, 530132475704⟩
theorem bankR_1500_2086_462_ok (u : ℕ) : P3_7_1.BankOK (bankR_1500_2086_462 u) :=
  bank_ok_fast 1500 2086 462 u 103224423219200 530132475704 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_1700_2364_523 (u : ℕ) : P1_7.Bank := ⟨⟨1700, 2364, 523, u⟩, 150078298259456, 873263377872⟩
theorem bankR_1700_2364_523_ok (u : ℕ) : P3_7_1.BankOK (bankR_1700_2364_523 u) :=
  bank_ok_fast 1700 2364 523 u 150078298259456 873263377872 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_1757_2444_536 (u : ℕ) : P1_7.Bank := ⟨⟨1757, 2444, 536, u⟩, 164615410155520, 990746891298⟩
theorem bankR_1757_2444_536_ok (u : ℕ) : P3_7_1.BankOK (bankR_1757_2444_536 u) :=
  bank_ok_fast 1757 2444 536 u 164615410155520 990746891298 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_1800_2501_554 (u : ℕ) : P1_7.Bank := ⟨⟨1800, 2501, 554, u⟩, 178181165547520, 1094831593612⟩
theorem bankR_1800_2501_554_ok (u : ℕ) : P3_7_1.BankOK (bankR_1800_2501_554 u) :=
  bank_ok_fast 1800 2501 554 u 178181165547520 1094831593612 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_1800_2503_554 (u : ℕ) : P1_7.Bank := ⟨⟨1800, 2503, 554, u⟩, 178181165547520, 1097652891342⟩
theorem bankR_1800_2503_554_ok (u : ℕ) : P3_7_1.BankOK (bankR_1800_2503_554 u) :=
  bank_ok_fast 1800 2503 554 u 178181165547520 1097652891342 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2066_2873_630 (u : ℕ) : P1_7.Bank := ⟨⟨2066, 2873, 630, u⟩, 267443819249664, 1890743776856⟩
theorem bankR_2066_2873_630_ok (u : ℕ) : P3_7_1.BankOK (bankR_2066_2873_630 u) :=
  bank_ok_fast 2066 2873 630 u 267443819249664 1890743776856 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2127_2959_664 (u : ℕ) : P1_7.Bank := ⟨⟨2127, 2959, 664, u⟩, 297058068070400, 2165802984475⟩
theorem bankR_2127_2959_664_ok (u : ℕ) : P3_7_1.BankOK (bankR_2127_2959_664 u) :=
  bank_ok_fast 2127 2959 664 u 297058068070400 2165802984475 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2135_2961_660 (u : ℕ) : P1_7.Bank := ⟨⟨2135, 2961, 660, u⟩, 298199637032960, 2160362614004⟩
theorem bankR_2135_2961_660_ok (u : ℕ) : P3_7_1.BankOK (bankR_2135_2961_660 u) :=
  bank_ok_fast 2135 2961 660 u 298199637032960 2160362614004 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2200_3060_677 (u : ℕ) : P1_7.Bank := ⟨⟨2200, 3060, 677, u⟩, 325126207569920, 2449643267876⟩
theorem bankR_2200_3060_677_ok (u : ℕ) : P3_7_1.BankOK (bankR_2200_3060_677 u) :=
  bank_ok_fast 2200 3060 677 u 325126207569920 2449643267876 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2206_3067_666 (u : ℕ) : P1_7.Bank := ⟨⟨2206, 3067, 666, u⟩, 323067985788928, 2436463767540⟩
theorem bankR_2206_3067_666_ok (u : ℕ) : P3_7_1.BankOK (bankR_2206_3067_666 u) :=
  bank_ok_fast 2206 3067 666 u 323067985788928 2436463767540 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2400_3338_739 (u : ℕ) : P1_7.Bank := ⟨⟨2400, 3338, 739, u⟩, 422224065986560, 3469685073278⟩
theorem bankR_2400_3338_739_ok (u : ℕ) : P3_7_1.BankOK (bankR_2400_3338_739 u) :=
  bank_ok_fast 2400 3338 739 u 422224065986560 3469685073278 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2444_3398_738 (u : ℕ) : P1_7.Bank := ⟨⟨2444, 3398, 738, u⟩, 439294328832000, 3670615313993⟩
theorem bankR_2444_3398_738_ok (u : ℕ) : P3_7_1.BankOK (bankR_2444_3398_738 u) :=
  bank_ok_fast 2444 3398 738 u 439294328832000 3670615313993 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2582_3591_788 (u : ℕ) : P1_7.Bank := ⟨⟨2582, 3591, 788, u⟩, 522137658720256, 4614629714184⟩
theorem bankR_2582_3591_788_ok (u : ℕ) : P3_7_1.BankOK (bankR_2582_3591_788 u) :=
  bank_ok_fast 2582 3591 788 u 522137658720256 4614629714184 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2683_3730_810 (u : ℕ) : P1_7.Bank := ⟨⟨2683, 3730, 810, u⟩, 580991232507904, 5327712175637⟩
theorem bankR_2683_3730_810_ok (u : ℕ) : P3_7_1.BankOK (bankR_2683_3730_810 u) :=
  bank_ok_fast 2683 3730 810 u 580991232507904 5327712175637 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2710_3759_848 (u : ℕ) : P1_7.Bank := ⟨⟨2710, 3759, 848, u⟩, 615202765930496, 5660503064044⟩
theorem bankR_2710_3759_848_ok (u : ℕ) : P3_7_1.BankOK (bankR_2710_3759_848 u) :=
  bank_ok_fast 2710 3759 848 u 615202765930496 5660503064044 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2748_3824_824 (u : ℕ) : P1_7.Bank := ⟨⟨2748, 3824, 824, u⟩, 620996971724800, 5849616375393⟩
theorem bankR_2748_3824_824_ok (u : ℕ) : P3_7_1.BankOK (bankR_2748_3824_824 u) :=
  bank_ok_fast 2748 3824 824 u 620996971724800 5849616375393 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2750_3824_838 (u : ℕ) : P1_7.Bank := ⟨⟨2750, 3824, 838, u⟩, 630035852558336, 5926931532826⟩
theorem bankR_2750_3824_838_ok (u : ℕ) : P3_7_1.BankOK (bankR_2750_3824_838 u) :=
  bank_ok_fast 2750 3824 838 u 630035852558336 5926931532826 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2800_3894_862 (u : ℕ) : P1_7.Bank := ⟨⟨2800, 3894, 862, u⟩, 670190213529600, 6422990218849⟩
theorem bankR_2800_3894_862_ok (u : ℕ) : P3_7_1.BankOK (bankR_2800_3894_862 u) :=
  bank_ok_fast 2800 3894 862 u 670190213529600 6422990218849 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2862_3979_864 (u : ℕ) : P1_7.Bank := ⟨⟨2862, 3979, 864, u⟩, 705103508275200, 6897814889432⟩
theorem bankR_2862_3979_864_ok (u : ℕ) : P3_7_1.BankOK (bankR_2862_3979_864 u) :=
  bank_ok_fast 2862 3979 864 u 705103508275200 6897814889432 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2913_4045_897 (u : ℕ) : P1_7.Bank := ⟨⟨2913, 4045, 897, u⟩, 754736031072256, 7488345307134⟩
theorem bankR_2913_4045_897_ok (u : ℕ) : P3_7_1.BankOK (bankR_2913_4045_897 u) :=
  bank_ok_fast 2913 4045 897 u 754736031072256 7488345307134 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_3000_4173_924 (u : ℕ) : P1_7.Bank := ⟨⟨3000, 4173, 924, u⟩, 824502530867200, 8471730816917⟩
theorem bankR_3000_4173_924_ok (u : ℕ) : P3_7_1.BankOK (bankR_3000_4173_924 u) :=
  bank_ok_fast 3000 4173 924 u 824502530867200 8471730816917 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_3163_4399_965 (u : ℕ) : P1_7.Bank := ⟨⟨3163, 4399, 965, u⟩, 959312268099584, 10384799081403⟩
theorem bankR_3163_4399_965_ok (u : ℕ) : P3_7_1.BankOK (bankR_3163_4399_965 u) :=
  bank_ok_fast 3163 4399 965 u 959312268099584 10384799081403 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_3200_4451_985 (u : ℕ) : P1_7.Bank := ⟨⟨3200, 4451, 985, u⟩, 1000080430858240, 10958832141786⟩
theorem bankR_3200_4451_985_ok (u : ℕ) : P3_7_1.BankOK (bankR_3200_4451_985 u) :=
  bank_ok_fast 3200 4451 985 u 1000080430858240 10958832141786 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_3269_4547_1021 (u : ℕ) : P1_7.Bank := ⟨⟨3269, 4547, 1021, u⟩, 1077978359922688, 12070626219841⟩
theorem bankR_3269_4547_1021_ok (u : ℕ) : P3_7_1.BankOK (bankR_3269_4547_1021 u) :=
  bank_ok_fast 3269 4547 1021 u 1077978359922688 12070626219841 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_3400_4729_1047 (u : ℕ) : P1_7.Bank := ⟨⟨3400, 4729, 1047, u⟩, 1199836134113280, 13967474750589⟩
theorem bankR_3400_4729_1047_ok (u : ℕ) : P3_7_1.BankOK (bankR_3400_4729_1047 u) :=
  bank_ok_fast 3400 4729 1047 u 1199836134113280 13967474750589 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_3629_5047_1117 (u : ℕ) : P1_7.Bank := ⟨⟨3629, 5047, 1117, u⟩, 1458327959109632, 18113529865232⟩
theorem bankR_3629_5047_1117_ok (u : ℕ) : P3_7_1.BankOK (bankR_3629_5047_1117 u) :=
  bank_ok_fast 3629 5047 1117 u 1458327959109632 18113529865232 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_3919_5451_1216 (u : ℕ) : P1_7.Bank := ⟨⟨3919, 5451, 1216, u⟩, 1847682136014848, 24796727564614⟩
theorem bankR_3919_5451_1216_ok (u : ℕ) : P3_7_1.BankOK (bankR_3919_5451_1216 u) :=
  bank_ok_fast 3919 5451 1216 u 1847682136014848 24796727564614 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_4000_5564_1232 (u : ℕ) : P1_7.Bank := ⟨⟨4000, 5564, 1232, u⟩, 1953610554408960, 26761481368731⟩
theorem bankR_4000_5564_1232_ok (u : ℕ) : P3_7_1.BankOK (bankR_4000_5564_1232 u) :=
  bank_ok_fast 4000 5564 1232 u 1953610554408960 26761481368731 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_4132_5745_1260 (u : ℕ) : P1_7.Bank := ⟨⟨4132, 5745, 1260, u⟩, 2137102826340352, 30190922234628⟩
theorem bankR_4132_5745_1260_ok (u : ℕ) : P3_7_1.BankOK (bankR_4132_5745_1260 u) :=
  bank_ok_fast 4132 5745 1260 u 2137102826340352 30190922234628 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_4200_5842_1293 (u : ℕ) : P1_7.Bank := ⟨⟨4200, 5842, 1293, u⟩, 2260625590583296, 32511104194711⟩
theorem bankR_4200_5842_1293_ok (u : ℕ) : P3_7_1.BankOK (bankR_4200_5842_1293 u) :=
  bank_ok_fast 4200 5842 1293 u 2260625590583296 32511104194711 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_4544_6320_1386 (u : ℕ) : P1_7.Bank := ⟨⟨4544, 6320, 1386, u⟩, 2842507046289408, 44207931012786⟩
theorem bankR_4544_6320_1386_ok (u : ℕ) : P3_7_1.BankOK (bankR_4544_6320_1386 u) :=
  bank_ok_fast 4544 6320 1386 u 2842507046289408 44207931012786 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_4546_6320_1386 (u : ℕ) : P1_7.Bank := ⟨⟨4546, 6320, 1386, u⟩, 2845308535963648, 44207931012786⟩
theorem bankR_4546_6320_1386_ok (u : ℕ) : P3_7_1.BankOK (bankR_4546_6320_1386 u) :=
  bank_ok_fast 4546 6320 1386 u 2845308535963648 44207931012786 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_4600_6398_1416 (u : ℕ) : P1_7.Bank := ⟨⟨4600, 6398, 1416, u⟩, 2969468324020224, 46762163505803⟩
theorem bankR_4600_6398_1416_ok (u : ℕ) : P3_7_1.BankOK (bankR_4600_6398_1416 u) :=
  bank_ok_fast 4600 6398 1416 u 2969468324020224 46762163505803 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_5164_7181_1575 (u : ℕ) : P1_7.Bank := ⟨⟨5164, 7181, 1575, u⟩, 4171264578027520, 73678556455117⟩
theorem bankR_5164_7181_1575_ok (u : ℕ) : P3_7_1.BankOK (bankR_5164_7181_1575 u) :=
  bank_ok_fast 5164 7181 1575 u 4171264578027520 73678556455117 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_5200_7233_1601 (u : ℕ) : P1_7.Bank := ⟨⟨5200, 7233, 1601, u⟩, 4289697363001344, 76377958449929⟩
theorem bankR_5200_7233_1601_ok (u : ℕ) : P3_7_1.BankOK (bankR_5200_7233_1601 u) :=
  bank_ok_fast 5200 7233 1601 u 4289697363001344 76377958449929 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_5443_7571_1660 (u : ℕ) : P1_7.Bank := ⟨⟨5443, 7571, 1660, u⟩, 4884104616607744, 91007799472568⟩
theorem bankR_5443_7571_1660_ok (u : ℕ) : P3_7_1.BankOK (bankR_5443_7571_1660 u) :=
  bank_ok_fast 5443 7571 1660 u 4884104616607744 91007799472568 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_6000_8346_1848 (u : ℕ) : P1_7.Bank := ⟨⟨6000, 8346, 1848, u⟩, 6590851428909056, 135412325261649⟩
theorem bankR_6000_8346_1848_ok (u : ℕ) : P3_7_1.BankOK (bankR_6000_8346_1848 u) :=
  bank_ok_fast 6000 8346 1848 u 6590851428909056 135412325261649 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_6200_8624_1909 (u : ℕ) : P1_7.Bank := ⟨⟨6200, 8624, 1909, u⟩, 7270231424368640, 154336024213345⟩
theorem bankR_6200_8624_1909_ok (u : ℕ) : P3_7_1.BankOK (bankR_6200_8624_1909 u) :=
  bank_ok_fast 6200 8624 1909 u 7270231424368640 154336024213345 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_6647_9246_2076 (u : ℕ) : P1_7.Bank := ⟨⟨6647, 9246, 2076, u⟩, 9055665510154240, 206168379361401⟩
theorem bankR_6647_9246_2076_ok (u : ℕ) : P3_7_1.BankOK (bankR_6647_9246_2076 u) :=
  bank_ok_fast 6647 9246 2076 u 9055665510154240 206168379361401 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_7500_10432_2310 (u : ℕ) : P1_7.Bank := ⟨⟨7500, 10432, 2310, u⟩, 12870738034032640, 330479400667760⟩
theorem bankR_7500_10432_2310_ok (u : ℕ) : P3_7_1.BankOK (bankR_7500_10432_2310 u) :=
  bank_ok_fast 7500 10432 2310 u 12870738034032640 330479400667760 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_8000_11128_2464 (u : ℕ) : P1_7.Bank := ⟨⟨8000, 11128, 2464, u⟩, 15619696581672960, 427862899293106⟩
theorem bankR_8000_11128_2464_ok (u : ℕ) : P3_7_1.BankOK (bankR_8000_11128_2464 u) :=
  bank_ok_fast 8000 11128 2464 u 15619696581672960 427862899293106 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_8263_11492_2521 (u : ℕ) : P1_7.Bank := ⟨⟨8263, 11492, 2521, u⟩, 17087562202480640, 483122636685517⟩
theorem bankR_8263_11492_2521_ok (u : ℕ) : P3_7_1.BankOK (bankR_8263_11492_2521 u) :=
  bank_ok_fast 8263 11492 2521 u 17087562202480640 483122636685517 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_9056_12591_2818 (u : ℕ) : P1_7.Bank := ⟨⟨9056, 12591, 2818, u⟩, 22832906176299008, 707068686740132⟩
theorem bankR_9056_12591_2818_ok (u : ℕ) : P3_7_1.BankOK (bankR_9056_12591_2818 u) :=
  bank_ok_fast 9056 12591 2818 u 22832906176299008 707068686740132 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_10290_14308_3202 (u : ℕ) : P1_7.Bank := ⟨⟨10290, 14308, 3202, u⟩, 33494401317601280, 1178887184264970⟩
theorem bankR_10290_14308_3202_ok (u : ℕ) : P3_7_1.BankOK (bankR_10290_14308_3202 u) :=
  bank_ok_fast 10290 14308 3202 u 33494401317601280 1178887184264970 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_10291_14308_3202 (u : ℕ) : P1_7.Bank := ⟨⟨10291, 14308, 3202, u⟩, 33501697852047360, 1178887184264970⟩
theorem bankR_10291_14308_3202_ok (u : ℕ) : P3_7_1.BankOK (bankR_10291_14308_3202 u) :=
  bank_ok_fast 10291 14308 3202 u 33501697852047360 1178887184264970 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_10331_14365_3151 (u : ℕ) : P1_7.Bank := ⟨⟨10331, 14365, 3151, u⟩, 33384585576316928, 1179253760430386⟩
theorem bankR_10331_14365_3151_ok (u : ℕ) : P3_7_1.BankOK (bankR_10331_14365_3151 u) :=
  bank_ok_fast 10331 14365 3151 u 33384585576316928 1179253760430386 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_10500_14605_3234 (u : ℕ) : P1_7.Bank := ⟨⟨10500, 14605, 3234, u⟩, 35310975093309440, 1269335632849963⟩
theorem bankR_10500_14605_3234_ok (u : ℕ) : P3_7_1.BankOK (bankR_10500_14605_3234 u) :=
  bank_ok_fast 10500 14605 3234 u 35310975093309440 1269335632849963 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_10886_15142_3321 (u : ℕ) : P1_7.Bank := ⟨⟨10886, 15142, 3321, u⟩, 39064802976595968, 1455660819669337⟩
theorem bankR_10886_15142_3321_ok (u : ℕ) : P3_7_1.BankOK (bankR_10886_15142_3321 u) :=
  bank_ok_fast 10886 15142 3321 u 39064802976595968 1455660819669337 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_11983_16663_3655 (u : ℕ) : P1_7.Bank := ⟨⟨11983, 16663, 3655, u⟩, 52095493754322944, 2134793647901587⟩
theorem bankR_11983_16663_3655_ok (u : ℕ) : P3_7_1.BankOK (bankR_11983_16663_3655 u) :=
  bank_ok_fast 11983 16663 3655 u 52095493754322944 2134793647901587 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_12500_17387_3850 (u : ℕ) : P1_7.Bank := ⟨⟨12500, 17387, 3850, u⟩, 59571798402662400, 2549337292562565⟩
theorem bankR_12500_17387_3850_ok (u : ℕ) : P3_7_1.BankOK (bankR_12500_17387_3850 u) :=
  bank_ok_fast 12500 17387 3850 u 59571798402662400 2549337292562565 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_13297_18494_4153 (u : ℕ) : P1_7.Bank := ⟨⟨13297, 18494, 4153, u⟩, 72469761122369536, 3298982300018041⟩
theorem bankR_13297_18494_4153_ok (u : ℕ) : P3_7_1.BankOK (bankR_13297_18494_4153 u) :=
  bank_ok_fast 13297 18494 4153 u 72469761122369536 3298982300018041 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_14000_19474_4312 (u : ℕ) : P1_7.Bank := ⟨⟨14000, 19474, 4312, u⟩, 83690711810048000, 4011596941753893⟩
theorem bankR_14000_19474_4312_ok (u : ℕ) : P3_7_1.BankOK (bankR_14000_19474_4312 u) :=
  bank_ok_fast 14000 19474 4312 u 83690711810048000 4011596941753893 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_14500_20169_4466 (u : ℕ) : P1_7.Bank := ⟨⟨14500, 20169, 4466, u⟩, 92980553572941824, 4615683932585509⟩
theorem bankR_14500_20169_4466_ok (u : ℕ) : P3_7_1.BankOK (bankR_14500_20169_4466 u) :=
  bank_ok_fast 14500 20169 4466 u 92980553572941824 4615683932585509 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_14872_20685_4537 (u : ℕ) : P1_7.Bank := ⟨⟨14872, 20685, 4537, u⟩, 99594947834150912, 5068815110180087⟩
theorem bankR_14872_20685_4537_ok (u : ℕ) : P3_7_1.BankOK (bankR_14872_20685_4537 u) :=
  bank_ok_fast 14872 20685 4537 u 99594947834150912 5068815110180087 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_14874_20685_4537 (u : ℕ) : P1_7.Bank := ⟨⟨14874, 20685, 4537, u⟩, 99624937888940032, 5068815110180087⟩
theorem bankR_14874_20685_4537_ok (u : ℕ) : P3_7_1.BankOK (bankR_14874_20685_4537 u) :=
  bank_ok_fast 14874 20685 4537 u 99624937888940032 5068815110180087 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_16366_22754_4991 (u : ℕ) : P1_7.Bank := ⟨⟨16366, 22754, 4991, u⟩, 132686505268215808, 7421851739929240⟩
theorem bankR_16366_22754_4991_ok (u : ℕ) : P3_7_1.BankOK (bankR_16366_22754_4991 u) :=
  bank_ok_fast 16366 22754 4991 u 132686505268215808 7421851739929240 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_16500_22951_5082 (u : ℕ) : P1_7.Bank := ⟨⟨16500, 22951, 5082, u⟩, 137000726014197760, 7738953877768147⟩
theorem bankR_16500_22951_5082_ok (u : ℕ) : P3_7_1.BankOK (bankR_16500_22951_5082 u) :=
  bank_ok_fast 16500 22951 5082 u 137000726014197760 7738953877768147 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_16514_22959_4959 (u : ℕ) : P1_7.Bank := ⟨⟨16514, 22959, 4959, u⟩, 134725000149073920, 7601059253253288⟩
theorem bankR_16514_22959_4959_ok (u : ℕ) : P3_7_1.BankOK (bankR_16514_22959_4959 u) :=
  bank_ok_fast 16514 22959 4959 u 134725000149073920 7601059253253288 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_18500_25733_5698 (u : ℕ) : P1_7.Bank := ⟨⟨18500, 25733, 5698, u⟩, 193095801136480256, 12229807537510894⟩
theorem bankR_18500_25733_5698_ok (u : ℕ) : P3_7_1.BankOK (bankR_18500_25733_5698 u) :=
  bank_ok_fast 18500 25733 5698 u 193095801136480256 12229807537510894 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_19945_27741_6229 (u : ℕ) : P1_7.Bank := ⟨⟨19945, 27741, 6229, u⟩, 244528207686533120, 16697560989166205⟩
theorem bankR_19945_27741_6229_ok (u : ℕ) : P3_7_1.BankOK (bankR_19945_27741_6229 u) :=
  bank_ok_fast 19945 27741 6229 u 244528207686533120 16697560989166205 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_21000_29211_6468 (u : ℕ) : P1_7.Bank := ⟨⟨21000, 29211, 6468, u⟩, 282424505488900096, 20305809478396639⟩
theorem bankR_21000_29211_6468_ok (u : ℕ) : P3_7_1.BankOK (bankR_21000_29211_6468 u) :=
  bank_ok_fast 21000 29211 6468 u 282424505488900096 20305809478396639 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_21443_29807_6538 (u : ℕ) : P1_7.Bank := ⟨⟨21443, 29807, 6538, u⟩, 298373907939328000, 21853148538536044⟩
theorem bankR_21443_29807_6538_ok (u : ℕ) : P3_7_1.BankOK (bankR_21443_29807_6538 u) :=
  bank_ok_fast 21443 29807 6538 u 298373907939328000 21853148538536044 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_21487_29879_6554 (u : ℕ) : P1_7.Bank := ⟨⟨21487, 29879, 6554, u⟩, 300304388272947200, 22065592170957173⟩
theorem bankR_21487_29879_6554_ok (u : ℕ) : P3_7_1.BankOK (bankR_21487_29879_6554 u) :=
  bank_ok_fast 21487 29879 6554 u 300304388272947200 22065592170957173 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_21787_30285_6643 (u : ℕ) : P1_7.Bank := ⟨⟨21787, 30285, 6643, u⟩, 312968522174038016, 23289338119682095⟩
theorem bankR_21787_30285_6643_ok (u : ℕ) : P3_7_1.BankOK (bankR_21787_30285_6643 u) :=
  bank_ok_fast 21787 30285 6643 u 312968522174038016 23289338119682095 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_22000_30536_6776 (u : ℕ) : P1_7.Bank := ⟨⟨22000, 30536, 6776, u⟩, 324719306886610944, 24288890115541889⟩
theorem bankR_22000_30536_6776_ok (u : ℕ) : P3_7_1.BankOK (bankR_22000_30536_6776 u) :=
  bank_ok_fast 22000 30536 6776 u 324719306886610944 24288890115541889 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_22000_30569_6776 (u : ℕ) : P1_7.Bank := ⟨⟨22000, 30569, 6776, u⟩, 324719306886610944, 24373549531714286⟩
theorem bankR_22000_30569_6776_ok (u : ℕ) : P3_7_1.BankOK (bankR_22000_30569_6776 u) :=
  bank_ok_fast 22000 30569 6776 u 324719306886610944 24373549531714286 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_23629_32867_7209 (u : ℕ) : P1_7.Bank := ⟨⟨23629, 32867, 7209, u⟩, 399426637248593920, 32304329414079368⟩
theorem bankR_23629_32867_7209_ok (u : ℕ) : P3_7_1.BankOK (bankR_23629_32867_7209 u) :=
  bank_ok_fast 23629 32867 7209 u 399426637248593920 32304329414079368 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_23635_32867_7209 (u : ℕ) : P1_7.Bank := ⟨⟨23635, 32867, 7209, u⟩, 399653761767178240, 32304329414079368⟩
theorem bankR_23635_32867_7209_ok (u : ℕ) : P3_7_1.BankOK (bankR_23635_32867_7209 u) :=
  bank_ok_fast 23635 32867 7209 u 399653761767178240 32304329414079368 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_23646_32867_7209 (u : ℕ) : P1_7.Bank := ⟨⟨23646, 32867, 7209, u⟩, 400070333438361600, 32304329414079368⟩
theorem bankR_23646_32867_7209_ok (u : ℕ) : P3_7_1.BankOK (bankR_23646_32867_7209 u) :=
  bank_ok_fast 23646 32867 7209 u 400070333438361600 32304329414079368 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_25000_34775_7700 (u : ℕ) : P1_7.Bank := ⟨⟨25000, 34775, 7700, u⟩, 476484685122764800, 40783389340180588⟩
theorem bankR_25000_34775_7700_ok (u : ℕ) : P3_7_1.BankOK (bankR_25000_34775_7700 u) :=
  bank_ok_fast 25000 34775 7700 u 476484685122764800 40783389340180588 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_26000_36153_7930 (u : ℕ) : P1_7.Bank := ⟨⟨26000, 36153, 7930, u⟩, 532003293522821120, 47293188339362755⟩
theorem bankR_26000_36153_7930_ok (u : ℕ) : P3_7_1.BankOK (bankR_26000_36153_7930 u) :=
  bank_ok_fast 26000 36153 7930 u 532003293522821120 47293188339362755 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_26770_37233_8167 (u : ℕ) : P1_7.Bank := ⟨⟨26770, 37233, 8167, u⟩, 580796663773265920, 53202844997699535⟩
theorem bankR_26770_37233_8167_ok (u : ℕ) : P3_7_1.BankOK (bankR_26770_37233_8167 u) :=
  bank_ok_fast 26770 37233 8167 u 580796663773265920 53202844997699535 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_26858_37349_8192 (u : ℕ) : P1_7.Bank := ⟨⟨26858, 37349, 8192, u⟩, 586442266996637696, 53866651880632352⟩
theorem bankR_26858_37349_8192_ok (u : ℕ) : P3_7_1.BankOK (bankR_26858_37349_8192 u) :=
  bank_ok_fast 26858 37349 8192 u 586442266996637696 53866651880632352 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_26859_37349_8192 (u : ℕ) : P1_7.Bank := ⟨⟨26859, 37349, 8192, u⟩, 586491156134100992, 53866651880632352⟩
theorem bankR_26859_37349_8192_ok (u : ℕ) : P3_7_1.BankOK (bankR_26859_37349_8192 u) :=
  bank_ok_fast 26859 37349 8192 u 586491156134100992 53866651880632352 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_26862_37349_8192 (u : ℕ) : P1_7.Bank := ⟨⟨26862, 37349, 8192, u⟩, 586637836432965632, 53866651880632352⟩
theorem bankR_26862_37349_8192_ok (u : ℕ) : P3_7_1.BankOK (bankR_26862_37349_8192 u) :=
  bank_ok_fast 26862 37349 8192 u 586637836432965632 53866651880632352 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_26865_37349_8192 (u : ℕ) : P1_7.Bank := ⟨⟨26865, 37349, 8192, u⟩, 586784536061542400, 53866651880632352⟩
theorem bankR_26865_37349_8192_ok (u : ℕ) : P3_7_1.BankOK (bankR_26865_37349_8192 u) :=
  bank_ok_fast 26865 37349 8192 u 586784536061542400 53866651880632352 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_27000_37557_8316 (u : ℕ) : P1_7.Bank := ⟨⟨27000, 37557, 8316, u⟩, 600225105745281024, 55484364837797684⟩
theorem bankR_27000_37557_8316_ok (u : ℕ) : P3_7_1.BankOK (bankR_27000_37557_8316 u) :=
  bank_ok_fast 27000 37557 8316 u 600225105745281024 55484364837797684 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_30000_41730_9240 (u : ℕ) : P1_7.Bank := ⟨⟨30000, 41730, 9240, u⟩, 823339702901800960, 84565054432815446⟩
theorem bankR_30000_41730_9240_ok (u : ℕ) : P3_7_1.BankOK (bankR_30000_41730_9240 u) :=
  bank_ok_fast 30000 41730 9240 u 823339702901800960 84565054432815446 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_31149_43325_9503 (u : ℕ) : P1_7.Bank := ⟨⟨31149, 43325, 9503, u⟩, 914960583575470080, 97533461516304642⟩
theorem bankR_31149_43325_9503_ok (u : ℕ) : P3_7_1.BankOK (bankR_31149_43325_9503 u) :=
  bank_ok_fast 31149 43325 9503 u 914960583575470080 97533461516304642 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_31156_43325_9503 (u : ℕ) : P1_7.Bank := ⟨⟨31156, 43325, 9503, u⟩, 915421023518588928, 97533461516304642⟩
theorem bankR_31156_43325_9503_ok (u : ℕ) : P3_7_1.BankOK (bankR_31156_43325_9503 u) :=
  bank_ok_fast 31156 43325 9503 u 915421023518588928 97533461516304642 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_34000_47294_10472 (u : ℕ) : P1_7.Bank := ⟨⟨34000, 47294, 10472, u⟩, 1198516534462382080, 139511936222289927⟩
theorem bankR_34000_47294_10472_ok (u : ℕ) : P3_7_1.BankOK (bankR_34000_47294_10472 u) :=
  bank_ok_fast 34000 47294 10472 u 1198516534462382080 139511936222289927 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_34678_48231_10830 (u : ℕ) : P1_7.Bank := ⟨⟨34678, 48231, 10830, u⟩, 1285104071133364224, 152552438939334488⟩
theorem bankR_34678_48231_10830_ok (u : ℕ) : P3_7_1.BankOK (bankR_34678_48231_10830 u) :=
  bank_ok_fast 34678 48231 10830 u 1285104071133364224 152552438939334488 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_37700_52422_11498 (u : ℕ) : P1_7.Bank := ⟨⟨37700, 52422, 11498, u⟩, 1621733246684102656, 209039637885717777⟩
theorem bankR_37700_52422_11498_ok (u : ℕ) : P3_7_1.BankOK (bankR_37700_52422_11498 u) :=
  bank_ok_fast 37700 52422 11498 u 1621733246684102656 209039637885717777 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_38671_53782_11797 (u : ℕ) : P1_7.Bank := ⟨⟨38671, 53782, 11797, u⟩, 1750613481349447680, 231601055839138295⟩
theorem bankR_38671_53782_11797_ok (u : ℕ) : P3_7_1.BankOK (bankR_38671_53782_11797 u) :=
  bank_ok_fast 38671 53782 11797 u 1750613481349447680 231601055839138295 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_40000_55520_12080 (u : ℕ) : P1_7.Bank := ⟨⟨40000, 55520, 12080, u⟩, 1922548880082206720, 261363985820695595⟩
theorem bankR_40000_55520_12080_ok (u : ℕ) : P3_7_1.BankOK (bankR_40000_55520_12080 u) :=
  bank_ok_fast 40000 55520 12080 u 1922548880082206720 261363985820695595 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_40000_55520_12320 (u : ℕ) : P1_7.Bank := ⟨⟨40000, 55520, 12320, u⟩, 1951543495470612480, 265401617133598088⟩
theorem bankR_40000_55520_12320_ok (u : ℕ) : P3_7_1.BankOK (bankR_40000_55520_12320 u) :=
  bank_ok_fast 40000 55520 12320 u 1951543495470612480 265401617133598088 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_42000_58422_12936 (u : ℕ) : P1_7.Bank := ⟨⟨42000, 58422, 12936, u⟩, 2259142881091518464, 324846554842022041⟩
theorem bankR_42000_58422_12936_ok (u : ℕ) : P3_7_1.BankOK (bankR_42000_58422_12936 u) :=
  bank_ok_fast 42000 58422 12936 u 2259142881091518464 324846554842022041 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_43360_60313_13354 (u : ℕ) : P1_7.Bank := ⟨⟨43360, 60313, 13354, u⟩, 2485652330985553920, 368974491783514060⟩
theorem bankR_43360_60313_13354_ok (u : ℕ) : P3_7_1.BankOK (bankR_43360_60313_13354 u) :=
  bank_ok_fast 43360 60313 13354 u 2485652330985553920 368974491783514060 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_43366_60289_13538 (u : ℕ) : P1_7.Bank := ⟨⟨43366, 60289, 13538, u⟩, 2512373928123957248, 372445341743821919⟩
theorem bankR_43366_60289_13538_ok (u : ℕ) : P3_7_1.BankOK (bankR_43366_60289_13538 u) :=
  bank_ok_fast 43366 60289 13538 u 2512373928123957248 372445341743821919 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_50000_69550_15400 (u : ℕ) : P1_7.Bank := ⟨⟨50000, 69550, 15400, u⟩, 3811518694267289600, 652455951083663571⟩
theorem bankR_50000_69550_15400_ok (u : ℕ) : P3_7_1.BankOK (bankR_50000_69550_15400 u) :=
  bank_ok_fast 50000 69550 15400 u 3811518694267289600 652455951083663571 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_50298_69935_15704 (u : ℕ) : P1_7.Bank := ⟨⟨50298, 69935, 15704, u⟩, 3920334575830302720, 674341275856978935⟩
theorem bankR_50298_69935_15704_ok (u : ℕ) : P3_7_1.BankOK (bankR_50298_69935_15704 u) :=
  bank_ok_fast 50298 69935 15704 u 3920334575830302720 674341275856978935 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_54000_75114_16632 (u : ℕ) : P1_7.Bank := ⟨⟨54000, 75114, 16632, u⟩, 4801382359011164160, 887651229973207290⟩
theorem bankR_54000_75114_16632_ok (u : ℕ) : P3_7_1.BankOK (bankR_54000_75114_16632 u) :=
  bank_ok_fast 54000 75114 16632 u 4801382359011164160 887651229973207290 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_56000_77896_17248 (u : ℕ) : P1_7.Bank := ⟨⟨56000, 77896, 17248, u⟩, 5354855329857273856, 1026638874026970126⟩
theorem bankR_56000_77896_17248_ok (u : ℕ) : P3_7_1.BankOK (bankR_56000_77896_17248 u) :=
  bank_ok_fast 56000 77896 17248 u 5354855329857273856 1026638874026970126 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_62429_86816_19494 (u : ℕ) : P1_7.Bank := ⟨⟨62429, 86816, 19494, u⟩, 7496593739175690240, 1601324023453800860⟩
theorem bankR_62429_86816_19494_ok (u : ℕ) : P3_7_1.BankOK (bankR_62429_86816_19494 u) :=
  bank_ok_fast 62429 86816 19494 u 7496593739175690240 1601324023453800860 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_70000_97370_21560 (u : ℕ) : P1_7.Bank := ⟨⟨70000, 97370, 21560, u⟩, 10458526015569264640, 2506388867171343361⟩
theorem bankR_70000_97370_21560_ok (u : ℕ) : P3_7_1.BankOK (bankR_70000_97370_21560 u) :=
  bank_ok_fast 70000 97370 21560 u 10458526015569264640 2506388867171343361 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_80000_111280_24640 (u : ℕ) : P1_7.Bank := ⟨⟨80000, 111280, 24640, u⟩, 15611429490587074560, 4275742953262453198⟩
theorem bankR_80000_111280_24640_ok (u : ℕ) : P3_7_1.BankOK (bankR_80000_111280_24640 u) :=
  bank_ok_fast 80000 111280 24640 u 15611429490587074560 4275742953262453198 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_86000_119626_26488 (u : ℕ) : P1_7.Bank := ⟨⟨86000, 119626, 26488, u⟩, 19393950465718747136, 5710092895525407340⟩
theorem bankR_86000_119626_26488_ok (u : ℕ) : P3_7_1.BankOK (bankR_86000_119626_26488 u) :=
  bank_ok_fast 86000 119626 26488 u 19393950465718747136 5710092895525407340 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_88000_122408_27104 (u : ℕ) : P1_7.Bank := ⟨⟨88000, 122408, 27104, u⟩, 20778701518243102720, 6260072584926762028⟩
theorem bankR_88000_122408_27104_ok (u : ℕ) : P3_7_1.BankOK (bankR_88000_122408_27104 u) :=
  bank_ok_fast 88000 122408 27104 u 20778701518243102720 6260072584926762028 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_95000_131860_28690 (u : ℕ) : P1_7.Bank := ⟨⟨95000, 131860, 28690, u⟩, 25753621101717749760, 8314997202743182380⟩
theorem bankR_95000_131860_28690_ok (u : ℕ) : P3_7_1.BankOK (bankR_95000_131860_28690 u) :=
  bank_ok_fast 95000 131860 28690 u 25753621101717749760 8314997202743182380 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_95000_131860_29260 (u : ℕ) : P1_7.Bank := ⟨⟨95000, 131860, 29260, u⟩, 26142041060543037440, 8443456498650589470⟩
theorem bankR_95000_131860_29260_ok (u : ℕ) : P3_7_1.BankOK (bankR_95000_131860_29260 u) :=
  bank_ok_fast 95000 131860 29260 u 26142041060543037440 8443456498650589470 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_95000_132003_29260 (u : ℕ) : P1_7.Bank := ⟨⟨95000, 132003, 29260, u⟩, 26142041060543037440, 8472990770036377210⟩
theorem bankR_95000_132003_29260_ok (u : ℕ) : P3_7_1.BankOK (bankR_95000_132003_29260 u) :=
  bank_ok_fast 95000 132003 29260 u 26142041060543037440 8472990770036377210 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_105000_146055_32340 (u : ℕ) : P1_7.Bank := ⟨⟨105000, 146055, 32340, u⟩, 35296734206673551360, 12688231194766166992⟩
theorem bankR_105000_146055_32340_ok (u : ℕ) : P3_7_1.BankOK (bankR_105000_146055_32340 u) :=
  bank_ok_fast 105000 146055 32340 u 35296734206673551360 12688231194766166992 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_110000_153010_33880 (u : ℕ) : P1_7.Bank := ⟨⟨110000, 153010, 33880, u⟩, 40582967288182865920, 15283171971532003101⟩
theorem bankR_110000_153010_33880_ok (u : ℕ) : P3_7_1.BankOK (bankR_110000_153010_33880 u) :=
  bank_ok_fast 110000 153010 33880 u 40582967288182865920 15283171971532003101 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_125000_173875_38500 (u : ℕ) : P1_7.Bank := ⟨⟨125000, 173875, 38500, u⟩, 59551616080871424000, 25484726041547708603⟩
theorem bankR_125000_173875_38500_ok (u : ℕ) : P3_7_1.BankOK (bankR_125000_173875_38500 u) :=
  bank_ok_fast 125000 173875 38500 u 59551616080871424000 25484726041547708603 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_135000_187785_41580 (u : ℕ) : P1_7.Bank := ⟨⟨135000, 187785, 41580, u⟩, 75017676161451294720, 34671565177406654923⟩
theorem bankR_135000_187785_41580_ok (u : ℕ) : P3_7_1.BankOK (bankR_135000_187785_41580 u) :=
  bank_ok_fast 135000 187785 41580 u 75017676161451294720 34671565177406654923 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_155000_215605_47740 (u : ℕ) : P1_7.Bank := ⟨⟨155000, 215605, 47740, u⟩, 113541712990854184960, 60250780343536845705⟩
theorem bankR_155000_215605_47740_ok (u : ℕ) : P3_7_1.BankOK (bankR_155000_215605_47740 u) :=
  bank_ok_fast 155000 215605 47740 u 113541712990854184960 60250780343536845705 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_190000_264290_58520 (u : ℕ) : P1_7.Bank := ⟨⟨190000, 264290, 58520, u⟩, 209131147834850017280, 136033913110988926157⟩
theorem bankR_190000_264290_58520_ok (u : ℕ) : P3_7_1.BankOK (bankR_190000_264290_58520 u) :=
  bank_ok_fast 190000 264290 58520 u 209131147834850017280 136033913110988926157 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_787_1093_240 (u : ℕ) : P1_7.Bank := ⟨⟨787, 1093, 240, u⟩, 14838817882112, 39836793979⟩
theorem bankR_787_1093_240_ok (u : ℕ) : P3_7_1.BankOK (bankR_787_1093_240 u) := bank_ok_fast 787 1093 240 u 14838817882112 39836793979 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_2719_3778_835 (u : ℕ) : P1_7.Bank := ⟨⟨2719, 3778, 835, u⟩, 612575839518720, 5684545152884⟩
theorem bankR_2719_3778_835_ok (u : ℕ) : P3_7_1.BankOK (bankR_2719_3778_835 u) := bank_ok_fast 2719 3778 835 u 612575839518720 5684545152884 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_2134_2965_661 (u : ℕ) : P1_7.Bank := ⟨⟨2134, 2965, 661, u⟩, 298228810252288, 2172328489006⟩
theorem bankR_2134_2965_661_ok (u : ℕ) : P3_7_1.BankOK (bankR_2134_2965_661 u) := bank_ok_fast 2134 2965 661 u 298228810252288 2172328489006 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_913_1269_278 (u : ℕ) : P1_7.Bank := ⟨⟨913, 1269, 278, u⟩, 23122024857600, 72178423604⟩
theorem bankR_913_1269_278_ok (u : ℕ) : P3_7_1.BankOK (bankR_913_1269_278 u) := bank_ok_fast 913 1269 278 u 23122024857600 72178423604 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_2727_3791_824 (u : ℕ) : P1_7.Bank := ⟨⟨2727, 3791, 824, u⟩, 610433105920000, 5688718041093⟩
theorem bankR_2727_3791_824_ok (u : ℕ) : P3_7_1.BankOK (bankR_2727_3791_824 u) := bank_ok_fast 2727 3791 824 u 610433105920000 5688718041093 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end Koala6978.Band78A1.Banks
