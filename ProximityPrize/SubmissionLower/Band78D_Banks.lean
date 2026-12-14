import ProximityPrize.SubmissionLower.Z6969Pack0558
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6978.Band78D.Banks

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
abbrev bankR_320_445_100 (u : ℕ) : P1_7.Bank := ⟨⟨320, 445, 100, u⟩, 1024907018240, 1126677677⟩
theorem bankR_320_445_100_ok (u : ℕ) : P3_7_1.BankOK (bankR_320_445_100 u) :=
  bank_ok_fast 320 445 100 u 1024907018240 1126677677 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_372_516_116 (u : ℕ) : P1_7.Bank := ⟨⟨372, 516, 116, u⟩, 1604289822720, 2032277818⟩
theorem bankR_372_516_116_ok (u : ℕ) : P3_7_1.BankOK (bankR_372_516_116 u) :=
  bank_ok_fast 372 516 116 u 1604289822720 2032277818 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_374_520_117 (u : ℕ) : P1_7.Bank := ⟨⟨374, 520, 117, u⟩, 1634143567872, 2097164652⟩
theorem bankR_374_520_117_ok (u : ℕ) : P3_7_1.BankOK (bankR_374_520_117 u) :=
  bank_ok_fast 374 520 117 u 1634143567872 2097164652 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_417_578_131 (u : ℕ) : P1_7.Bank := ⟨⟨417, 578, 131, u⟩, 2269322936320, 3214222420⟩
theorem bankR_417_578_131_ok (u : ℕ) : P3_7_1.BankOK (bankR_417_578_131 u) :=
  bank_ok_fast 417 578 131 u 2269322936320 3214222420 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_439_610_134 (u : ℕ) : P1_7.Bank := ⟨⟨439, 610, 134, u⟩, 2589610475520, 3889454229⟩
theorem bankR_439_610_134_ok (u : ℕ) : P3_7_1.BankOK (bankR_439_610_134 u) :=
  bank_ok_fast 439 610 134 u 2589610475520 3889454229 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_494_688_155 (u : ℕ) : P1_7.Bank := ⟨⟨494, 688, 155, u⟩, 3762870026240, 6408052943⟩
theorem bankR_494_688_155_ok (u : ℕ) : P3_7_1.BankOK (bankR_494_688_155 u) :=
  bank_ok_fast 494 688 155 u 3762870026240 6408052943 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_576_799_180 (u : ℕ) : P1_7.Bank := ⟨⟨576, 799, 180, u⟩, 5938884378624, 11636524327⟩
theorem bankR_576_799_180_ok (u : ℕ) : P3_7_1.BankOK (bankR_576_799_180 u) :=
  bank_ok_fast 576 799 180 u 5938884378624 11636524327 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_788_1093_240 (u : ℕ) : P1_7.Bank := ⟨⟨788, 1093, 240, u⟩, 14881019920384, 39836793979⟩
theorem bankR_788_1093_240_ok (u : ℕ) : P3_7_1.BankOK (bankR_788_1093_240 u) :=
  bank_ok_fast 788 1093 240 u 14881019920384 39836793979 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_913_1271_286 (u : ℕ) : P1_7.Bank := ⟨⟨913, 1271, 286, u⟩, 23623516815360, 74158673458⟩
theorem bankR_913_1271_286_ok (u : ℕ) : P3_7_1.BankOK (bankR_913_1271_286 u) :=
  bank_ok_fast 913 1271 286 u 23623516815360 74158673458 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2135_2961_660 (u : ℕ) : P1_7.Bank := ⟨⟨2135, 2961, 660, u⟩, 298199637032960, 2160362614004⟩
theorem bankR_2135_2961_660_ok (u : ℕ) : P3_7_1.BankOK (bankR_2135_2961_660 u) :=
  bank_ok_fast 2135 2961 660 u 298199637032960 2160362614004 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2710_3759_848 (u : ℕ) : P1_7.Bank := ⟨⟨2710, 3759, 848, u⟩, 615202765930496, 5660503064044⟩
theorem bankR_2710_3759_848_ok (u : ℕ) : P3_7_1.BankOK (bankR_2710_3759_848 u) :=
  bank_ok_fast 2710 3759 848 u 615202765930496 5660503064044 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2748_3831_861 (u : ℕ) : P1_7.Bank := ⟨⟨2748, 3831, 861, u⟩, 642057365094400, 6088767635595⟩
theorem bankR_2748_3831_861_ok (u : ℕ) : P3_7_1.BankOK (bankR_2748_3831_861 u) :=
  bank_ok_fast 2748 3831 861 u 642057365094400 6088767635595 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_22000_30536_6776 (u : ℕ) : P1_7.Bank := ⟨⟨22000, 30536, 6776, u⟩, 324719306886610944, 24288890115541889⟩
theorem bankR_22000_30536_6776_ok (u : ℕ) : P3_7_1.BankOK (bankR_22000_30536_6776 u) :=
  bank_ok_fast 22000 30536 6776 u 324719306886610944 24288890115541889 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end Koala6978.Band78D.Banks
