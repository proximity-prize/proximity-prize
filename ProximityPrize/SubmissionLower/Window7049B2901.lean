import ProximityPrize.SubmissionLower.Menu7049
import ProximityPrize.SubmissionLower.Main7049G1
import ProximityPrize.SubmissionLower.Main7049G10
import ProximityPrize.SubmissionLower.Main7049G11
import ProximityPrize.SubmissionLower.Main7049G12
import ProximityPrize.SubmissionLower.Main7049G13
import ProximityPrize.SubmissionLower.Main7049G14
import ProximityPrize.SubmissionLower.Main7049G15
import ProximityPrize.SubmissionLower.Main7049G16
import ProximityPrize.SubmissionLower.Main7049G17
import ProximityPrize.SubmissionLower.Main7049G18
import ProximityPrize.SubmissionLower.Main7049G19
import ProximityPrize.SubmissionLower.Main7049G2
import ProximityPrize.SubmissionLower.Main7049G20
import ProximityPrize.SubmissionLower.Main7049G21
import ProximityPrize.SubmissionLower.Main7049G22
import ProximityPrize.SubmissionLower.Main7049G23
import ProximityPrize.SubmissionLower.Main7049G24
import ProximityPrize.SubmissionLower.Main7049G25
import ProximityPrize.SubmissionLower.Main7049G3
import ProximityPrize.SubmissionLower.Main7049G4
import ProximityPrize.SubmissionLower.Main7049G5
import ProximityPrize.SubmissionLower.Main7049G6
import ProximityPrize.SubmissionLower.Main7049G7
import ProximityPrize.SubmissionLower.Main7049G8
import ProximityPrize.SubmissionLower.Main7049G9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank2901
def W0 : WindowCert := ⟨2901,3000,![⟨237,322,105,105,49,2,131576⟩, ⟨237,322,105,105,49,2,131576⟩, ⟨237,322,105,105,49,2,131576⟩, ⟨405,550,182,182,87,4,2527⟩, ⟨237,322,105,105,49,2,131576⟩, ⟨214,291,94,94,44,1,131576⟩, ⟨260,354,114,114,53,3,138781⟩, ⟨302,411,134,134,63,5,118469⟩, ⟨344,468,153,153,72,7,160260⟩, ⟨316,429,141,141,66,2,2398⟩],⟨50,68,21,21,9,2,100⟩,⟨50,68,21,21,9,2,100⟩,0,0,0,⟨50,234,76,76,36,2,100⟩,⟨50,234,76,76,36,2,100⟩,⟨50,234,76,76,36,2,100⟩,false⟩
private theorem valid3 : rowCheck 2901 3000 1 ⟨405,550,182,182,87,4,2527⟩ := ordinary (l:=1) (lo:=2901) (hi:=3000) dat405_550_182_87 sav550_182_87_4_2527 (by decide +kernel)
private theorem valid4 : rowCheck 2901 3000 1 ⟨237,322,105,105,49,2,131576⟩ := ordinary (l:=1) (lo:=2901) (hi:=3000) dat237_322_105_49 sav322_105_49_2_131576 (by decide +kernel)
private theorem valid5 : rowCheck 2901 3000 1 ⟨214,291,94,94,44,1,131576⟩ := ordinary (l:=1) (lo:=2901) (hi:=3000) dat214_291_94_44 sav291_94_44_1_131576 (by decide +kernel)
private theorem valid6 : rowCheck 2901 3000 1 ⟨260,354,114,114,53,3,138781⟩ := ordinary (l:=1) (lo:=2901) (hi:=3000) dat260_354_114_53 sav354_114_53_3_138781 (by decide +kernel)
private theorem valid7 : rowCheck 2901 3000 1 ⟨302,411,134,134,63,5,118469⟩ := ordinary (l:=1) (lo:=2901) (hi:=3000) dat302_411_134_63 sav411_134_63_5_118469 (by decide +kernel)
private theorem valid8 : rowCheck 2901 3000 1 ⟨344,468,153,153,72,7,160260⟩ := ordinary (l:=1) (lo:=2901) (hi:=3000) dat344_468_153_72 sav468_153_72_7_160260 (by decide +kernel)
private theorem valid9 : rowCheck 2901 3000 1 ⟨316,429,141,141,66,2,2398⟩ := ordinary (l:=1) (lo:=2901) (hi:=3000) dat316_429_141_66 sav429_141_66_2_2398 (by decide +kernel)
private theorem valid10 : rowCheck 2901 3000 2 ⟨50,68,21,21,9,2,100⟩ := ordinary (l:=2) (lo:=2901) (hi:=3000) dat50_68_21_9 sav68_21_9_2_100 (by decide +kernel)
theorem checked : windowCheck W0 := by
  refine ⟨by decide,by decide,by decide,?_,valid10⟩
  intro i
  fin_cases i
  · exact valid4
  · exact valid4
  · exact valid4
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8
  · exact valid9
theorem probe0 : Probe.ready W0 ⟨⟨170,231,74,74,35,77,155⟩,4⟩ := ⟨paired (lo:=2901) (hi:=3000) dat170_231_74_35 sav231_74_35_4_25000 sav231_74_35_77_155 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨157,213,69,69,33,71,143⟩,3⟩ := ⟨paired (lo:=2901) (hi:=3000) dat157_213_69_33 sav213_69_33_3_25000 sav213_69_33_71_143 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨144,196,63,63,29,65,131⟩,2⟩ := ⟨paired (lo:=2901) (hi:=3000) dat144_196_63_29 sav196_63_29_2_25000 sav196_63_29_65_131 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨170,232,74,74,34,77,155⟩,4⟩ := ⟨paired (lo:=2901) (hi:=3000) dat170_232_74_34 sav232_74_34_4_25000 sav232_74_34_77_155 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨172,234,75,75,34,55,167⟩,11⟩ := ⟨paired (lo:=2901) (hi:=3000) dat172_234_75_34 sav234_75_34_11_25000 sav234_75_34_55_167 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨143,194,62,62,29,46,140⟩,7⟩ := ⟨paired (lo:=2901) (hi:=3000) dat143_194_62_29 sav194_62_29_7_25000 sav194_62_29_46_140 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨120,164,51,51,24,40,122⟩,4⟩ := ⟨paired (lo:=2901) (hi:=3000) dat120_164_51_24 sav164_51_24_4_25000 sav164_51_24_40_122 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨170,232,73,73,34,48,195⟩,17⟩ := ⟨paired (lo:=2901) (hi:=3000) dat170_232_73_34 sav232_73_34_17_25000 sav232_73_34_48_195 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨127,173,55,55,26,34,139⟩,9⟩ := ⟨paired (lo:=2901) (hi:=3000) dat127_173_55_26 sav173_55_26_9_25000 sav173_55_26_34_139 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨106,145,44,44,20,29,119⟩,5⟩ := ⟨paired (lo:=2901) (hi:=3000) dat106_145_44_20 sav145_44_20_5_25000 sav145_44_20_29_119 (by decide +kernel),by decide +kernel⟩
theorem probe10 : Probe.ready W0 ⟨⟨172,234,73,73,34,41,209⟩,23⟩ := ⟨paired (lo:=2901) (hi:=3000) dat172_234_73_34 sav234_73_34_23_25000 sav234_73_34_41_209 (by decide +kernel),by decide +kernel⟩
theorem probe11 : Probe.ready W0 ⟨⟨134,183,57,57,26,30,154⟩,14⟩ := ⟨paired (lo:=2901) (hi:=3000) dat134_183_57_26 sav183_57_26_14_25000 sav183_57_26_30_154 (by decide +kernel),by decide +kernel⟩
theorem probe12 : Probe.ready W0 ⟨⟨102,139,43,43,19,24,124⟩,7⟩ := ⟨paired (lo:=2901) (hi:=3000) dat102_139_43_19 sav139_43_19_7_25000 sav139_43_19_24_124 (by decide +kernel),by decide +kernel⟩
theorem probe13 : Probe.ready W0 ⟨⟨170,232,73,73,33,35,215⟩,28⟩ := ⟨paired (lo:=2901) (hi:=3000) dat170_232_73_33 sav232_73_33_28_25000 sav232_73_33_35_215 (by decide +kernel),by decide +kernel⟩
theorem probe14 : Probe.ready W0 ⟨⟨132,180,56,56,25,26,161⟩,17⟩ := ⟨paired (lo:=2901) (hi:=3000) dat132_180_56_25 sav180_56_25_17_25000 sav180_56_25_26_161 (by decide +kernel),by decide +kernel⟩
theorem probe15 : Probe.ready W0 ⟨⟨101,137,43,43,20,20,125⟩,9⟩ := ⟨paired (lo:=2901) (hi:=3000) dat101_137_43_20 sav137_43_20_9_25000 sav137_43_20_20_125 (by decide +kernel),by decide +kernel⟩
theorem probe16 : Probe.ready W0 ⟨⟨115,157,49,49,21,21,153⟩,15⟩ := ⟨paired (lo:=2901) (hi:=3000) dat115_157_49_21 sav157_49_21_15_25000 sav157_49_21_21_153 (by decide +kernel),by decide +kernel⟩
theorem probe17 : Probe.ready W0 ⟨⟨103,141,42,42,19,19,139⟩,11⟩ := ⟨paired (lo:=2901) (hi:=3000) dat103_141_42_19 sav141_42_19_11_25000 sav141_42_19_19_139 (by decide +kernel),by decide +kernel⟩
theorem probe18 : Probe.ready W0 ⟨⟨95,130,39,39,17,18,132⟩,9⟩ := ⟨paired (lo:=2901) (hi:=3000) dat95_130_39_17 sav130_39_17_9_25000 sav130_39_17_18_132 (by decide +kernel),by decide +kernel⟩
theorem probe19 : Probe.ready W0 ⟨⟨172,234,74,74,33,30,216⟩,33⟩ := ⟨paired (lo:=2901) (hi:=3000) dat172_234_74_33 sav234_74_33_33_25000 sav234_74_33_30_216 (by decide +kernel),by decide +kernel⟩
theorem probe20 : Probe.ready W0 ⟨⟨109,149,45,45,20,17,161⟩,17⟩ := ⟨paired (lo:=2901) (hi:=3000) dat109_149_45_20 sav149_45_20_17_25000 sav149_45_20_17_161 (by decide +kernel),by decide +kernel⟩
theorem probe21 : Probe.ready W0 ⟨⟨99,135,42,42,19,15,143⟩,14⟩ := ⟨paired (lo:=2901) (hi:=3000) dat99_135_42_19 sav135_42_19_14_25000 sav135_42_19_15_143 (by decide +kernel),by decide +kernel⟩
theorem probe22 : Probe.ready W0 ⟨⟨90,123,38,38,17,14,134⟩,11⟩ := ⟨paired (lo:=2901) (hi:=3000) dat90_123_38_17 sav123_38_17_11_25000 sav123_38_17_14_134 (by decide +kernel),by decide +kernel⟩
theorem probe23 : Probe.ready W0 ⟨⟨170,232,72,72,32,27,251⟩,40⟩ := ⟨paired (lo:=2901) (hi:=3000) dat170_232_72_32 sav232_72_32_40_25000 sav232_72_32_27_251 (by decide +kernel),by decide +kernel⟩
theorem probe24 : Probe.ready W0 ⟨⟨102,139,42,42,17,13,153⟩,17⟩ := ⟨paired (lo:=2901) (hi:=3000) dat102_139_42_17 sav139_42_17_17_25000 sav139_42_17_13_153 (by decide +kernel),by decide +kernel⟩
theorem probe25 : Probe.ready W0 ⟨⟨92,126,38,38,17,12,142⟩,14⟩ := ⟨paired (lo:=2901) (hi:=3000) dat92_126_38_17 sav126_38_17_14_25000 sav126_38_17_12_142 (by decide +kernel),by decide +kernel⟩
theorem probe26 : Probe.ready W0 ⟨⟨91,124,37,37,15,10,142⟩,15⟩ := ⟨paired (lo:=2901) (hi:=3000) dat91_124_37_15 sav124_37_15_15_25000 sav124_37_15_10_142 (by decide +kernel),by decide +kernel⟩
theorem probe27 : Probe.ready W0 ⟨⟨85,116,35,35,15,8,134⟩,15⟩ := ⟨paired (lo:=2901) (hi:=3000) dat85_116_35_15 sav116_35_15_15_25000 sav116_35_15_8_134 (by decide +kernel),by decide +kernel⟩
theorem probe28 : Probe.ready W0 ⟨⟨82,112,34,34,15,8,134⟩,14⟩ := ⟨paired (lo:=2901) (hi:=3000) dat82_112_34_15 sav112_34_15_14_25000 sav112_34_15_8_134 (by decide +kernel),by decide +kernel⟩
theorem probe29 : Probe.ready W0 ⟨⟨76,104,31,31,13,7,143⟩,13⟩ := ⟨paired (lo:=2901) (hi:=3000) dat76_104_31_13 sav104_31_13_13_25000 sav104_31_13_7_143 (by decide +kernel),by decide +kernel⟩
theorem probe30 : Probe.ready W0 ⟨⟨77,105,31,31,14,6,146⟩,15⟩ := ⟨paired (lo:=2901) (hi:=3000) dat77_105_31_14 sav105_31_14_15_25000 sav105_31_14_6_146 (by decide +kernel),by decide +kernel⟩
theorem probe31 : Probe.ready W0 ⟨⟨74,101,30,30,13,5,143⟩,15⟩ := ⟨paired (lo:=2901) (hi:=3000) dat74_101_30_13 sav101_30_13_15_25000 sav101_30_13_5_143 (by decide +kernel),by decide +kernel⟩
theorem probe32 : Probe.ready W0 ⟨⟨72,99,29,29,13,5,143⟩,14⟩ := ⟨paired (lo:=2901) (hi:=3000) dat72_99_29_13 sav99_29_13_14_25000 sav99_29_13_5_143 (by decide +kernel),by decide +kernel⟩
theorem probe33 : Probe.ready W0 ⟨⟨73,100,30,30,13,5,161⟩,16⟩ := ⟨paired (lo:=2901) (hi:=3000) dat73_100_30_13 sav100_30_13_16_25000 sav100_30_13_5_161 (by decide +kernel),by decide +kernel⟩
end Bank2901

end Koala7049
