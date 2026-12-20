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
namespace Bank2341
def W0 : WindowCert := ⟨2341,2600,![⟨231,314,102,102,47,2,73058⟩, ⟨231,314,102,102,47,2,73058⟩, ⟨231,314,102,102,47,2,73058⟩, ⟨405,550,182,182,87,5,2312⟩, ⟨231,314,102,102,47,2,73058⟩, ⟨211,287,93,93,43,1,73058⟩, ⟨231,314,102,102,47,2,71270⟩, ⟨268,364,119,119,56,4,121108⟩, ⟨323,439,143,143,68,7,155735⟩, ⟨309,420,138,138,65,1,1599⟩],⟨64,87,27,27,12,3,120⟩,⟨64,87,27,27,12,3,120⟩,0,0,0,⟨64,251,80,80,36,3,120⟩,⟨64,251,80,80,36,3,120⟩,⟨64,251,80,80,36,3,120⟩,false⟩
private theorem valid3 : rowCheck 2341 2600 1 ⟨405,550,182,182,87,5,2312⟩ := ordinary (l:=1) (lo:=2341) (hi:=2600) dat405_550_182_87 sav550_182_87_5_2312 (by decide +kernel)
private theorem valid4 : rowCheck 2341 2600 1 ⟨231,314,102,102,47,2,73058⟩ := ordinary (l:=1) (lo:=2341) (hi:=2600) dat231_314_102_47 sav314_102_47_2_73058 (by decide +kernel)
private theorem valid5 : rowCheck 2341 2600 1 ⟨211,287,93,93,43,1,73058⟩ := ordinary (l:=1) (lo:=2341) (hi:=2600) dat211_287_93_43 sav287_93_43_1_73058 (by decide +kernel)
private theorem valid6 : rowCheck 2341 2600 1 ⟨231,314,102,102,47,2,71270⟩ := ordinary (l:=1) (lo:=2341) (hi:=2600) dat231_314_102_47 sav314_102_47_2_71270 (by decide +kernel)
private theorem valid7 : rowCheck 2341 2600 1 ⟨268,364,119,119,56,4,121108⟩ := ordinary (l:=1) (lo:=2341) (hi:=2600) dat268_364_119_56 sav364_119_56_4_121108 (by decide +kernel)
private theorem valid8 : rowCheck 2341 2600 1 ⟨323,439,143,143,68,7,155735⟩ := ordinary (l:=1) (lo:=2341) (hi:=2600) dat323_439_143_68 sav439_143_68_7_155735 (by decide +kernel)
private theorem valid9 : rowCheck 2341 2600 1 ⟨309,420,138,138,65,1,1599⟩ := ordinary (l:=1) (lo:=2341) (hi:=2600) dat309_420_138_65 sav420_138_65_1_1599 (by decide +kernel)
private theorem valid10 : rowCheck 2341 2600 2 ⟨64,87,27,27,12,3,120⟩ := ordinary (l:=2) (lo:=2341) (hi:=2600) dat64_87_27_12 sav87_27_12_3_120 (by decide +kernel)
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
theorem probe0 : Probe.ready W0 ⟨⟨173,236,75,75,36,80,161⟩,4⟩ := ⟨paired (lo:=2341) (hi:=2600) dat173_236_75_36 sav236_75_36_4_25000 sav236_75_36_80_161 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨150,204,66,66,31,66,133⟩,2⟩ := ⟨paired (lo:=2341) (hi:=2600) dat150_204_66_31 sav204_66_31_2_25000 sav204_66_31_66_133 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨172,234,76,76,35,76,153⟩,4⟩ := ⟨paired (lo:=2341) (hi:=2600) dat172_234_76_35 sav234_76_35_4_25000 sav234_76_35_76_153 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨181,247,78,78,36,61,185⟩,12⟩ := ⟨paired (lo:=2341) (hi:=2600) dat181_247_78_36 sav247_78_36_12_25000 sav247_78_36_61_185 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨148,202,64,64,29,48,146⟩,7⟩ := ⟨paired (lo:=2341) (hi:=2600) dat148_202_64_29 sav202_64_29_7_25000 sav202_64_29_48_146 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨126,172,55,55,25,41,125⟩,4⟩ := ⟨paired (lo:=2341) (hi:=2600) dat126_172_55_25 sav172_55_25_4_25000 sav172_55_25_41_125 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨182,248,78,78,36,52,211⟩,19⟩ := ⟨paired (lo:=2341) (hi:=2600) dat182_248_78_36 sav248_78_36_19_25000 sav248_78_36_52_211 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨134,183,57,57,27,37,151⟩,9⟩ := ⟨paired (lo:=2341) (hi:=2600) dat134_183_57_27 sav183_57_27_9_25000 sav183_57_27_37_151 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨112,152,48,48,22,30,123⟩,5⟩ := ⟨paired (lo:=2341) (hi:=2600) dat112_152_48_22 sav152_48_22_5_25000 sav152_48_22_30_123 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨184,251,79,79,36,43,219⟩,26⟩ := ⟨paired (lo:=2341) (hi:=2600) dat184_251_79_36 sav251_79_36_26_25000 sav251_79_36_43_219 (by decide +kernel),by decide +kernel⟩
theorem probe10 : Probe.ready W0 ⟨⟨140,191,59,59,27,33,169⟩,14⟩ := ⟨paired (lo:=2341) (hi:=2600) dat140_191_59_27 sav191_59_27_14_25000 sav191_59_27_33_169 (by decide +kernel),by decide +kernel⟩
theorem probe11 : Probe.ready W0 ⟨⟨109,148,47,47,21,24,124⟩,7⟩ := ⟨paired (lo:=2341) (hi:=2600) dat109_148_47_21 sav148_47_21_7_25000 sav148_47_21_24_124 (by decide +kernel),by decide +kernel⟩
theorem probe12 : Probe.ready W0 ⟨⟨182,248,78,78,36,39,239⟩,31⟩ := ⟨paired (lo:=2341) (hi:=2600) dat182_248_78_36 sav248_78_36_31_25000 sav248_78_36_39_239 (by decide +kernel),by decide +kernel⟩
theorem probe13 : Probe.ready W0 ⟨⟨138,188,58,58,27,29,179⟩,17⟩ := ⟨paired (lo:=2341) (hi:=2600) dat138_188_58_27 sav188_58_27_17_25000 sav188_58_27_29_179 (by decide +kernel),by decide +kernel⟩
theorem probe14 : Probe.ready W0 ⟨⟨108,147,46,46,21,21,131⟩,9⟩ := ⟨paired (lo:=2341) (hi:=2600) dat108_147_46_21 sav147_46_21_9_25000 sav147_46_21_21_131 (by decide +kernel),by decide +kernel⟩
theorem probe15 : Probe.ready W0 ⟨⟨182,248,78,78,35,38,233⟩,31⟩ := ⟨paired (lo:=2341) (hi:=2600) dat182_248_78_35 sav248_78_35_31_25000 sav248_78_35_38_233 (by decide +kernel),by decide +kernel⟩
theorem probe16 : Probe.ready W0 ⟨⟨105,143,44,44,20,19,139⟩,10⟩ := ⟨paired (lo:=2341) (hi:=2600) dat105_143_44_20 sav143_44_20_10_25000 sav143_44_20_19_139 (by decide +kernel),by decide +kernel⟩
theorem probe17 : Probe.ready W0 ⟨⟨101,137,43,43,20,18,132⟩,9⟩ := ⟨paired (lo:=2341) (hi:=2600) dat101_137_43_20 sav137_43_20_9_25000 sav137_43_20_18_132 (by decide +kernel),by decide +kernel⟩
theorem probe18 : Probe.ready W0 ⟨⟨93,127,40,40,18,17,125⟩,7⟩ := ⟨paired (lo:=2341) (hi:=2600) dat93_127_40_18 sav127_40_18_7_25000 sav127_40_18_17_125 (by decide +kernel),by decide +kernel⟩
theorem probe19 : Probe.ready W0 ⟨⟨184,251,80,80,36,34,244⟩,37⟩ := ⟨paired (lo:=2341) (hi:=2600) dat184_251_80_36 sav251_80_36_37_25000 sav251_80_36_34_244 (by decide +kernel),by decide +kernel⟩
theorem probe20 : Probe.ready W0 ⟨⟨126,172,53,53,24,21,175⟩,19⟩ := ⟨paired (lo:=2341) (hi:=2600) dat126_172_53_24 sav172_53_24_19_25000 sav172_53_24_21_175 (by decide +kernel),by decide +kernel⟩
theorem probe21 : Probe.ready W0 ⟨⟨111,152,47,47,22,19,159⟩,14⟩ := ⟨paired (lo:=2341) (hi:=2600) dat111_152_47_22 sav152_47_22_14_25000 sav152_47_22_19_159 (by decide +kernel),by decide +kernel⟩
theorem probe22 : Probe.ready W0 ⟨⟨102,139,43,43,20,17,143⟩,11⟩ := ⟨paired (lo:=2341) (hi:=2600) dat102_139_43_20 sav139_43_20_11_25000 sav139_43_20_17_143 (by decide +kernel),by decide +kernel⟩
theorem probe23 : Probe.ready W0 ⟨⟨184,251,78,78,36,31,255⟩,41⟩ := ⟨paired (lo:=2341) (hi:=2600) dat184_251_78_36 sav251_78_36_41_25000 sav251_78_36_31_255 (by decide +kernel),by decide +kernel⟩
theorem probe24 : Probe.ready W0 ⟨⟨120,163,51,51,23,17,179⟩,21⟩ := ⟨paired (lo:=2341) (hi:=2600) dat120_163_51_23 sav163_51_23_21_25000 sav163_51_23_17_179 (by decide +kernel),by decide +kernel⟩
theorem probe25 : Probe.ready W0 ⟨⟨111,151,46,46,21,16,169⟩,17⟩ := ⟨paired (lo:=2341) (hi:=2600) dat111_151_46_21 sav151_46_21_17_25000 sav151_46_21_16_169 (by decide +kernel),by decide +kernel⟩
theorem probe26 : Probe.ready W0 ⟨⟨102,139,43,43,19,14,149⟩,14⟩ := ⟨paired (lo:=2341) (hi:=2600) dat102_139_43_19 sav139_43_19_14_25000 sav139_43_19_14_149 (by decide +kernel),by decide +kernel⟩
theorem probe27 : Probe.ready W0 ⟨⟨183,250,78,78,35,24,249⟩,48⟩ := ⟨paired (lo:=2341) (hi:=2600) dat183_250_78_35 sav250_78_35_48_25000 sav250_78_35_24_249 (by decide +kernel),by decide +kernel⟩
theorem probe28 : Probe.ready W0 ⟨⟨111,152,46,46,20,14,179⟩,20⟩ := ⟨paired (lo:=2341) (hi:=2600) dat111_152_46_20 sav152_46_20_20_25000 sav152_46_20_14_179 (by decide +kernel),by decide +kernel⟩
theorem probe29 : Probe.ready W0 ⟨⟨103,141,43,43,20,13,167⟩,17⟩ := ⟨paired (lo:=2341) (hi:=2600) dat103_141_43_20 sav141_43_20_17_25000 sav141_43_20_13_167 (by decide +kernel),by decide +kernel⟩
theorem probe30 : Probe.ready W0 ⟨⟨96,131,40,40,18,12,155⟩,14⟩ := ⟨paired (lo:=2341) (hi:=2600) dat96_131_40_18 sav131_40_18_14_25000 sav131_40_18_12_155 (by decide +kernel),by decide +kernel⟩
theorem probe31 : Probe.ready W0 ⟨⟨104,142,43,43,18,12,168⟩,18⟩ := ⟨paired (lo:=2341) (hi:=2600) dat104_142_43_18 sav142_43_18_18_25000 sav142_43_18_12_168 (by decide +kernel),by decide +kernel⟩
theorem probe32 : Probe.ready W0 ⟨⟨95,130,39,39,18,9,169⟩,18⟩ := ⟨paired (lo:=2341) (hi:=2600) dat95_130_39_18 sav130_39_18_18_25000 sav130_39_18_9_169 (by decide +kernel),by decide +kernel⟩
theorem probe33 : Probe.ready W0 ⟨⟨86,117,36,36,16,7,159⟩,16⟩ := ⟨paired (lo:=2341) (hi:=2600) dat86_117_36_16 sav117_36_16_16_25000 sav117_36_16_7_159 (by decide +kernel),by decide +kernel⟩
theorem probe34 : Probe.ready W0 ⟨⟨87,119,36,36,16,6,160⟩,18⟩ := ⟨paired (lo:=2341) (hi:=2600) dat87_119_36_16 sav119_36_16_18_25000 sav119_36_16_6_160 (by decide +kernel),by decide +kernel⟩
theorem probe35 : Probe.ready W0 ⟨⟨86,117,35,35,16,6,160⟩,17⟩ := ⟨paired (lo:=2341) (hi:=2600) dat86_117_35_16 sav117_35_16_17_25000 sav117_35_16_6_160 (by decide +kernel),by decide +kernel⟩
theorem probe36 : Probe.ready W0 ⟨⟨79,108,32,32,14,5,161⟩,15⟩ := ⟨paired (lo:=2341) (hi:=2600) dat79_108_32_14 sav108_32_14_15_25000 sav108_32_14_5_161 (by decide +kernel),by decide +kernel⟩
theorem probe37 : Probe.ready W0 ⟨⟨76,104,32,32,14,5,158⟩,14⟩ := ⟨paired (lo:=2341) (hi:=2600) dat76_104_32_14 sav104_32_14_14_25000 sav104_32_14_5_158 (by decide +kernel),by decide +kernel⟩
end Bank2341

end Koala7049
