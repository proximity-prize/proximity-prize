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
namespace Bank3001
def W0 : WindowCert := ⟨3001,3100,![⟨239,325,105,105,49,2,99580⟩, ⟨239,325,105,105,49,2,99580⟩, ⟨239,325,105,105,49,2,99580⟩, ⟨405,550,182,182,87,4,2677⟩, ⟨239,325,105,105,49,2,99580⟩, ⟨215,292,95,95,44,1,86714⟩, ⟨261,355,116,116,54,3,100034⟩, ⟨306,416,135,135,64,5,237010⟩, ⟨350,476,155,155,73,7,169427⟩, ⟨325,441,145,145,68,2,2402⟩],⟨50,68,21,21,10,2,95⟩,⟨50,68,21,21,10,2,95⟩,0,0,0,⟨50,234,76,76,36,2,95⟩,⟨50,234,76,76,36,2,95⟩,⟨50,234,76,76,36,2,95⟩,false⟩
private theorem valid3 : rowCheck 3001 3100 1 ⟨405,550,182,182,87,4,2677⟩ := ordinary (l:=1) (lo:=3001) (hi:=3100) dat405_550_182_87 sav550_182_87_4_2677 (by decide +kernel)
private theorem valid4 : rowCheck 3001 3100 1 ⟨239,325,105,105,49,2,99580⟩ := ordinary (l:=1) (lo:=3001) (hi:=3100) dat239_325_105_49 sav325_105_49_2_99580 (by decide +kernel)
private theorem valid5 : rowCheck 3001 3100 1 ⟨215,292,95,95,44,1,86714⟩ := ordinary (l:=1) (lo:=3001) (hi:=3100) dat215_292_95_44 sav292_95_44_1_86714 (by decide +kernel)
private theorem valid6 : rowCheck 3001 3100 1 ⟨261,355,116,116,54,3,100034⟩ := ordinary (l:=1) (lo:=3001) (hi:=3100) dat261_355_116_54 sav355_116_54_3_100034 (by decide +kernel)
private theorem valid7 : rowCheck 3001 3100 1 ⟨306,416,135,135,64,5,237010⟩ := ordinary (l:=1) (lo:=3001) (hi:=3100) dat306_416_135_64 sav416_135_64_5_237010 (by decide +kernel)
private theorem valid8 : rowCheck 3001 3100 1 ⟨350,476,155,155,73,7,169427⟩ := ordinary (l:=1) (lo:=3001) (hi:=3100) dat350_476_155_73 sav476_155_73_7_169427 (by decide +kernel)
private theorem valid9 : rowCheck 3001 3100 1 ⟨325,441,145,145,68,2,2402⟩ := ordinary (l:=1) (lo:=3001) (hi:=3100) dat325_441_145_68 sav441_145_68_2_2402 (by decide +kernel)
private theorem valid10 : rowCheck 3001 3100 2 ⟨50,68,21,21,10,2,95⟩ := ordinary (l:=2) (lo:=3001) (hi:=3100) dat50_68_21_10 sav68_21_10_2_95 (by decide +kernel)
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
theorem probe0 : Probe.ready W0 ⟨⟨169,230,74,74,34,77,155⟩,4⟩ := ⟨paired (lo:=3001) (hi:=3100) dat169_230_74_34 sav230_74_34_4_25000 sav230_74_34_77_155 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨157,214,68,68,32,73,147⟩,3⟩ := ⟨paired (lo:=3001) (hi:=3100) dat157_214_68_32 sav214_68_32_3_25000 sav214_68_32_73_147 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨145,198,62,62,29,67,135⟩,2⟩ := ⟨paired (lo:=3001) (hi:=3100) dat145_198_62_29 sav198_62_29_2_25000 sav198_62_29_67_135 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨172,234,75,75,34,60,182⟩,11⟩ := ⟨paired (lo:=3001) (hi:=3100) dat172_234_75_34 sav234_75_34_11_25000 sav234_75_34_60_182 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨143,195,61,61,28,48,146⟩,7⟩ := ⟨paired (lo:=3001) (hi:=3100) dat143_195_61_28 sav195_61_28_7_25000 sav195_61_28_48_146 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨118,161,51,51,23,38,116⟩,4⟩ := ⟨paired (lo:=3001) (hi:=3100) dat118_161_51_23 sav161_51_23_4_25000 sav161_51_23_38_116 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨171,233,75,75,35,55,167⟩,11⟩ := ⟨paired (lo:=3001) (hi:=3100) dat171_233_75_35 sav233_75_35_11_25000 sav233_75_35_55_167 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨170,231,73,73,34,46,187⟩,17⟩ := ⟨paired (lo:=3001) (hi:=3100) dat170_231_73_34 sav231_73_34_17_25000 sav231_73_34_46_187 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨127,173,54,54,25,34,139⟩,9⟩ := ⟨paired (lo:=3001) (hi:=3100) dat127_173_54_25 sav173_54_25_9_25000 sav173_54_25_34_139 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨103,140,44,44,20,27,111⟩,5⟩ := ⟨paired (lo:=3001) (hi:=3100) dat103_140_44_20 sav140_44_20_5_25000 sav140_44_20_27_111 (by decide +kernel),by decide +kernel⟩
theorem probe10 : Probe.ready W0 ⟨⟨170,232,73,73,33,44,179⟩,17⟩ := ⟨paired (lo:=3001) (hi:=3100) dat170_232_73_33 sav232_73_33_17_25000 sav232_73_33_44_179 (by decide +kernel),by decide +kernel⟩
theorem probe11 : Probe.ready W0 ⟨⟨171,233,73,73,33,40,204⟩,23⟩ := ⟨paired (lo:=3001) (hi:=3100) dat171_233_73_33 sav233_73_33_23_25000 sav233_73_33_40_204 (by decide +kernel),by decide +kernel⟩
theorem probe12 : Probe.ready W0 ⟨⟨135,184,56,56,26,32,164⟩,14⟩ := ⟨paired (lo:=3001) (hi:=3100) dat135_184_56_26 sav184_56_26_14_25000 sav184_56_26_32_164 (by decide +kernel),by decide +kernel⟩
theorem probe13 : Probe.ready W0 ⟨⟨100,136,43,43,20,23,119⟩,7⟩ := ⟨paired (lo:=3001) (hi:=3100) dat100_136_43_20 sav136_43_20_7_25000 sav136_43_20_23_119 (by decide +kernel),by decide +kernel⟩
theorem probe14 : Probe.ready W0 ⟨⟨164,224,69,69,32,34,209⟩,26⟩ := ⟨paired (lo:=3001) (hi:=3100) dat164_224_69_32 sav224_69_32_26_25000 sav224_69_32_34_209 (by decide +kernel),by decide +kernel⟩
theorem probe15 : Probe.ready W0 ⟨⟨131,178,56,56,25,27,167⟩,17⟩ := ⟨paired (lo:=3001) (hi:=3100) dat131_178_56_25 sav178_56_25_17_25000 sav178_56_25_27_167 (by decide +kernel),by decide +kernel⟩
theorem probe16 : Probe.ready W0 ⟨⟨100,137,42,42,19,20,125⟩,9⟩ := ⟨paired (lo:=3001) (hi:=3100) dat100_137_42_19 sav137_42_19_9_25000 sav137_42_19_20_125 (by decide +kernel),by decide +kernel⟩
theorem probe17 : Probe.ready W0 ⟨⟨171,234,72,72,33,36,221⟩,28⟩ := ⟨paired (lo:=3001) (hi:=3100) dat171_234_72_33 sav234_72_33_28_25000 sav234_72_33_36_221 (by decide +kernel),by decide +kernel⟩
theorem probe18 : Probe.ready W0 ⟨⟨114,156,48,48,21,21,153⟩,15⟩ := ⟨paired (lo:=3001) (hi:=3100) dat114_156_48_21 sav156_48_21_15_25000 sav156_48_21_21_153 (by decide +kernel),by decide +kernel⟩
theorem probe19 : Probe.ready W0 ⟨⟨100,137,42,42,19,17,125⟩,11⟩ := ⟨paired (lo:=3001) (hi:=3100) dat100_137_42_19 sav137_42_19_11_25000 sav137_42_19_17_125 (by decide +kernel),by decide +kernel⟩
theorem probe20 : Probe.ready W0 ⟨⟨92,126,39,39,18,17,125⟩,9⟩ := ⟨paired (lo:=3001) (hi:=3100) dat92_126_39_18 sav126_39_18_9_25000 sav126_39_18_17_125 (by decide +kernel),by decide +kernel⟩
theorem probe21 : Probe.ready W0 ⟨⟨172,234,73,73,33,32,230⟩,33⟩ := ⟨paired (lo:=3001) (hi:=3100) dat172_234_73_33 sav234_73_33_33_25000 sav234_73_33_32_230 (by decide +kernel),by decide +kernel⟩
theorem probe22 : Probe.ready W0 ⟨⟨110,150,46,46,21,17,161⟩,18⟩ := ⟨paired (lo:=3001) (hi:=3100) dat110_150_46_21 sav150_46_21_18_25000 sav150_46_21_17_161 (by decide +kernel),by decide +kernel⟩
theorem probe23 : Probe.ready W0 ⟨⟨99,135,41,41,18,15,143⟩,14⟩ := ⟨paired (lo:=3001) (hi:=3100) dat99_135_41_18 sav135_41_18_14_25000 sav135_41_18_15_143 (by decide +kernel),by decide +kernel⟩
theorem probe24 : Probe.ready W0 ⟨⟨90,123,37,37,17,14,134⟩,11⟩ := ⟨paired (lo:=3001) (hi:=3100) dat90_123_37_17 sav123_37_17_11_25000 sav123_37_17_14_134 (by decide +kernel),by decide +kernel⟩
theorem probe25 : Probe.ready W0 ⟨⟨169,231,72,72,33,26,242⟩,40⟩ := ⟨paired (lo:=3001) (hi:=3100) dat169_231_72_33 sav231_72_33_40_25000 sav231_72_33_26_242 (by decide +kernel),by decide +kernel⟩
theorem probe26 : Probe.ready W0 ⟨⟨101,138,41,41,17,14,164⟩,17⟩ := ⟨paired (lo:=3001) (hi:=3100) dat101_138_41_17 sav138_41_17_17_25000 sav138_41_17_14_164 (by decide +kernel),by decide +kernel⟩
theorem probe27 : Probe.ready W0 ⟨⟨90,123,38,38,17,12,142⟩,14⟩ := ⟨paired (lo:=3001) (hi:=3100) dat90_123_38_17 sav123_38_17_14_25000 sav123_38_17_12_142 (by decide +kernel),by decide +kernel⟩
theorem probe28 : Probe.ready W0 ⟨⟨88,120,36,36,14,10,142⟩,14⟩ := ⟨paired (lo:=3001) (hi:=3100) dat88_120_36_14 sav120_36_14_14_25000 sav120_36_14_10_142 (by decide +kernel),by decide +kernel⟩
theorem probe29 : Probe.ready W0 ⟨⟨78,107,32,32,13,7,127⟩,13⟩ := ⟨paired (lo:=3001) (hi:=3100) dat78_107_32_13 sav107_32_13_13_25000 sav107_32_13_7_127 (by decide +kernel),by decide +kernel⟩
theorem probe30 : Probe.ready W0 ⟨⟨73,100,30,30,13,6,132⟩,13⟩ := ⟨paired (lo:=3001) (hi:=3100) dat73_100_30_13 sav100_30_13_13_25000 sav100_30_13_6_132 (by decide +kernel),by decide +kernel⟩
theorem probe31 : Probe.ready W0 ⟨⟨71,97,29,29,13,5,125⟩,13⟩ := ⟨paired (lo:=3001) (hi:=3100) dat71_97_29_13 sav97_29_13_13_25000 sav97_29_13_5_125 (by decide +kernel),by decide +kernel⟩
theorem probe32 : Probe.ready W0 ⟨⟨69,94,28,28,12,5,143⟩,13⟩ := ⟨paired (lo:=3001) (hi:=3100) dat69_94_28_12 sav94_28_12_13_25000 sav94_28_12_5_143 (by decide +kernel),by decide +kernel⟩
theorem probe33 : Probe.ready W0 ⟨⟨69,94,28,28,12,5,161⟩,14⟩ := ⟨paired (lo:=3001) (hi:=3100) dat69_94_28_12 sav94_28_12_14_25000 sav94_28_12_5_161 (by decide +kernel),by decide +kernel⟩
end Bank3001

end Koala7049
