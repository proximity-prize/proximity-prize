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
namespace Bank2031
def W0 : WindowCert := ⟨2031,2340,![⟨226,307,100,100,47,2,101416⟩, ⟨226,307,100,100,47,2,101416⟩, ⟨226,307,100,100,47,2,101416⟩, ⟨405,550,182,182,87,6,2207⟩, ⟨226,307,100,100,47,2,101416⟩, ⟨209,284,92,92,43,1,65795⟩, ⟨309,420,137,137,65,7,126197⟩, ⟨325,442,144,144,68,8,131227⟩, ⟨325,442,144,144,68,8,131227⟩, ⟨282,383,126,126,60,1,1600⟩],⟨69,94,29,29,13,3,128⟩,⟨69,94,29,29,13,3,128⟩,0,0,0,⟨69,251,80,80,36,3,128⟩,⟨69,251,80,80,36,3,128⟩,⟨69,251,80,80,36,3,128⟩,false⟩
private theorem valid3 : rowCheck 2031 2340 1 ⟨405,550,182,182,87,6,2207⟩ := ordinary (l:=1) (lo:=2031) (hi:=2340) dat405_550_182_87 sav550_182_87_6_2207 (by decide +kernel)
private theorem valid4 : rowCheck 2031 2340 1 ⟨226,307,100,100,47,2,101416⟩ := ordinary (l:=1) (lo:=2031) (hi:=2340) dat226_307_100_47 sav307_100_47_2_101416 (by decide +kernel)
private theorem valid5 : rowCheck 2031 2340 1 ⟨209,284,92,92,43,1,65795⟩ := ordinary (l:=1) (lo:=2031) (hi:=2340) dat209_284_92_43 sav284_92_43_1_65795 (by decide +kernel)
private theorem valid6 : rowCheck 2031 2340 1 ⟨309,420,137,137,65,7,126197⟩ := ordinary (l:=1) (lo:=2031) (hi:=2340) dat309_420_137_65 sav420_137_65_7_126197 (by decide +kernel)
private theorem valid7 : rowCheck 2031 2340 1 ⟨325,442,144,144,68,8,131227⟩ := ordinary (l:=1) (lo:=2031) (hi:=2340) dat325_442_144_68 sav442_144_68_8_131227 (by decide +kernel)
private theorem valid8 : rowCheck 2031 2340 1 ⟨325,442,144,144,68,8,131227⟩ := ordinary (l:=1) (lo:=2031) (hi:=2340) dat325_442_144_68 sav442_144_68_8_131227 (by decide +kernel)
private theorem valid9 : rowCheck 2031 2340 1 ⟨282,383,126,126,60,1,1600⟩ := ordinary (l:=1) (lo:=2031) (hi:=2340) dat282_383_126_60 sav383_126_60_1_1600 (by decide +kernel)
private theorem valid10 : rowCheck 2031 2340 2 ⟨69,94,29,29,13,3,128⟩ := ordinary (l:=2) (lo:=2031) (hi:=2340) dat69_94_29_13 sav94_29_13_3_128 (by decide +kernel)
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
theorem probe0 : Probe.ready W0 ⟨⟨174,237,76,76,36,78,157⟩,4⟩ := ⟨paired (lo:=2031) (hi:=2340) dat174_237_76_36 sav237_76_36_4_25000 sav237_76_36_78_157 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨164,223,72,72,34,72,145⟩,3⟩ := ⟨paired (lo:=2031) (hi:=2340) dat164_223_72_34 sav223_72_34_3_25000 sav223_72_34_72_145 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨155,211,67,67,31,72,145⟩,2⟩ := ⟨paired (lo:=2031) (hi:=2340) dat155_211_67_31 sav211_67_31_2_25000 sav211_67_31_72_145 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨176,240,76,76,35,59,179⟩,11⟩ := ⟨paired (lo:=2031) (hi:=2340) dat176_240_76_35 sav240_76_35_11_25000 sav240_76_35_59_179 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨138,188,60,60,27,45,137⟩,5⟩ := ⟨paired (lo:=2031) (hi:=2340) dat138_188_60_27 sav188_60_27_5_25000 sav188_60_27_45_137 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨124,169,54,54,25,42,128⟩,3⟩ := ⟨paired (lo:=2031) (hi:=2340) dat124_169_54_25 sav169_54_25_3_25000 sav169_54_25_42_128 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨182,248,79,79,36,47,191⟩,19⟩ := ⟨paired (lo:=2031) (hi:=2340) dat182_248_79_36 sav248_79_36_19_25000 sav248_79_36_47_191 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨138,188,59,59,27,36,147⟩,9⟩ := ⟨paired (lo:=2031) (hi:=2340) dat138_188_59_27 sav188_59_27_9_25000 sav188_59_27_36_147 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨117,160,50,50,24,32,131⟩,5⟩ := ⟨paired (lo:=2031) (hi:=2340) dat117_160_50_24 sav160_50_24_5_25000 sav160_50_24_32_131 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨184,251,80,80,36,43,219⟩,26⟩ := ⟨paired (lo:=2031) (hi:=2340) dat184_251_80_36 sav251_80_36_26_25000 sav251_80_36_43_219 (by decide +kernel),by decide +kernel⟩
theorem probe10 : Probe.ready W0 ⟨⟨142,194,61,61,28,33,169⟩,14⟩ := ⟨paired (lo:=2031) (hi:=2340) dat142_194_61_28 sav194_61_28_14_25000 sav194_61_28_33_169 (by decide +kernel),by decide +kernel⟩
theorem probe11 : Probe.ready W0 ⟨⟨114,155,49,49,22,25,129⟩,7⟩ := ⟨paired (lo:=2031) (hi:=2340) dat114_155_49_22 sav155_49_22_7_25000 sav155_49_22_25_129 (by decide +kernel),by decide +kernel⟩
theorem probe12 : Probe.ready W0 ⟨⟨182,248,79,79,36,38,233⟩,31⟩ := ⟨paired (lo:=2031) (hi:=2340) dat182_248_79_36 sav248_79_36_31_25000 sav248_79_36_38_233 (by decide +kernel),by decide +kernel⟩
theorem probe13 : Probe.ready W0 ⟨⟨140,191,60,60,28,28,173⟩,17⟩ := ⟨paired (lo:=2031) (hi:=2340) dat140_191_60_28 sav191_60_28_17_25000 sav191_60_28_28_173 (by decide +kernel),by decide +kernel⟩
theorem probe14 : Probe.ready W0 ⟨⟨113,154,48,48,22,22,137⟩,9⟩ := ⟨paired (lo:=2031) (hi:=2340) dat113_154_48_22 sav154_48_22_9_25000 sav154_48_22_22_137 (by decide +kernel),by decide +kernel⟩
theorem probe15 : Probe.ready W0 ⟨⟨122,166,52,52,24,22,160⟩,14⟩ := ⟨paired (lo:=2031) (hi:=2340) dat122_166_52_24 sav166_52_24_14_25000 sav166_52_24_22_160 (by decide +kernel),by decide +kernel⟩
theorem probe16 : Probe.ready W0 ⟨⟨112,153,48,48,22,20,146⟩,11⟩ := ⟨paired (lo:=2031) (hi:=2340) dat112_153_48_22 sav153_48_22_11_25000 sav153_48_22_20_146 (by decide +kernel),by decide +kernel⟩
theorem probe17 : Probe.ready W0 ⟨⟨106,144,45,45,21,19,139⟩,9⟩ := ⟨paired (lo:=2031) (hi:=2340) dat106_144_45_21 sav144_45_21_9_25000 sav144_45_21_19_139 (by decide +kernel),by decide +kernel⟩
theorem probe18 : Probe.ready W0 ⟨⟨183,250,78,78,36,34,244⟩,36⟩ := ⟨paired (lo:=2031) (hi:=2340) dat183_250_78_36 sav250_78_36_36_25000 sav250_78_36_34_244 (by decide +kernel),by decide +kernel⟩
theorem probe19 : Probe.ready W0 ⟨⟨114,155,48,48,22,17,161⟩,15⟩ := ⟨paired (lo:=2031) (hi:=2340) dat114_155_48_22 sav155_48_22_15_25000 sav155_48_22_17_161 (by decide +kernel),by decide +kernel⟩
theorem probe20 : Probe.ready W0 ⟨⟨111,151,47,47,21,17,161⟩,14⟩ := ⟨paired (lo:=2031) (hi:=2340) dat111_151_47_21 sav151_47_21_14_25000 sav151_47_21_17_161 (by decide +kernel),by decide +kernel⟩
theorem probe21 : Probe.ready W0 ⟨⟨103,141,43,43,20,16,152⟩,11⟩ := ⟨paired (lo:=2031) (hi:=2340) dat103_141_43_20 sav141_43_20_11_25000 sav141_43_20_16_152 (by decide +kernel),by decide +kernel⟩
theorem probe22 : Probe.ready W0 ⟨⟨184,251,79,79,36,27,251⟩,45⟩ := ⟨paired (lo:=2031) (hi:=2340) dat184_251_79_36 sav251_79_36_45_25000 sav251_79_36_27_251 (by decide +kernel),by decide +kernel⟩
theorem probe23 : Probe.ready W0 ⟨⟨112,153,47,47,22,16,169⟩,16⟩ := ⟨paired (lo:=2031) (hi:=2340) dat112_153_47_22 sav153_47_22_16_25000 sav153_47_22_16_169 (by decide +kernel),by decide +kernel⟩
theorem probe24 : Probe.ready W0 ⟨⟨107,146,45,45,20,15,159⟩,14⟩ := ⟨paired (lo:=2031) (hi:=2340) dat107_146_45_20 sav146_45_20_14_25000 sav146_45_20_15_159 (by decide +kernel),by decide +kernel⟩
theorem probe25 : Probe.ready W0 ⟨⟨98,134,42,42,19,14,149⟩,11⟩ := ⟨paired (lo:=2031) (hi:=2340) dat98_134_42_19 sav134_42_19_11_25000 sav134_42_19_14_149 (by decide +kernel),by decide +kernel⟩
theorem probe26 : Probe.ready W0 ⟨⟨183,249,79,79,36,24,249⟩,48⟩ := ⟨paired (lo:=2031) (hi:=2340) dat183_249_79_36 sav249_79_36_48_25000 sav249_79_36_24_249 (by decide +kernel),by decide +kernel⟩
theorem probe27 : Probe.ready W0 ⟨⟨123,168,52,52,22,16,186⟩,22⟩ := ⟨paired (lo:=2031) (hi:=2340) dat123_168_52_22 sav168_52_22_22_25000 sav168_52_22_16_186 (by decide +kernel),by decide +kernel⟩
theorem probe28 : Probe.ready W0 ⟨⟨110,150,47,47,21,14,164⟩,17⟩ := ⟨paired (lo:=2031) (hi:=2340) dat110_150_47_21 sav150_47_21_17_25000 sav150_47_21_14_164 (by decide +kernel),by decide +kernel⟩
theorem probe29 : Probe.ready W0 ⟨⟨103,140,44,44,20,13,153⟩,14⟩ := ⟨paired (lo:=2031) (hi:=2340) dat103_140_44_20 sav140_44_20_14_25000 sav140_44_20_13_153 (by decide +kernel),by decide +kernel⟩
theorem probe30 : Probe.ready W0 ⟨⟨113,154,47,47,20,13,181⟩,20⟩ := ⟨paired (lo:=2031) (hi:=2340) dat113_154_47_20 sav154_47_20_20_25000 sav154_47_20_13_181 (by decide +kernel),by decide +kernel⟩
theorem probe31 : Probe.ready W0 ⟨⟨105,143,44,44,20,12,168⟩,17⟩ := ⟨paired (lo:=2031) (hi:=2340) dat105_143_44_20 sav143_44_20_17_25000 sav143_44_20_12_168 (by decide +kernel),by decide +kernel⟩
theorem probe32 : Probe.ready W0 ⟨⟨106,144,44,44,19,11,179⟩,19⟩ := ⟨paired (lo:=2031) (hi:=2340) dat106_144_44_19 sav144_44_19_19_25000 sav144_44_19_11_179 (by decide +kernel),by decide +kernel⟩
theorem probe33 : Probe.ready W0 ⟨⟨103,141,43,43,20,9,179⟩,21⟩ := ⟨paired (lo:=2031) (hi:=2340) dat103_141_43_20 sav141_43_20_21_25000 sav141_43_20_9_179 (by decide +kernel),by decide +kernel⟩
theorem probe34 : Probe.ready W0 ⟨⟨94,128,39,39,18,7,166⟩,18⟩ := ⟨paired (lo:=2031) (hi:=2340) dat94_128_39_18 sav128_39_18_18_25000 sav128_39_18_7_166 (by decide +kernel),by decide +kernel⟩
theorem probe35 : Probe.ready W0 ⟨⟨90,123,38,38,17,6,167⟩,18⟩ := ⟨paired (lo:=2031) (hi:=2340) dat90_123_38_17 sav123_38_17_18_25000 sav123_38_17_6_167 (by decide +kernel),by decide +kernel⟩
theorem probe36 : Probe.ready W0 ⟨⟨89,121,37,37,17,6,167⟩,17⟩ := ⟨paired (lo:=2031) (hi:=2340) dat89_121_37_17 sav121_37_17_17_25000 sav121_37_17_6_167 (by decide +kernel),by decide +kernel⟩
theorem probe37 : Probe.ready W0 ⟨⟨93,127,39,39,17,6,188⟩,21⟩ := ⟨paired (lo:=2031) (hi:=2340) dat93_127_39_17 sav127_39_17_21_25000 sav127_39_17_6_188 (by decide +kernel),by decide +kernel⟩
theorem probe38 : Probe.ready W0 ⟨⟨83,113,34,34,16,5,184⟩,16⟩ := ⟨paired (lo:=2031) (hi:=2340) dat83_113_34_16 sav113_34_16_16_25000 sav113_34_16_5_184 (by decide +kernel),by decide +kernel⟩
end Bank2031

end Koala7049
