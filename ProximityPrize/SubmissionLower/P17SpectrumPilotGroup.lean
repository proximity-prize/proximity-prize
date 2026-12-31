import ProximityPrize.SubmissionLower.P17SpectrumTapGroup
import ProximityPrize.SubmissionLower.P17SpectrumShelf4Group
import ProximityPrize.SubmissionLower.P17FenceBoardGroup
import ProximityPrize.SubmissionLower.P17FenceRamp647Group
import ProximityPrize.SubmissionLower.P17LeadBoundGroup

section PartP16SpectrumPilot
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.Spectrum
open Finset JointSeed Koala73.Geometry Koala73.Geometry.HalyardP16 Koala73.PinePivot16
open scoped Classical
set_option maxHeartbeats 9600000

theorem ready9_3_6255_253_108 : TwinPlan 9 3 6255000000000000 253 108 :=
  plan (by decide) (by decide) (join (z:=1308060) (zone stock253_108_31_49_324_62_ok (xs:=[⟨1308060,16000,7808,12490,83,208,3,5888709295329,3271⟩]) (by decide +kernel)) (tail (xs:=[⟨1426860,16000,7840,12302,56,204,2,1000000,9165744431135,5139634444610191392940⟩,⟨1664460,16000,7840,12370,56,205,2,1000000,9175541790953,5207220098740683715844⟩,⟨2139660,16000,7840,12496,55,208,2,1000000,9155080460449,5376338431192038791366⟩]) (by decide +kernel)))
theorem ready10_3_6255_253_108 : TwinPlan 10 3 6255000000000000 253 108 :=
  plan (by decide) (by decide) (join (z:=1383685) (zone (plain_ok (by decide)) (xs:=[⟨1383685,16000,7808,12508,81,211,3,5716860910482,3271⟩]) (by decide +kernel)) (tail (xs:=[⟨1445970,16000,7840,12314,56,204,2,1000000,9172862836317,5146100336659050564548⟩,⟨1570541,16000,7840,12348,56,205,2,1000000,9145918610227,5191224517817875346796⟩,⟨1819682,16000,7840,12407,55,207,2,1000000,9115826180564,5291578785877273812284⟩,⟨2317965,16000,7840,12549,55,210,2,1000000,9083422726637,5458133152101242474628⟩]) (by decide +kernel)))
theorem ready11_3_6255_253_108 : TwinPlan 11 3 6255000000000000 253 108 :=
  plan (by decide) (by decide) (tail (xs:=[⟨1974905,16000,7840,12481,57,205,2,1000000,9252815162348,5263802703904770240296⟩,⟨2496270,16000,7840,12588,54,212,2,1000000,9031739340589,5547628375571348362126⟩]) (by decide +kernel))
theorem ready12_3_6255_253_108 : TwinPlan 12 3 6255000000000000 253 108 :=
  plan (by decide) (by decide) (tail (xs:=[⟨2674575,16000,7840,12731,58,208,2,1000000,9288832934714,5484407696770681210436⟩]) (by decide +kernel))
theorem ready13_3_6255_253_108 : TwinPlan 13 3 6255000000000000 253 108 :=
  plan (by decide) (by decide) (tail (xs:=[⟨2852880,16000,7840,12764,57,210,2,1000000,9223101654194,5568322012991205454620⟩]) (by decide +kernel))
theorem ready14_3_6255_253_108 : TwinPlan 14 3 6255000000000000 253 108 :=
  plan (by decide) (by decide) (tail (xs:=[⟨3031185,16000,7840,12856,58,211,2,1000000,9211841989291,5635325087242352606282⟩]) (by decide +kernel))
theorem ready5_4_7051_253_108 : TwinPlan 5 4 7051000000000000 253 108 :=
  plan (by decide) (by decide) (join (z:=1250728) (zone stock253_108_31_49_324_62_ok (xs:=[⟨808207,16000,6656,12141,59,197,2,6010021753998,2416⟩,⟨955714,16000,6656,12191,59,198,2,6002514968031,2416⟩,⟨992591,16000,6656,12198,58,199,2,5983718286645,2416⟩,⟨1029468,16000,6656,12210,58,200,2,5949782393258,2416⟩,⟨1066345,16000,6656,12222,58,200,2,5957719465384,2416⟩,⟨1103221,16000,6928,12228,57,200,2,6666879801239,2584⟩,⟨1140098,16000,6928,12233,56,201,2,6647179820194,2584⟩,⟨1176975,16000,6928,12245,56,201,2,6656196649586,2584⟩,⟨1250728,16000,7536,12261,55,202,2,8314330486913,2886⟩]) (by decide +kernel)) (tail (xs:=[⟨1368734,16000,7840,12276,55,203,2,1000000,9065314687209,5207546231601349798077⟩,⟨1604745,16000,7840,12329,54,205,2,1000000,9028011990827,5303534853075059988554⟩]) (by decide +kernel)))
theorem ready6_4_7342_253_108 : TwinPlan 6 4 7342000000000000 253 108 :=
  plan (by decide) (by decide) (join (z:=1287945) (zone stock253_108_31_49_324_62_ok (xs:=[⟨916616,16000,6656,12177,59,198,2,5988414731780,2416⟩,⟨978504,16000,6656,12192,58,199,2,5978497389813,2416⟩,⟨1040392,16000,6656,12213,58,200,2,5950604848288,2416⟩,⟨1102281,16000,6928,12227,57,200,2,6665435131701,2584⟩,⟨1164169,16000,6928,12247,57,201,2,6633696927584,2584⟩,⟨1226057,16000,6928,12267,57,201,2,6648693784313,2584⟩,⟨1287945,16000,6928,12280,56,202,2,6635602915083,2584⟩]) (by decide +kernel)) (tail (xs:=[⟨1411722,16000,7840,12288,55,204,2,1000000,9011040564548,5237286708923930114520⟩,⟨1535498,16000,7360,12329,55,205,2,1000000,7618330443195,4528308968848425969335⟩,⟨1783050,16000,7360,12375,53,207,2,1000000,7606440759855,4619174687509583257255⟩]) (by decide +kernel)))
theorem ready7_4_7633_253_108 : TwinPlan 7 4 7633000000000000 253 108 :=
  plan (by decide) (by decide) (join (z:=1378394) (zone stock253_108_31_49_324_62_ok (xs:=[⟨1038333,16000,6656,12211,58,200,2,5948501134095,2416⟩,⟨1095010,16000,6656,12230,58,200,2,5959419417586,2416⟩,⟨1151687,16000,6912,12249,58,201,2,6568153688877,2723⟩,⟨1208364,16000,7296,12261,57,201,2,7620859895988,2984⟩,⟨1265041,16000,7296,12279,57,202,2,7582545508811,2984⟩,⟨1378394,16000,7296,12316,57,203,2,7563314525302,2984⟩]) (by decide +kernel)) (tail (xs:=[⟨1443167,16000,7840,12295,54,205,2,1000000,8983049512931,5278509077160087453939⟩,⟨1702261,16000,7840,12371,55,205,2,1000000,9032504189153,5315810967749497958502⟩,⟨1961355,16000,7360,12427,53,209,2,1000000,7552630080118,4690865979218882794836⟩]) (by decide +kernel)))
theorem ready8_4_7924_253_108 : TwinPlan 8 4 7924000000000000 253 108 :=
  plan (by decide) (by decide) (join (z:=1395414) (zone stock253_108_31_49_324_62_ok (xs:=[⟨1141693,16000,6912,12245,58,201,2,6563909149212,2723⟩,⟨1226267,16000,6912,12273,58,201,2,6582392614942,2723⟩,⟨1310841,16000,7536,12286,56,202,2,8298721921467,2886⟩,⟨1395414,16000,7536,12313,56,203,2,8267516525637,2886⟩]) (by decide +kernel)) (tail (xs:=[⟨1463073,16000,7840,12310,55,205,2,1000000,8962530829001,5272652699326509303748⟩,⟨1598390,16000,7360,12348,55,206,2,1000000,7576155212973,4556868222991896380270⟩,⟨1869025,16000,7360,12425,55,207,2,1000000,7593423659334,4622196647147354768472⟩,⟨2139660,16000,7360,12481,53,210,2,1000000,7547142059228,4742830413433748435648⟩]) (by decide +kernel)))
theorem ready9_4_8215_253_108 : TwinPlan 9 4 8215000000000000 253 108 :=
  plan (by decide) (by decide) (join (z:=1471436) (zone stock253_108_31_49_324_62_ok (xs:=[⟨1471436,16000,7296,12353,58,202,2,7614956972658,2984⟩]) (by decide +kernel)) (tail (xs:=[⟨1612524,15313,7503,11813,52,206,2,1000000,7509784336045,4468805714118337145610⟩,⟨1753612,15313,7503,11854,52,207,2,1000000,7496815855654,4512916952361183563032⟩,⟨2317965,15313,7503,12001,52,209,2,1000000,7531132079129,4642407578524145230096⟩]) (by decide +kernel)))

end Pine71.Contact.Spectrum
end
end PartP16SpectrumPilot

section PartP16FenceMinor
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers
theorem minor3at9 : Modest 9 3 :=
  Modest.check ladder647 (by decide +kernel) Spectrum.ready9_3_6255_253_108
theorem minor3at10 : Modest 10 3 :=
  Modest.check ladder647 (by decide +kernel) Spectrum.ready10_3_6255_253_108
theorem minor3at11 : Modest 11 3 :=
  Modest.check ladder647 (by decide +kernel) Spectrum.ready11_3_6255_253_108
theorem minor3at12 : Modest 12 3 :=
  Modest.check ladder647 (by decide +kernel) Spectrum.ready12_3_6255_253_108
theorem minor3at13 : Modest 13 3 :=
  Modest.check ladder647 (by decide +kernel) Spectrum.ready13_3_6255_253_108
theorem minor3at14 : Modest 14 3 :=
  Modest.check ladder647 (by decide +kernel) Spectrum.ready14_3_6255_253_108
theorem minor4at4 : Modest 4 4 :=
  Modest.check ladder855 (by decide +kernel) Spectrum.ready4_4_6760_253_108
theorem minor4at5 : Modest 5 4 :=
  Modest.check ladder855 (by decide +kernel) Spectrum.ready5_4_7051_253_108
theorem minor4at6 : Modest 6 4 :=
  Modest.check ladder855 (by decide +kernel) Spectrum.ready6_4_7342_253_108
theorem minor4at7 : Modest 7 4 :=
  Modest.check ladder855 (by decide +kernel) Spectrum.ready7_4_7633_253_108
theorem minor4at8 : Modest 8 4 :=
  Modest.check ladder855 (by decide +kernel) Spectrum.ready8_4_7924_253_108
theorem minor4at9 : Modest 9 4 :=
  Modest.check ladder855 (by decide +kernel) Spectrum.ready9_4_8215_253_108
theorem minor4at10 : Modest 10 4 :=
  Modest.check ladder855 (by decide +kernel) Spectrum.ready10_4_8340_253_108
theorem minor4at11 : Modest 11 4 :=
  Modest.check ladder855 (by decide +kernel) Spectrum.ready11_4_8340_253_108
theorem minor4at12 : Modest 12 4 :=
  Modest.check ladder861 (by decide +kernel) Spectrum.ready12_4_8340_224_94
theorem minor4at13 : Modest 13 4 :=
  Modest.check ladder861 (by decide +kernel) Spectrum.ready13_4_8340_224_94
theorem minor4at14 : Modest 14 4 :=
  Modest.check ladder861 (by decide +kernel) Spectrum.ready14_4_8340_224_94
theorem minor4at15 : Modest 15 4 :=
  Modest.check ladder861 (by decide +kernel) Spectrum.ready15_4_8340_224_94
theorem minor4at16 : Modest 16 4 :=
  Modest.check ladder861 (by decide +kernel) Spectrum.ready16_4_8340_224_94
theorem minor4at17 : Modest 17 4 :=
  Modest.check ladder861 (by decide +kernel) Spectrum.ready17_4_8340_224_94
theorem minor6at23 : Modest 23 6 :=
  Modest.check ladder900 (by decide +kernel) Spectrum.ready23_6_12510_184_77
theorem minor7at26 : Modest 26 7 :=
  Modest.check ladder900 (by decide +kernel) Spectrum.ready26_7_14595_184_77
theorem minor8at28 : Modest 28 8 :=
  Modest.check ladder900 (by decide +kernel) Spectrum.ready28_8_16680_184_77
theorem minor9at30 : Modest 30 9 :=
  Modest.check ladder900 (by decide +kernel) Spectrum.ready30_9_18765_184_77

theorem minorCases : LowCases := by
  constructor
  · intro b u hp hu hi
    have hc : limits court (fun b u => decide (u≤4 → openingPrice b u < ceiling b u →
        (u=3 ∧ 9≤b ∧ b≤14) ∨ (u=4 ∧ 4≤b ∧ b≤17))) = true := by decide +kernel
    rcases of_decide_eq_true (limits_sound hc hp) hu hi with ⟨rfl,hl,hr⟩|⟨rfl,hl,hr⟩
    · interval_cases b
      · exact @minor3at9
      · exact @minor3at10
      · exact @minor3at11
      · exact @minor3at12
      · exact @minor3at13
      · exact @minor3at14
    · interval_cases b
      · exact @minor4at4
      · exact @minor4at5
      · exact @minor4at6
      · exact @minor4at7
      · exact @minor4at8
      · exact @minor4at9
      · exact @minor4at10
      · exact @minor4at11
      · exact @minor4at12
      · exact @minor4at13
      · exact @minor4at14
      · exact @minor4at15
      · exact @minor4at16
      · exact @minor4at17
  intro b u hs
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact @minor6at23
  · exact @minor7at26
  · exact @minor8at28
  · exact @minor9at30
end Pine71.Credits
end PartP16FenceMinor
