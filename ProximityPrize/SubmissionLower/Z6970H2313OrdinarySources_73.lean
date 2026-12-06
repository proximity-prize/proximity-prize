import ProximityPrize.SubmissionLower.Z6969Pack0642_73
import ProximityPrize.SubmissionLower.Bundle6970_828b5b46b549b06d_73
import ProximityPrize.SubmissionLower.Bundle6970_3cd49cc50986d609_73
import ProximityPrize.SubmissionLower.Bundle6970_f159530812550d75_73
import ProximityPrize.SubmissionLower.R6970Height2313CommonSources59_73
import ProximityPrize.SubmissionLower.Bundle6970_008341f70fd9f81c_73
import ProximityPrize.SubmissionLower.Z6969Pack0641_73

section ZMerged_Z6970H2308OrdinaryCubicRanks
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace Research6970.Height2313.OrdinaryCubicRanks

private theorem bank_checked (m b j u N P : ℕ)
    (jm : 2*j≤m) (mb : m+j≤b+1) (small : b<K1.p)
    (rows : 262144*P1_7_1_2.sixPerNode (m-2*j) j = 6*N)
    (pole : P1_7_1.groupedPoleMoment b j≤P) :
    P3_7_1.BankOK ⟨⟨m,b,j,u⟩,N,P⟩ := by
  let shape : K1_14.Shape := ⟨m,b,j,u⟩
  have actual := P1_7_1_2.six_nodeRows shape jm mb
  change 6*P1_7_1.nodeRows shape = 262144*P1_7_1_2.sixPerNode (m-2*j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows shape = N; omega, pole, small⟩

private theorem pole_2929_662 :
    P1_7_1.groupedPoleMoment 2929 662 ≤ 2090961110089 :=
  _root_.PoleAffine6970.certified 2929 662 2090961110089 (by decide) (by decide +kernel)

private theorem pole_4045_897 :
    P1_7_1.groupedPoleMoment 4045 897 ≤ 7488345307134 :=
  _root_.PoleAffine6970.certified 4045 897 7488345307134 (by decide) (by decide +kernel)

private theorem pole_4062_893 :
    P1_7_1.groupedPoleMoment 4062 893 ≤ 7563813743010 :=
  _root_.PoleAffine6970.certified 4062 893 7563813743010 (by decide) (by decide +kernel)

private theorem pole_4109_900 :
    P1_7_1.groupedPoleMoment 4109 900 ≤ 7897067162757 :=
  _root_.PoleAffine6970.certified 4109 900 7897067162757 (by decide) (by decide +kernel)

private theorem pole_4120_900 :
    P1_7_1.groupedPoleMoment 4120 900 ≤ 7965324963082 :=
  _root_.PoleAffine6970.certified 4120 900 7965324963082 (by decide) (by decide +kernel)

theorem bank_2964_4120_900 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2964,4120,900,u⟩,786631879557120,7965324963082⟩ :=
  bank_checked 2964 4120 900 u 786631879557120 7965324963082
    (by decide) (by decide) (by decide) (by decide) pole_4120_900

theorem bank_2955_4109_900 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2955,4109,900,u⟩,781296308060160,7897067162757⟩ :=
  bank_checked 2955 4109 900 u 781296308060160 7897067162757
    (by decide) (by decide) (by decide) (by decide) pole_4109_900

theorem bank_2924_4062_893 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2924,4062,893,u⟩,758553969950720,7563813743010⟩ :=
  bank_checked 2924 4062 893 u 758553969950720 7563813743010
    (by decide) (by decide) (by decide) (by decide) pole_4062_893

theorem bank_2913_4045_897 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2913,4045,897,u⟩,754736031072256,7488345307134⟩ :=
  bank_checked 2913 4045 897 u 754736031072256 7488345307134
    (by decide) (by decide) (by decide) (by decide) pole_4045_897

theorem bank_2111_2929_662 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2111,2929,662,u⟩,291407134720000,2090961110089⟩ :=
  bank_checked 2111 2929 662 u 291407134720000 2090961110089
    (by decide) (by decide) (by decide) (by decide) pole_2929_662

theorem bank_2914_4045_897 (u : ℕ) :
    P3_7_1.BankOK ⟨⟨2914,4045,897,u⟩,755316422868992,7488345307134⟩ :=
  bank_checked 2914 4045 897 u 755316422868992 7488345307134
    (by decide) (by decide) (by decide) (by decide) pole_4045_897

end Research6970.Height2313.OrdinaryCubicRanks

end ZMerged_Z6970H2308OrdinaryCubicRanks

section ZMerged_Z6970H2313OrdinarySources
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Research6970.Height2313.OrdSource
open _root_.Research6969

def row0 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord0, ⟨Physical.rankOrd0,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd0⟩,
    ⟨Physical.endsOrd0, Physical.coverOrd0⟩⟩

def row1 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord1, ⟨Physical.rankOrd1,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd1⟩,
    ⟨Physical.endsOrd1, Physical.coverOrd1⟩⟩

def row2 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord2, ⟨Physical.rankOrd2,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd2⟩,
    ⟨Physical.endsOrd2, Physical.coverOrd2⟩⟩

def row3 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src8, ⟨Physical.rank8,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width8⟩,
    ⟨Physical.ends8, Physical.cover8⟩⟩

def row4 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src9, ⟨Physical.rank9,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width9⟩,
    ⟨Physical.ends9, Physical.cover9⟩⟩

def row5 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord5, ⟨Physical.rankOrd5,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd5⟩,
    ⟨Physical.endsOrd5, Physical.coverOrd5⟩⟩

def row6 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src14, ⟨Physical.rank14,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width14⟩,
    ⟨Physical.ends14, Physical.cover14⟩⟩

def row7 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src15, ⟨Physical.rank15,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width15⟩,
    ⟨Physical.ends15, Physical.cover15⟩⟩

def row8 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord8, ⟨Physical.rankOrd8,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd8⟩,
    ⟨Physical.endsOrd8, Physical.coverOrd8⟩⟩

def row9 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src18, ⟨Physical.rank18,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width18⟩,
    ⟨Physical.ends18, Physical.cover18⟩⟩

def row10 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src20, ⟨Physical.rank20,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width20⟩,
    ⟨Physical.ends20, Physical.cover20⟩⟩

def row11 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src21, ⟨Physical.rank21,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width21⟩,
    ⟨Physical.ends21, Physical.cover21⟩⟩

def row12 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src23, ⟨Physical.rank23,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width23⟩,
    ⟨Physical.ends23, Physical.cover23⟩⟩

def row13 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord13, ⟨Physical.rankOrd13,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd13⟩,
    ⟨Physical.endsOrd13, Physical.coverOrd13⟩⟩

def row14 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src24, ⟨Physical.rank24,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width24⟩,
    ⟨Physical.ends24, Physical.cover24⟩⟩

def row15 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src38, ⟨Physical.rank38,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width38⟩,
    ⟨Physical.ends38, Physical.cover38⟩⟩

def row16 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src40, ⟨Physical.rank40,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width40⟩,
    ⟨Physical.ends40, Physical.cover40⟩⟩

def row17 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src43, ⟨Physical.rank43,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width43⟩,
    ⟨Physical.ends43, Physical.cover43⟩⟩

def row18 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord18, ⟨Physical.rankOrd18,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd18⟩,
    ⟨Physical.endsOrd18, Physical.coverOrd18⟩⟩

def row19 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord19, ⟨Physical.rankOrd19,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd19⟩,
    ⟨Physical.endsOrd19, Physical.coverOrd19⟩⟩

def row20 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src49, ⟨Physical.rank49,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width49⟩,
    ⟨Physical.ends49, Physical.cover49⟩⟩

def row21 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord21, ⟨Physical.rankOrd21,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd21⟩,
    ⟨Physical.endsOrd21, Physical.coverOrd21⟩⟩

def row22 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src60, ⟨Physical.rank60,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width60⟩,
    ⟨Physical.ends60, Physical.cover60⟩⟩

def row23 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord23, ⟨Physical.rankOrd23,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd23⟩,
    ⟨Physical.endsOrd23, Physical.coverOrd23⟩⟩

def row24 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src67, ⟨Physical.rank67,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width67⟩,
    ⟨Physical.ends67, Physical.cover67⟩⟩

def row25 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src78, ⟨Physical.rank78,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width78⟩,
    ⟨Physical.ends78, Physical.cover78⟩⟩

def row26 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord26, ⟨Physical.rankOrd26,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd26⟩,
    ⟨Physical.endsOrd26, Physical.coverOrd26⟩⟩

def row27 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src84, ⟨Physical.rank84,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width84⟩,
    ⟨Physical.ends84, Physical.cover84⟩⟩

def row28 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord28, ⟨Physical.rankOrd28,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd28⟩,
    ⟨Physical.endsOrd28, Physical.coverOrd28⟩⟩

def row29 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src86, ⟨Physical.rank86,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width86⟩,
    ⟨Physical.ends86, Physical.cover86⟩⟩

def row30 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord30, ⟨Physical.rankOrd30,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd30⟩,
    ⟨Physical.endsOrd30, Physical.coverOrd30⟩⟩

def row31 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord31, ⟨Physical.rankOrd31,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd31⟩,
    ⟨Physical.endsOrd31, Physical.coverOrd31⟩⟩

def row32 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src88, ⟨Physical.rank88,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width88⟩,
    ⟨Physical.ends88, Physical.cover88⟩⟩

def row33 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord33, ⟨Physical.rankOrd33,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd33⟩,
    ⟨Physical.endsOrd33, Physical.coverOrd33⟩⟩

def row34 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord34, ⟨Physical.rankOrd34,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd34⟩,
    ⟨Physical.endsOrd34, Physical.coverOrd34⟩⟩

def row35 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord35, ⟨Physical.rankOrd35,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd35⟩,
    ⟨Physical.endsOrd35, Physical.coverOrd35⟩⟩

def row36 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord36, ⟨Physical.rankOrd36,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd36⟩,
    ⟨Physical.endsOrd36, Physical.coverOrd36⟩⟩

def row37 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src92, ⟨Physical.rank92,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width92⟩,
    ⟨Physical.ends92, Physical.cover92⟩⟩

def row38 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord38, ⟨Physical.rankOrd38,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd38⟩,
    ⟨Physical.endsOrd38, Physical.coverOrd38⟩⟩

def row39 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord39, ⟨Physical.rankOrd39,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd39⟩,
    ⟨Physical.endsOrd39, Physical.coverOrd39⟩⟩

def row40 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src96, ⟨Physical.rank96,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width96⟩,
    ⟨Physical.ends96, Physical.cover96⟩⟩

def row41 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord41, ⟨Physical.rankOrd41,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd41⟩,
    ⟨Physical.endsOrd41, Physical.coverOrd41⟩⟩

def row42 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src99, ⟨Physical.rank99,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width99⟩,
    ⟨Physical.ends99, Physical.cover99⟩⟩

def row43 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src100, ⟨Physical.rank100,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width100⟩,
    ⟨Physical.ends100, Physical.cover100⟩⟩

def row44 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src102, ⟨Physical.rank102,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width102⟩,
    ⟨Physical.ends102, Physical.cover102⟩⟩

def row45 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord45, ⟨Physical.rankOrd45,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd45⟩,
    ⟨Physical.endsOrd45, Physical.coverOrd45⟩⟩

def row46 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src103, ⟨Physical.rank103,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width103⟩,
    ⟨Physical.ends103, Physical.cover103⟩⟩

def row47 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord47, ⟨Physical.rankOrd47,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd47⟩,
    ⟨Physical.endsOrd47, Physical.coverOrd47⟩⟩

def row48 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord48, ⟨Physical.rankOrd48,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd48⟩,
    ⟨Physical.endsOrd48, Physical.coverOrd48⟩⟩

def row49 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord49, ⟨Physical.rankOrd49,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd49⟩,
    ⟨Physical.endsOrd49, Physical.coverOrd49⟩⟩

def row50 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord50, ⟨Physical.rankOrd50,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd50⟩,
    ⟨Physical.endsOrd50, Physical.coverOrd50⟩⟩

def row51 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord51, ⟨Physical.rankOrd51,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd51⟩,
    ⟨Physical.endsOrd51, Physical.coverOrd51⟩⟩

def row52 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord52, ⟨Physical.rankOrd52,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd52⟩,
    ⟨Physical.endsOrd52, Physical.coverOrd52⟩⟩

def row53 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord53, ⟨Physical.rankOrd53,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd53⟩,
    ⟨Physical.endsOrd53, Physical.coverOrd53⟩⟩

def row54 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord54, ⟨Physical.rankOrd54,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd54⟩,
    ⟨Physical.endsOrd54, Physical.coverOrd54⟩⟩

def row55 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord55, ⟨Physical.rankOrd55,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd55⟩,
    ⟨Physical.endsOrd55, Physical.coverOrd55⟩⟩

def row56 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord56, ⟨Physical.rankOrd56,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd56⟩,
    ⟨Physical.endsOrd56, Physical.coverOrd56⟩⟩

def row57 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord57, ⟨Physical.rankOrd57,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd57⟩,
    ⟨Physical.endsOrd57, Physical.coverOrd57⟩⟩

def row58 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord58, ⟨Physical.rankOrd58,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd58⟩,
    ⟨Physical.endsOrd58, Physical.coverOrd58⟩⟩

def row59 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord59, ⟨Physical.rankOrd59,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd59⟩,
    ⟨Physical.endsOrd59, Physical.coverOrd59⟩⟩

def row60 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord60, ⟨Physical.rankOrd60,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd60⟩,
    ⟨Physical.endsOrd60, Physical.coverOrd60⟩⟩

def row61 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src1146, ⟨Physical.rank1146,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width1146⟩,
    ⟨Physical.ends1146, Physical.cover1146⟩⟩

def row62 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord62, ⟨Physical.rankOrd62,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd62⟩,
    ⟨Physical.endsOrd62, Physical.coverOrd62⟩⟩

def row63 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src1148, ⟨Physical.rank1148,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width1148⟩,
    ⟨Physical.ends1148, Physical.cover1148⟩⟩

def row64 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord64, ⟨Physical.rankOrd64,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd64⟩,
    ⟨Physical.endsOrd64, Physical.coverOrd64⟩⟩

def row65 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord65, ⟨Physical.rankOrd65,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd65⟩,
    ⟨Physical.endsOrd65, Physical.coverOrd65⟩⟩

def row66 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src1152, ⟨Physical.rank1152,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width1152⟩,
    ⟨Physical.ends1152, Physical.cover1152⟩⟩

def row67 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord67, ⟨Physical.rankOrd67,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd67⟩,
    ⟨Physical.endsOrd67, Physical.coverOrd67⟩⟩

def row68 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord68, ⟨Physical.rankOrd68,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd68⟩,
    ⟨Physical.endsOrd68, Physical.coverOrd68⟩⟩

def row69 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src1156, ⟨Physical.rank1156,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width1156⟩,
    ⟨Physical.ends1156, Physical.cover1156⟩⟩

def row70 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord70, ⟨Physical.rankOrd70,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd70⟩,
    ⟨Physical.endsOrd70, Physical.coverOrd70⟩⟩

def row71 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src1158, ⟨Physical.rank1158,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width1158⟩,
    ⟨Physical.ends1158, Physical.cover1158⟩⟩

def row72 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src1161, ⟨Physical.rank1161,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width1161⟩,
    ⟨Physical.ends1161, Physical.cover1161⟩⟩

def row73 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src1162, ⟨Physical.rank1162,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width1162⟩,
    ⟨Physical.ends1162, Physical.cover1162⟩⟩

def row74 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord74, ⟨Physical.rankOrd74,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd74⟩,
    ⟨Physical.endsOrd74, Physical.coverOrd74⟩⟩

def row75 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src1163, ⟨Physical.rank1163,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width1163⟩,
    ⟨Physical.ends1163, Physical.cover1163⟩⟩

def row76 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord76, ⟨Physical.rankOrd76,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd76⟩,
    ⟨Physical.endsOrd76, Physical.coverOrd76⟩⟩

def row77 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord77, ⟨Physical.rankOrd77,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd77⟩,
    ⟨Physical.endsOrd77, Physical.coverOrd77⟩⟩

def row78 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord78, ⟨Physical.rankOrd78,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd78⟩,
    ⟨Physical.endsOrd78, Physical.coverOrd78⟩⟩

def row79 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord79, ⟨Physical.rankOrd79,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd79⟩,
    ⟨Physical.endsOrd79, Physical.coverOrd79⟩⟩

def row80 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord80, ⟨Physical.rankOrd80,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd80⟩,
    ⟨Physical.endsOrd80, Physical.coverOrd80⟩⟩

def row81 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord81, ⟨Physical.rankOrd81,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd81⟩,
    ⟨Physical.endsOrd81, Physical.coverOrd81⟩⟩

def row82 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord82, ⟨Physical.rankOrd82,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd82⟩,
    ⟨Physical.endsOrd82, Physical.coverOrd82⟩⟩

def row83 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord83, ⟨Physical.rankOrd83,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd83⟩,
    ⟨Physical.endsOrd83, Physical.coverOrd83⟩⟩

def row84 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord84, ⟨Physical.rankOrd84,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd84⟩,
    ⟨Physical.endsOrd84, Physical.coverOrd84⟩⟩

def row85 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord85, ⟨Physical.rankOrd85,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd85⟩,
    ⟨Physical.endsOrd85, Physical.coverOrd85⟩⟩

def row86 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src1371, ⟨Physical.rank1371,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width1371⟩,
    ⟨Physical.ends1371, Physical.cover1371⟩⟩

def row87 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord87, ⟨Physical.rankOrd87,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd87⟩,
    ⟨Physical.endsOrd87, Physical.coverOrd87⟩⟩

def row88 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord88, ⟨Physical.rankOrd88,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd88⟩,
    ⟨Physical.endsOrd88, Physical.coverOrd88⟩⟩

def row89 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord89, ⟨Physical.rankOrd89,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd89⟩,
    ⟨Physical.endsOrd89, Physical.coverOrd89⟩⟩

def row90 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src1375, ⟨Physical.rank1375,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width1375⟩,
    ⟨Physical.ends1375, Physical.cover1375⟩⟩

def row91 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord91, ⟨Physical.rankOrd91,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd91⟩,
    ⟨Physical.endsOrd91, Physical.coverOrd91⟩⟩

def row92 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src1377, ⟨Physical.rank1377,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width1377⟩,
    ⟨Physical.ends1377, Physical.cover1377⟩⟩

def row93 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord93, ⟨Physical.rankOrd93,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd93⟩,
    ⟨Physical.endsOrd93, Physical.coverOrd93⟩⟩

def row94 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src1379, ⟨Physical.rank1379,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width1379⟩,
    ⟨Physical.ends1379, Physical.cover1379⟩⟩

def row95 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord95, ⟨Physical.rankOrd95,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd95⟩,
    ⟨Physical.endsOrd95, Physical.coverOrd95⟩⟩

def row96 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src1382, ⟨Physical.rank1382,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width1382⟩,
    ⟨Physical.ends1382, Physical.cover1382⟩⟩

def row97 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src1383, ⟨Physical.rank1383,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width1383⟩,
    ⟨Physical.ends1383, Physical.cover1383⟩⟩

def row98 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src1385, ⟨Physical.rank1385,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width1385⟩,
    ⟨Physical.ends1385, Physical.cover1385⟩⟩

def row99 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord99, ⟨Physical.rankOrd99,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd99⟩,
    ⟨Physical.endsOrd99, Physical.coverOrd99⟩⟩

def row100 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src1386, ⟨Physical.rank1386,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width1386⟩,
    ⟨Physical.ends1386, Physical.cover1386⟩⟩

def row101 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord101, ⟨Physical.rankOrd101,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd101⟩,
    ⟨Physical.endsOrd101, Physical.coverOrd101⟩⟩

def row102 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord102, ⟨Physical.rankOrd102,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd102⟩,
    ⟨Physical.endsOrd102, Physical.coverOrd102⟩⟩

def row103 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord103, ⟨Physical.rankOrd103,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd103⟩,
    ⟨Physical.endsOrd103, Physical.coverOrd103⟩⟩

def row104 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord104, ⟨Physical.rankOrd104,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd104⟩,
    ⟨Physical.endsOrd104, Physical.coverOrd104⟩⟩

def row105 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord105, ⟨Physical.rankOrd105,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd105⟩,
    ⟨Physical.endsOrd105, Physical.coverOrd105⟩⟩

def row106 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord106, ⟨Physical.rankOrd106,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd106⟩,
    ⟨Physical.endsOrd106, Physical.coverOrd106⟩⟩

def row107 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord107, ⟨Physical.rankOrd107,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd107⟩,
    ⟨Physical.endsOrd107, Physical.coverOrd107⟩⟩

def row108 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord108, ⟨Physical.rankOrd108,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd108⟩,
    ⟨Physical.endsOrd108, Physical.coverOrd108⟩⟩

def row109 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord109, ⟨Physical.rankOrd109,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd109⟩,
    ⟨Physical.endsOrd109, Physical.coverOrd109⟩⟩

def row110 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord110, ⟨Physical.rankOrd110,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd110⟩,
    ⟨Physical.endsOrd110, Physical.coverOrd110⟩⟩

def row111 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord111, ⟨Physical.rankOrd111,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd111⟩,
    ⟨Physical.endsOrd111, Physical.coverOrd111⟩⟩

def row112 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord112, ⟨Physical.rankOrd112,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd112⟩,
    ⟨Physical.endsOrd112, Physical.coverOrd112⟩⟩

def row113 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord113, ⟨Physical.rankOrd113,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd113⟩,
    ⟨Physical.endsOrd113, Physical.coverOrd113⟩⟩

def row114 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src1532, ⟨Physical.rank1532,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width1532⟩,
    ⟨Physical.ends1532, Physical.cover1532⟩⟩

def row115 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord115, ⟨Physical.rankOrd115,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd115⟩,
    ⟨Physical.endsOrd115, Physical.coverOrd115⟩⟩

def row116 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord116, ⟨Physical.rankOrd116,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd116⟩,
    ⟨Physical.endsOrd116, Physical.coverOrd116⟩⟩

def row117 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src1541, ⟨Physical.rank1541,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width1541⟩,
    ⟨Physical.ends1541, Physical.cover1541⟩⟩

def row118 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src1542, ⟨Physical.rank1542,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width1542⟩,
    ⟨Physical.ends1542, Physical.cover1542⟩⟩

def row119 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord119, ⟨Physical.rankOrd119,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd119⟩,
    ⟨Physical.endsOrd119, Physical.coverOrd119⟩⟩

def row120 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.src1543, ⟨Physical.rank1543,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.width1543⟩,
    ⟨Physical.ends1543, Physical.cover1543⟩⟩

def row121 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord121, ⟨Physical.rankOrd121,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd121⟩,
    ⟨Physical.endsOrd121, Physical.coverOrd121⟩⟩

def row122 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord122, ⟨Physical.rankOrd122,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd122⟩,
    ⟨Physical.endsOrd122, Physical.coverOrd122⟩⟩

def row123 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord123, ⟨Physical.rankOrd123,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd123⟩,
    ⟨Physical.endsOrd123, Physical.coverOrd123⟩⟩

def row124 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord124, ⟨Physical.rankOrd124,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd124⟩,
    ⟨Physical.endsOrd124, Physical.coverOrd124⟩⟩

def row125 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord125, ⟨Physical.rankOrd125,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd125⟩,
    ⟨Physical.endsOrd125, Physical.coverOrd125⟩⟩

def row126 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord126, ⟨Physical.rankOrd126,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd126⟩,
    ⟨Physical.endsOrd126, Physical.coverOrd126⟩⟩

def row127 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord127, ⟨Physical.rankOrd127,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd127⟩,
    ⟨Physical.endsOrd127, Physical.coverOrd127⟩⟩

def row128 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord128, ⟨Physical.rankOrd128,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd128⟩,
    ⟨Physical.endsOrd128, Physical.coverOrd128⟩⟩

def row129 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord129, ⟨Physical.rankOrd129,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd129⟩,
    ⟨Physical.endsOrd129, Physical.coverOrd129⟩⟩

def row130 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord130, ⟨Physical.rankOrd130,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd130⟩,
    ⟨Physical.endsOrd130, Physical.coverOrd130⟩⟩

def row131 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord131, ⟨Physical.rankOrd131,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd131⟩,
    ⟨Physical.endsOrd131, Physical.coverOrd131⟩⟩

def row132 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord132, ⟨Physical.rankOrd132,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd132⟩,
    ⟨Physical.endsOrd132, Physical.coverOrd132⟩⟩

def row133 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord133, ⟨Physical.rankOrd133,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd133⟩,
    ⟨Physical.endsOrd133, Physical.coverOrd133⟩⟩

def row134 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord134, ⟨Physical.rankOrd134,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd134⟩,
    ⟨Physical.endsOrd134, Physical.coverOrd134⟩⟩

def row135 : OrdinaryBounds.Source 2372 2377 :=
  ⟨Physical.ord135, ⟨Physical.rankOrd135,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide, Physical.widthOrd135⟩,
    ⟨Physical.endsOrd135, Physical.coverOrd135⟩⟩

private def request200 : PhysicalWindow.Request := ⟨⟨⟨2964,4120,900,99479⟩,786631879557120,7965324963082⟩,25,3,1,386081,16⟩

def row200 : OrdinaryBounds.Source 2372 2377 :=
  ⟨request200, ⟨Research6970.Height2313.OrdinaryCubicRanks.bank_2964_4120_900 99479,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide,
    by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩,
    ⟨[2372, 2373, 2374, 2375, 2376, 2377], ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨le_rfl, le_rfl, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩⟩⟩⟩

private def request201 : PhysicalWindow.Request := ⟨⟨⟨2955,4109,900,94161⟩,781296308060160,7897067162757⟩,22,3,1,386081,15⟩

def row201 : OrdinaryBounds.Source 2372 2377 :=
  ⟨request201, ⟨Research6970.Height2313.OrdinaryCubicRanks.bank_2955_4109_900 94161,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide,
    by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩,
    ⟨[2372, 2373, 2374, 2375, 2376, 2377], ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨le_rfl, le_rfl, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩⟩⟩⟩

private def request202 : PhysicalWindow.Request := ⟨⟨⟨2955,4109,900,74624⟩,781296308060160,7897067162757⟩,25,3,1,386081,19⟩

def row202 : OrdinaryBounds.Source 2372 2377 :=
  ⟨request202, ⟨Research6970.Height2313.OrdinaryCubicRanks.bank_2955_4109_900 74624,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide,
    by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩,
    ⟨[2372, 2373, 2374, 2375, 2376, 2377], ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨le_rfl, le_rfl, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩⟩⟩⟩

private def request203 : PhysicalWindow.Request := ⟨⟨⟨2924,4062,893,67072⟩,758553969950720,7563813743010⟩,25,3,1,386081,20⟩

def row203 : OrdinaryBounds.Source 2372 2377 :=
  ⟨request203, ⟨Research6970.Height2313.OrdinaryCubicRanks.bank_2924_4062_893 67072,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide,
    by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩,
    ⟨[2372, 2373, 2374, 2375, 2376, 2377], ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨le_rfl, le_rfl, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩⟩⟩⟩

private def request204 : PhysicalWindow.Request := ⟨⟨⟨2913,4045,897,60855⟩,754736031072256,7488345307134⟩,28,3,1,386081,22⟩

def row204 : OrdinaryBounds.Source 2372 2377 :=
  ⟨request204, ⟨Research6970.Height2313.OrdinaryCubicRanks.bank_2913_4045_897 60855,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide,
    by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩,
    ⟨[2372, 2373, 2374, 2375, 2376, 2377], ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨le_rfl, le_rfl, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩⟩⟩⟩

private def request208 : PhysicalWindow.Request := ⟨⟨⟨2955,4109,900,82606⟩,781296308060160,7897067162757⟩,25,3,1,386081,18⟩

def row208 : OrdinaryBounds.Source 2372 2377 :=
  ⟨request208, ⟨Research6970.Height2313.OrdinaryCubicRanks.bank_2955_4109_900 82606,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide,
    by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩,
    ⟨[2372, 2373, 2374, 2375, 2376, 2377], ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨le_rfl, le_rfl, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩⟩⟩⟩

private def request209 : PhysicalWindow.Request := ⟨⟨⟨2913,4045,897,59745⟩,754736031072256,7488345307134⟩,25,3,1,386081,21⟩

def row209 : OrdinaryBounds.Source 2372 2377 :=
  ⟨request209, ⟨Research6970.Height2313.OrdinaryCubicRanks.bank_2913_4045_897 59745,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide,
    by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩,
    ⟨[2372, 2373, 2374, 2375, 2376, 2377], ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨le_rfl, le_rfl, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩⟩⟩⟩

private def request211 : PhysicalWindow.Request := ⟨⟨⟨2964,4120,900,109552⟩,786631879557120,7965324963082⟩,22,3,1,386081,13⟩

def row211 : OrdinaryBounds.Source 2372 2377 :=
  ⟨request211, ⟨Research6970.Height2313.OrdinaryCubicRanks.bank_2964_4120_900 109552,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide,
    by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩,
    ⟨[2372, 2373, 2374, 2375, 2376, 2377], ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨le_rfl, le_rfl, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩⟩⟩⟩

private def request212 : PhysicalWindow.Request := ⟨⟨⟨2955,4109,900,90924⟩,781296308060160,7897067162757⟩,25,3,1,386081,17⟩

def row212 : OrdinaryBounds.Source 2372 2377 :=
  ⟨request212, ⟨Research6970.Height2313.OrdinaryCubicRanks.bank_2955_4109_900 90924,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide,
    by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩,
    ⟨[2372, 2373, 2374, 2375, 2376, 2377], ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨le_rfl, le_rfl, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩⟩⟩⟩

private def request213 : PhysicalWindow.Request := ⟨⟨⟨2111,2929,662,22636⟩,291407134720000,2090961110089⟩,61,3,1,386081,47⟩

def row213 : OrdinaryBounds.Source 2372 2377 :=
  ⟨request213, ⟨Research6970.Height2313.OrdinaryCubicRanks.bank_2111_2929_662 22636,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide,
    by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩,
    ⟨[2372, 2373, 2374, 2375, 2376, 2377], ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨le_rfl, le_rfl, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩⟩⟩⟩

private def request214 : PhysicalWindow.Request := ⟨⟨⟨2914,4045,897,42696⟩,755316422868992,7488345307134⟩,12,2,1,257387,26⟩

def row214 : OrdinaryBounds.Source 2372 2377 :=
  ⟨request214, ⟨Research6970.Height2313.OrdinaryCubicRanks.bank_2914_4045_897 42696,
    by unfold Research6966.TerminalBanks.inside; decide +kernel,
    by decide, by decide, by decide, by decide, by decide,
    by unfold Lower6960.HelperSource.WidthGuard; decide +kernel⟩,
    ⟨[2372, 2373, 2374, 2375, 2376, 2377], ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨by decide, by decide, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), ⟨le_rfl, le_rfl, PhysicalWindow.triangular_of_fast _ _ _ (by decide +kernel), rfl⟩⟩⟩⟩⟩⟩⟩⟩

end Research6970.Height2313.OrdSource

end ZMerged_Z6970H2313OrdinarySources
