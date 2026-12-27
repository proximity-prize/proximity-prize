
import ProximityPrize.SubmissionBinaryLower.BranchP32variationi0b268
import ProximityPrize.SubmissionBinaryLower.BranchE128spread67
import ProximityPrize.SubmissionBinaryLower.PointA6463
import ProximityPrize.SubmissionBinaryLower.JoinPayP64x72


import ProximityPrize.SubmissionBinaryLower.JoinPayF64x72


import ProximityPrize.SubmissionBinaryLower.JoinRow71x92h128
import ProximityPrize.SubmissionBinaryLower.JoinRow71x92h256
import ProximityPrize.SubmissionBinaryLower.JoinRow71x92h512
import ProximityPrize.SubmissionBinaryLower.JoinRow71x92h1024
import ProximityPrize.SubmissionBinaryLower.JoinRow71x887h128
import ProximityPrize.SubmissionBinaryLower.JoinRow71x896h128
import ProximityPrize.SubmissionBinaryLower.JoinRow71x898h128
import ProximityPrize.SubmissionBinaryLower.JoinRow71x887h512
import ProximityPrize.SubmissionBinaryLower.JoinRow71x887h256
import ProximityPrize.SubmissionBinaryLower.JoinRow71x898h256
import ProximityPrize.SubmissionBinaryLower.JoinRow71x935h512
import ProximityPrize.SubmissionBinaryLower.JoinRow71x941h512
import ProximityPrize.SubmissionBinaryLower.JoinRow71x757h32
import ProximityPrize.SubmissionBinaryLower.JoinRow71x781h32
import ProximityPrize.SubmissionBinaryLower.JoinRow71x1045h64
import ProximityPrize.SubmissionBinaryLower.StationaryG64Bound64
import ProximityPrize.SubmissionBinaryLower.ScoreGRange70
import ProximityPrize.SubmissionBinaryLower.ScoreGUpper70



import ProximityPrize.SubmissionBinaryLower.Join70E64

import ProximityPrize.SubmissionBinaryLower.Join70A64
import ProximityPrize.SubmissionBinaryLower.Join70A32
import ProximityPrize.SubmissionBinaryLower.JoinRanges70
import ProximityPrize.SubmissionBinaryLower.ScoreBands69
import ProximityPrize.SubmissionBinaryLower.BranchA32Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchF32Cert0x66


import ProximityPrize.SubmissionBinaryLower.H16PassP267



import ProximityPrize.SubmissionBinaryLower.BranchE128Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchE256Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert1x66
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert2x66

import ProximityPrize.SubmissionBinaryLower.BranchE64Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchG128Cert0x66
import ProximityPrize.SubmissionBinaryLower.StationaryE64Fit65
import ProximityPrize.SubmissionBinaryLower.BranchP64Cert0x66
import ProximityPrize.SubmissionBinaryLower.StationaryP64Fit65
import ProximityPrize.SubmissionBinaryLower.StationaryE256Bound64
import ProximityPrize.SubmissionBinaryLower.StationaryG32Bound64
import ProximityPrize.SubmissionBinaryLower.StationaryP128Bound64
import ProximityPrize.SubmissionBinaryLower.StableA6463
import ProximityPrize.SubmissionBinaryLower.StableE12863
import ProximityPrize.SubmissionBinaryLower.StableE3263
import ProximityPrize.SubmissionBinaryLower.StableE6463
import ProximityPrize.SubmissionBinaryLower.StableF6463
import ProximityPrize.SubmissionBinaryLower.ScoreSiteP64x60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteG128x60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteG32x60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteA32x60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE64x60
import ProximityPrize.SubmissionBinaryLower.ScoreEarly60
import ProximityPrize.SubmissionBinaryLower.ScoreCaseG64x60
import ProximityPrize.SubmissionBinaryLower.ScoreCaseF32x60
import ProximityPrize.SubmissionBinaryLower.ScoreCaseF128x60
import ProximityPrize.SubmissionBinaryLower.ScoreCaseP32x60
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 1950000
set_option maxRecDepth 6600
variable {x:ℕ→ℚ} {z back:ℚ}
section
theorem caseP128x60 {P:ℤ} (hp:128≤P) (level:Levels53 P) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have Join70P128u76big:=prices ⟨31204381,15602316,-24569925,6043689,6241874,-12284962,-3962981,0,594662,15672942,0,5000000000,-3021694,681746,123867,247734,297179⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70P128u76big hp⟩
  norm_num[Line53.total,Line53.offset] at Join70P128u76big
  have Join70P128u76short:=prices ⟨31204381,15602316,-24569925,6043698,6241864,-12284962,-3963022,0,594707,18403019,0,5000000000,-3021671,742901,123862,247752,297170⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70P128u76short hp⟩
  norm_num[Line53.total,Line53.offset] at Join70P128u76short
  have Join70P128u89big:=prices ⟨150000450,87223937,-134840195,33166563,34254135,-67420097,-21748435,0,3262315,85906367,0,5000000000,-16583131,3742280,679639,1359277,1631133⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70P128u89big hp⟩
  norm_num[Line53.total,Line53.offset] at Join70P128u89big
  have Join70P128u89tiny:=prices ⟨150000450,87223937,-134840195,33166565,34254132,-67420097,-21748423,0,150000050,85907344,0,5000000000,-16583148,387933,679645,1359275,1631132⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70P128u89tiny hp⟩
  norm_num[Line53.total,Line53.offset] at Join70P128u89tiny
  have fine64:=band.fine hp
  have prP128tall84:=prices ⟨150000450,87518778,-134840195,33166443,34254254,-67420097,-21485530,0,2522329,50,0,5000000000,-16368365,4438472,564222,1343151,1680345⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certP128tall84 hp⟩
  norm_num[Line53.total,Line53.offset] at prP128tall84
  have mark0:=prices ⟨31351801,15676026,-24569925,6014660,6270902,-3106489,-3958896,0,544855,50,0,5000000000,-2990960,746944,110522,237265,306188⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stP128high0x64 hp⟩
  norm_num[Line53.total,Line53.offset] at mark0
  have mark1:=prices ⟨33638215,1819232,-29684566,7372929,7469954,-3691073,-4841122,0,652177,50,0,5000000000,-3535871,876866,131375,250773,376351⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stP128range0x64 hp⟩
  norm_num[Line53.total,Line53.offset] at mark1
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨250123908,115228183,-420346023,103865173,107965017,-211830150,-68976822,0,9436059,158556276,0,5000000000,-50642028,12338526,1932798,3865596,5284064⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP128x0x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP128x1x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have P128high0Price:=prices ⟨31351801,15676026,-24569925,6043969,6241593,-9546152,-3962559,0,594366,12925190,0,5000000000,-3022041,54700,123911,247615,297267⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperP1280x66 hp⟩
  norm_num[Line53.total,Line53.offset] at P128high0Price
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · by_cases high71:2048≤P
      · have px71:2048≤(P:ℚ):=by exact_mod_cast high71
        have fi71:=band.fine2048 high71
        linarith only[b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,gate.short41b,band.cc,band.xx,fee,mark1,p0,band.mn,px71,fi71]
      · have row_P128_92:=prices ⟨227275727,3000,-214840750,88521965,89050853,-44120268,-57757872,0,7442177,5000,0,15648490,-42288581,100,1611854,2800336,4591072⟩ ⟨by decide,by decide,by decide,by
          rw[ite_eq_right (by decide)]
          have hl71:P=128 ∨ P=256 ∨ P=512 ∨ P=1024:=by unfold Levels53 at level;omega
          rcases hl71 with rfl|rfl|rfl|rfl
          · exact joined71x92h128
          · exact joined71x92h256
          · exact joined71x92h512
          · exact joined71x92h1024⟩
        norm_num[Line53.total,Line53.offset] at row_P128_92
        linarith only[gate.short41b,gate.cross15,b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cc,band.xx,fee,fine64,pp,p0,row_P128_92]
    · rcases band.over128 level hp with small|tall
      · rcases rangeJoin70 band level hp with ⟨u70a,u70b,u70c,u70d,u70e⟩|⟨u70a,u70b,u70c,u70d⟩|⟨u70a,u70b⟩|⟨u70a,u70b⟩|u70a|⟨u70a,u70b,u70c⟩|⟨u70a,u70b,u70c⟩
        · linarith only[gate.wr72,b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,fee,Join70P128u76short,Join70P128u89tiny,pp,u70a,u70b,u70d,u70e]
        · linarith only[gate.wr72,b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.xx,fee,Join70P128u76big,Join70P128u89tiny,pp,u70a,u70b,u70d]
        · linarith only[gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cc,band.xx,fee,Join70P128u76short,Join70P128u89big,pp,mn,u70b]
        · linarith only[b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,gate.short63,band.cc,band.xx,fee,Join70P128u76big,Join70P128u89big,pp,p0,u70a,u70b]
        · linarith only[b.n3,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short63,band.cc,band.xx,fee,fine64,prP128tall84,pp,mn,p0,u70a]
        · linarith only[gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cc,band.xx,fee,Join70P128u76big,Join70P128u89big,u70a,u70b,u70c]
        · linarith only[gate.wr72,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,fee,Join70P128u76big,Join70P128u89big,u70a,u70b,u70c,band.mn]
      · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short63,band.cc,band.xx,fee,fine64,pp,mn,p0,tall,prP128tall84]
    · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,gate.cross3,band.cc,band.xx,fee,pp,mn,p1]
    · have fin72x0:=prices ⟨21875003000,5937503000,-24999997000,6163110945,6336889455,-2949119771,-4066214977,0,558806608,120,0,50000000200,-2998601922,10,107495765,230885005,312660674⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpaygen71P128x179 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at fin72x0
      linarith only[gate.wr72,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,fee,fine64,prP128tall84,mark1,pp,p0,fin72x0]
    · linarith only[b.n3,b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,mark1,p1,P128high0Price]
    · rcases gate.crossCubic with cubicRoom|cubicPaid
      · linarith only[b.n3,b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark1,p1,cubicRoom]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,fee,pp,mn,p1,cubicPaid]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark1,p1]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,pp,mn,band.cap,band.cc,band.xx,fee,gate.short41b,gate.short63,fine64,mark1,p0]
    · linarith only[b.n3,b.n0,b.p9,b.p13,b.p16,b.p17,b.r3,pp,mn,band.cc,band.xx,fee,gate.cross3,gate.cross15,fine64,mark0,mark1,p0,p1]
    · linarith only[b.hz,b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.r2,b.r3,pp,mn,band.cc,band.xx,fee,gate.short41b,gate.cross15,fine64,p0]
    · rcases band.over128 level hp with more69|more69
      · rcases rangeJoin70 band level hp with ⟨u70a,u70b,u70c,u70d,u70e⟩|⟨u70a,u70b,u70c,u70d⟩|⟨u70a,u70b⟩|⟨u70a,u70b⟩|u70a|⟨u70a,u70b,u70c⟩|⟨u70a,u70b,u70c⟩
        · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,gate.short63,fee,Join70P128u76short,Join70P128u89tiny,pp,u70a,u70b,u70d,u70e]
        · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,gate.short63,band.xx,fee,Join70P128u76big,Join70P128u89tiny,pp,u70a,u70b,u70d]
        · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,gate.short63,band.cc,band.xx,fee,Join70P128u76big,Join70P128u89big,pp,u70a,u70b]
        · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,gate.short63,band.cc,band.xx,fee,Join70P128u76big,Join70P128u89big,prP128tall84,pp,u70b]
        · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short63,band.cc,band.xx,fee,fine64,prP128tall84,pp,mn,p0,u70a]
        · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,gate.short63,band.cc,band.xx,fee,Join70P128u76big,Join70P128u89big,prP128tall84,u70a,u70c]
        · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short63,band.cc,band.xx,fee,Join70P128u76big,Join70P128u89big,u70a,u70b,u70c,band.mn]
      · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short63,band.cc,band.xx,fee,fine64,prP128tall84,pp,mn,p0,more69]
    · left
      linarith only[b.n3,b.n0,b.p9,b.p13,b.p16,b.p17,b.r3,pp,mn,band.cc,band.xx,fee,gate.cross3,gate.cross15,fine64,mark0,mark1,p0,p1]
  · rw[max_eq_right cut] at fee
    constructor
    · by_cases high71:2048≤P
      · have px71:2048≤(P:ℚ):=by exact_mod_cast high71
        have fi71:=band.fine2048 high71
        linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,gate.short41b,band.cc,band.xx,fee,mark1,p0,cut,band.mn,px71,fi71]
      · have row_P128_92:=prices ⟨227275727,3000,-214840750,88521965,89050853,-44120268,-57757872,0,7442177,5000,0,15648490,-42288581,100,1611854,2800336,4591072⟩ ⟨by decide,by decide,by decide,by
          rw[ite_eq_right (by decide)]
          have hl71:P=128 ∨ P=256 ∨ P=512 ∨ P=1024:=by unfold Levels53 at level;omega
          rcases hl71 with rfl|rfl|rfl|rfl
          · exact joined71x92h128
          · exact joined71x92h256
          · exact joined71x92h512
          · exact joined71x92h1024⟩
        norm_num[Line53.total,Line53.offset] at row_P128_92
        linarith only[gate.short41b,gate.cross15,b.hz,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cap,band.cc,band.xx,fee,pp,mn,cut,row_P128_92]
    · rcases band.over128 level hp with small|tall
      · rcases rangeJoin70 band level hp with ⟨u70a,u70b,u70c,u70d,u70e⟩|⟨u70a,u70b,u70c,u70d⟩|⟨u70a,u70b⟩|⟨u70a,u70b⟩|u70a|⟨u70a,u70b,u70c⟩|⟨u70a,u70b,u70c⟩
        · linarith only[gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,fee,Join70P128u76short,Join70P128u89tiny,pp,cut,u70a,u70b,u70c,u70d,u70e]
        · linarith only[gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.xx,fee,Join70P128u76big,Join70P128u89tiny,pp,cut,u70a,u70b,u70c,u70d]
        · linarith only[gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,Join70P128u76short,Join70P128u89big,pp,mn,cut,u70b]
        · linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,band.xx,fee,Join70P128u76big,Join70P128u89big,pp,mn,p0,cut,u70a,u70b]
        · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,band.xx,fee,fine64,prP128tall84,pp,mn,p0,cut,u70a]
        · linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,band.xx,fee,Join70P128u76big,Join70P128u89big,mark1,cut,u70a,u70b,u70c,band.mn]
        · linarith only[gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,Join70P128u76big,Join70P128u89big,cut,u70a,u70b,u70c,band.mn]
      · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,band.xx,fee,fine64,pp,mn,p0,cut,tall,prP128tall84]
    · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,gate.cross3,band.cc,band.xx,fee,pp,mn,p1,cut]
    · have fin72x0:=prices ⟨21875003000,5937503000,-24999997000,6163110945,6336889455,-2949119771,-4066214977,0,558806608,120,0,50000000200,-2998601922,10,107495765,230885005,312660674⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpaygen71P128x179 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at fin72x0
      linarith only[gate.wr72,gate.short63,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,fee,prP128tall84,pp,mn,cut,fin72x0]
    · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark0,mark1,p1,P128high0Price]
    · rcases gate.crossCubic with cubicRoom|cubicPaid
      · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark1,p1,cubicRoom]
      · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cc,band.xx,fee,pp,mn,p1,cut,cubicPaid]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark1,p1]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,gate.short63,fine64,mark1,p0]
    · linarith only[b.n3,b.n0,b.p8,b.p9,b.p11,b.p17,pp,mn,band.cc,band.xx,fee,cut,gate.cross3,fine64,mark0,mark1,p0,p1]
    · linarith only[b.hz,b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.r1,pp,mn,band.cc,band.xx,fee,cut,gate.short41b,gate.cross15,fine64,p0]
    · rcases band.over128 level hp with more69|more69
      · rcases rangeJoin70 band level hp with ⟨u70a,u70b,u70c,u70d,u70e⟩|⟨u70a,u70b,u70c,u70d⟩|⟨u70a,u70b⟩|⟨u70a,u70b⟩|u70a|⟨u70a,u70b,u70c⟩|⟨u70a,u70b,u70c⟩
        · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,fee,Join70P128u76short,Join70P128u89tiny,pp,cut,u70a,u70b,u70c,u70d,u70e]
        · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.xx,fee,Join70P128u76big,Join70P128u89tiny,pp,cut,u70a,u70b,u70c,u70d]
        · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,band.xx,fee,Join70P128u76big,Join70P128u89big,pp,mn,cut,u70a,u70b]
        · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,band.xx,fee,Join70P128u76big,Join70P128u89big,prP128tall84,pp,mn,cut,u70b]
        · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,band.xx,fee,fine64,prP128tall84,pp,mn,p0,cut,u70a]
        · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,band.xx,fee,Join70P128u76big,Join70P128u89big,prP128tall84,cut,u70a,u70c,band.mn]
        · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,band.xx,fee,Join70P128u76big,Join70P128u89big,cut,u70a,u70b,u70c,band.mn]
      · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,band.xx,fee,fine64,prP128tall84,pp,mn,p0,cut,more69]
    · left
      linarith only[b.n3,b.n0,b.p8,b.p9,b.p11,b.p17,pp,mn,band.cc,band.xx,fee,cut,gate.cross3,fine64,mark0,mark1,p0,p1]

end
section
private theorem scoreMiddle128x70 {P:ℤ} {z y j c x:ℚ} (band:Band53 P z y j c x) (h:P=128):
 (y≤6144 ∧ j≤550) ∨ (y≤6144 ∧ 2*j+1370≤y) ∨ (6400≤y ∧ 2*j+2000≤y) ∨ 8192≤y:=by
 rcases band.middle128 h with low|top|mid
 ·rcases band.price128 h with a|⟨_,_,a⟩|⟨_,_,a⟩|⟨_,_,a⟩|⟨_,_,a⟩|⟨_,_,a⟩|⟨_,_,a,_⟩|⟨_,a,_⟩|a
  ·exact .inl ⟨low,by linarith only[a,band.cap]⟩
  ·exact .inl ⟨low,by linarith only[a]⟩
  ·exact .inl ⟨low,by linarith only[a]⟩
  ·exact .inl ⟨low,by linarith only[a]⟩
  ·exact .inl ⟨low,by linarith only[a]⟩
  ·exact .inl ⟨low,by linarith only[a]⟩
  ·exact .inl ⟨low,a⟩
  ·exact .inr (.inl ⟨low,a⟩)
  ·linarith only[low,a]
 ·exact .inr (.inr (.inr top))
 ·exact .inr (.inr (.inl mid))

private theorem scoreMiddle256x70 {P:ℤ} {z y j c x:ℚ} (band:Band53 P z y j c x) (h:P=256):
 (y=512 ∧ j≤1 ∧ z=0 ∧ c≤0 ∧ x≤0) ∨ (1024≤y ∧ 2*j+510≤y) ∨ 5120≤y:=by
 rcases band.p256 h with a|⟨u,v,_⟩|⟨u,v⟩|⟨u,_,v⟩|⟨u,_,v⟩|⟨u,_,v⟩|u
 ·exact .inl a
 ·exact .inr (.inl ⟨by linarith only[u],by linarith only[u,v]⟩)
 ·exact .inr (.inl ⟨by linarith only[u],by linarith only[u,v]⟩)
 ·exact .inr (.inl ⟨by linarith only[u],by linarith only[u,v]⟩)
 ·exact .inr (.inl ⟨by linarith only[u],by linarith only[u,v]⟩)
 ·exact .inr (.inl ⟨by linarith only[u],by linarith only[u,v]⟩)
 ·exact .inr (.inr u)

private theorem scoreMiddle512x70 {P:ℤ} {z y j c x:ℚ} (band:Band53 P z y j c x) (lev:Levels53 P) (h:512≤P):
 2*j+1016≤y:=by
 have ge:512≤(P:ℚ):=by exact_mod_cast h
 have finish (lo:4096≤y):2*j+1016≤y:=by linarith only[lo,band.fine512 h,band.mn,ge]
 have parts:P=512∨P=1024∨2048≤P:=by unfold Levels53 at lev;omega
 rcases parts with eq|eq|high
 ·rcases band.p512 eq with ⟨a,c,_⟩|⟨a,c,_⟩|⟨a,c⟩|⟨a,c,_⟩|a
  ·linarith only[a,c]
  ·linarith only[a,c]
  ·linarith only[a,c]
  ·linarith only[a,c,band.zn]
  ·exact finish (by linarith only[a])
 ·rcases band.p1024 eq with ⟨a,c,_⟩|a
  ·linarith only[a,c]
  ·exact finish a
 ·have big:2048≤(P:ℚ):=by exact_mod_cast high
  exact finish (by linarith only[big,band.zn,band.mn])

set_option maxHeartbeats 7900000 in
theorem caseG128x60 {P:ℤ} (hp:128≤P) (level:Levels53 P) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:MixWitness62 P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,w2,band,fee,prices,mfee,_,jB72,j72,duo⟩:=w
  have fine64:=band.fine hp
  have mark0:=prices ⟨32703153,1351701,-29139949,6547841,8022734,-5139069,-3999576,0,225362,50,0,5000000000,-4204193,21,392457,2639,291833⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG128range0x64 hp⟩
  norm_num[Line53.total,Line53.offset] at mark0
  have mark1:=prices ⟨31351801,15676026,-24569925,5369850,6915713,-4480624,-3340829,0,188332,50,0,5000000000,-3594473,20,328055,0,253589⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG128high0x64 hp⟩
  norm_num[Line53.total,Line53.offset] at mark1
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨251506889,109817879,-415363707,91490545,116191358,-188305586,-57079708,0,3264103,113197927,0,5000000000,-59936693,20,5566440,0,4250860⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x0x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x1x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have c0:=prices ⟨1003615034,401807687,-564456898,206027533,260852255,-466879188,-124362507,0,7269733,50,0,150000500,-139195225,0,13512666,228177,9384453⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableG128_0_63 hp⟩
  norm_num[Line53.total,Line53.offset] at c0
  have G128high0Price:=prices ⟨31351801,15676026,-24569925,5401753,6883809,-12284962,-3330223,0,223327,15692015,0,5000000000,-3648014,20,348395,0,250498⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperG1280x66 hp⟩
  norm_num[Line53.total,Line53.offset] at G128high0Price
  have G128high1Price:=prices ⟨31351801,15676026,-24569925,5365409,6920154,-12284962,-3297484,0,150898,50,0,5000000000,-3590669,20,327308,0,253499⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperG1281x66 hp⟩
  norm_num[Line53.total,Line53.offset] at G128high1Price
  have G128gapPrice:=prices ⟨73296875,31644963,-40885418,9973636,23064221,-11448876,-11202962,-5930454,705127,50,0,5000000000,-7159767,20,899566,0,395728⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planG128gapx66 hp⟩
  norm_num[Line53.total,Line53.offset] at G128gapPrice
  simp only[Fee53] at fee
  have l_Join70G128u145:=prices ⟨10000450,350,-9438278,3510745,4290117,-2742769,-2150216,0,121076,50,0,5000000000,-2239049,20,210649,0,155691⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact Join70G128u145 hp⟩
  norm_num[Line53.total,Line53.offset] at l_Join70G128u145
  have l_Join70G128u147big:=prices ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact Join70G128u147big hp⟩
  norm_num[Line53.total,Line53.offset] at l_Join70G128u147big
  have levels70:P=128∨P=256∨512≤P:=by unfold Levels53 at level;omega
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,band.cap,band.cc,fee,fine64,pp,mn,p0,l_Join70G128u145]
    · rcases levels70 with heq|heq|large
      · have hh:(P:ℚ)=128:=by exact_mod_cast heq
        have l_quota70g147h128small:=prices ⟨31203934204,15601968602,-24570021570,5432177391,6852850894,-4430800756,-3337834626,0,300611302,16715818041,0,100000006000,-3691263584,100,363242458,0,248699972⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g147h128small⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g147h128small
        rcases scoreMiddle128x70 band heq with ⟨geom0,geom1⟩|⟨geom0,geom1⟩|⟨geom0,geom1⟩|geom0
        ·linarith only[band.xx,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,gate.short63,band.cc,fee,mark0,pp,mn,p0,l_quota70g147h128small,geom1]
        ·linarith only[gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cc,fee,pp,mn,l_Join70G128u147big,geom0,geom1]
        ·linarith only[b.n3,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short63,band.cc,fee,pp,mn,p0,G128high0Price,geom0,geom1]
        ·linarith only[b.n3,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short63,band.cc,fee,fine64,pp,mn,p0,G128high1Price,geom0]
      · have hh:(P:ℚ)=256:=by exact_mod_cast heq
        have fine256:=band.fine256 (by omega)
        have ge:256≤(P:ℚ):=by exact_mod_cast (show 256≤P by omega)
        have l_quota70g147h256three:=prices ⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g147h256three⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g147h256three
        have l_quota70g147h256two:=prices ⟨31203934204,15601968602,-24570021570,5404311547,6880716738,-12285012285,-3327831874,0,100000000000,16170597853,0,100000006000,-3652934405,100000000100,350296949,0,250194735⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g147h256two⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g147h256two
        rcases scoreMiddle256x70 band heq with ⟨geom0,geom1,geom2,geom3,geom4⟩|⟨geom0,geom1⟩|geom0
        ·have cast72:(P:ℚ)=256:=by exact_mod_cast heq
         linarith only[gate.wr72,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,fee,cast72,l_quota70g147h256two,geom0,geom1,geom2,geom3]
        ·have cast72:(P:ℚ)=256:=by exact_mod_cast heq
         linarith only[gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cc,fee,cast72,l_quota70g147h256three,geom0,geom1,band.mn]
        ·linarith only[b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.short63,band.cc,fee,p0,hh,fine256,l_quota70g147h256three,geom0,band.mn]
      · have ge:512≤(P:ℚ):=by exact_mod_cast large
        have fine256:=band.fine256 (by omega)
        have geom0:=scoreMiddle512x70 band level large
        linarith only[gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cc,fee,l_Join70G128u147big,ge,fine256,geom0,band.mn]
    · linarith only[b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p0,p1,G128gapPrice]
    · have fin72x0:=prices ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,50000000000,16411862820,0,50000000200,-3669129847,10,345992010,0,253906890⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpaygen71G128x308b0 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at fin72x0
      have fin72x1:=prices ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,242732653,16411862820,0,200,-3669129847,10,345992010,0,253906890⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpaygen71G128x308b1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at fin72x1
      rcases rangeJoin70 band level hp with ⟨step710,step711,step712,step713,step714⟩|⟨step710,step711,step712,step713⟩|⟨step710,step711⟩|⟨step710,step711⟩|step710|⟨step710,step711,step712⟩|⟨step710,step711,step712⟩
      ·linarith only[gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,fee,pp,l_Join70G128u147big,fin72x0,step711,step712,step713,step710]
      ·linarith only[gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,fee,pp,l_Join70G128u147big,fin72x0,step711,step712,step713,step710]
      ·linarith only[gate.wr72,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,fee,pp,mn,l_Join70G128u147big,fin72x1,step710,step711]
      ·linarith only[gate.wr72,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,fee,mark0,pp,mn,p0,l_Join70G128u147big,step710,step711]
      ·linarith only[gate.wr72,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,fee,fine64,mark0,pp,mn,p0,step710]
      ·linarith only[gate.wr72,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,fee,mark0,p0,l_Join70G128u147big,band.mn,step710,step711,step712]
      ·linarith only[gate.wr72,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,fee,mark0,p0,band.mn,step710,step711,step712]
    · linarith only[b.n3,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,mark1,G128high1Price,G128gapPrice]
    · linarith only[b.n3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,fee,gate.cross3,mark1,G128high1Price,G128gapPrice]
    · linarith only[b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,p0,p1,G128gapPrice]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,pp,mn,band.cap,band.cc,band.xx,fee,gate.short41b,gate.short63,fine64,mark0,p0]
    · linarith only[b.n3,b.n0,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,pp,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,mark1,p1,G128high1Price,G128gapPrice]
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,pp,mn,band.cc,band.xx,fee,gate.short41b,fine64,p0,c0]
    · rcases levels70 with heq|heq|large
      · have hh:(P:ℚ)=128:=by exact_mod_cast heq
        have l_quota70g158h128mid:=prices ⟨27444720445,8722361722,-13484026484,2981182562,3760848180,-6742014742,-1831803643,0,164975483,13484034484,0,100000006000,-2025762747,100,199347461,0,136486545⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g158h128mid⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g158h128mid
        have l_quota70g158h128strong:=prices ⟨27444720445,8722361722,-13484026484,3006147007,3735883735,-6742014742,-1820156420,0,99685925,5143361072,0,100000006000,-1993128635,100,180754846,9426358,137981797⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g158h128strong⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g158h128strong
        have l_quota70g158h128top:=prices ⟨27444720445,8722361722,-13484026484,2997079796,3744950946,-6742014742,-1794504737,0,77465158,5000,0,100000006000,-1987180700,100,180212364,9358548,137584622⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g158h128top⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g158h128top
        rcases scoreMiddle128x70 band heq with ⟨geom0,geom1⟩|⟨geom0,geom1⟩|⟨geom0,geom1⟩|geom0
        ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short63,band.cap,band.cc,band.xx,fee,mark0,pp,mn,l_quota70g158h128mid,geom1]
        ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short63,band.cc,fee,pp,mn,p0,l_quota70g158h128mid,geom0,geom1]
        ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short63,band.cc,band.xx,fee,pp,mn,p0,l_quota70g158h128strong,l_quota70g158h128top,geom1]
        ·linarith only[gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cc,band.xx,fee,fine64,pp,mn,l_quota70g158h128top,geom0]
      · have hh:(P:ℚ)=256:=by exact_mod_cast heq
        have fine256:=band.fine256 (by omega)
        have ge:256≤(P:ℚ):=by exact_mod_cast (show 256≤P by omega)
        have l_quota70g147h256three:=prices ⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g147h256three⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g147h256three
        rcases scoreMiddle256x70 band heq with ⟨geom0,geom1,geom2,geom3,geom4⟩|⟨geom0,geom1⟩|geom0
        ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short63,fee,l_Join70G128u147big,hh,geom0,geom1,geom2,geom3]
        ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short63,band.cc,fee,hh,l_quota70g147h256three,geom0,geom1,band.mn]
        ·linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short63,band.cc,fee,band.mn,hh,fine256,l_quota70g147h256three,geom0]
      · have ge:512≤(P:ℚ):=by exact_mod_cast large
        have fine256:=band.fine256 (by omega)
        have geom0:=scoreMiddle512x70 band level large
        linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short63,band.cc,fee,l_Join70G128u147big,ge,fine256,geom0,band.mn]
    · left
      linarith only[b.n3,b.n0,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,pp,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,mark1,p1,G128high1Price,G128gapPrice]
  · rw[max_eq_right cut] at fee
    constructor
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,fee,fine64,pp,mn,p0,l_Join70G128u145,cut]
    · rcases levels70 with heq|heq|large
      · have hh:(P:ℚ)=128:=by exact_mod_cast heq
        have l_quota70g147h128small:=prices ⟨31203934204,15601968602,-24570021570,5432177391,6852850894,-4430800756,-3337834626,0,300611302,16715818041,0,100000006000,-3691263584,100,363242458,0,248699972⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g147h128small⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g147h128small
        rcases scoreMiddle128x70 band heq with ⟨geom0,geom1⟩|⟨geom0,geom1⟩|⟨geom0,geom1⟩|geom0
        ·linarith only[band.xx,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.short63,band.cc,fee,mark0,pp,mn,p0,cut,l_quota70g147h128small,geom1]
        ·linarith only[gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,fee,pp,mn,l_Join70G128u147big,cut,geom0,geom1]
        ·linarith only[b.n3,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,fee,pp,mn,p0,G128high0Price,cut,geom0,geom1]
        ·linarith only[b.n3,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,fee,fine64,pp,mn,p0,G128high1Price,cut,geom0]
      · have hh:(P:ℚ)=256:=by exact_mod_cast heq
        have fine256:=band.fine256 (by omega)
        have ge:256≤(P:ℚ):=by exact_mod_cast (show 256≤P by omega)
        have l_quota70g147h256three:=prices ⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g147h256three⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g147h256three
        rcases scoreMiddle256x70 band heq with ⟨geom0,geom1,geom2,geom3,geom4⟩|⟨geom0,geom1⟩|geom0
        ·have cast72:(P:ℚ)=256:=by exact_mod_cast heq
         linarith only[gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,fee,l_Join70G128u147big,cut,cast72,geom0,geom1,geom2,geom3]
        ·have cast72:(P:ℚ)=256:=by exact_mod_cast heq
         linarith only[gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,fee,cut,cast72,l_quota70g147h256three,geom0,geom1,band.mn]
        ·linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.short63,band.cc,fee,p0,cut,hh,fine256,l_quota70g147h256three,geom0,band.mn]
      · have ge:512≤(P:ℚ):=by exact_mod_cast large
        have fine256:=band.fine256 (by omega)
        have geom0:=scoreMiddle512x70 band level large
        linarith only[gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,fee,l_Join70G128u147big,cut,ge,fine256,geom0,band.mn]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p0,p1,G128gapPrice]
    · have fin72x0:=prices ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,50000000000,16411862820,0,50000000200,-3669129847,10,345992010,0,253906890⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpaygen71G128x308b0 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at fin72x0
      have fin72x1:=prices ⟨21875003000,5937503000,-24999997000,5541254825,6958745575,-12500000000,-3429088624,0,242732653,16411862820,0,200,-3669129847,10,345992010,0,253906890⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpaygen71G128x308b1 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at fin72x1
      rcases rangeJoin70 band level hp with ⟨step710,step711,step712,step713,step714⟩|⟨step710,step711,step712,step713⟩|⟨step710,step711⟩|⟨step710,step711⟩|step710|⟨step710,step711,step712⟩|⟨step710,step711,step712⟩
      ·linarith only[gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,fee,pp,l_Join70G128u147big,cut,fin72x0,step711,step712,step713,step710]
      ·linarith only[gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,fee,pp,l_Join70G128u147big,cut,fin72x1,step711,step712,step713,step710]
      ·linarith only[gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,fee,pp,mn,l_Join70G128u147big,cut,fin72x1,step710,step711]
      ·linarith only[gate.wr72,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,mark0,pp,mn,p0,l_Join70G128u147big,cut,step710,step711]
      ·linarith only[gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,fine64,mark0,pp,mn,p0,cut,step710]
      ·linarith only[gate.wr72,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,mark0,p0,l_Join70G128u147big,cut,band.mn,step710,step711,step712]
      ·linarith only[gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,mark0,p0,cut,band.mn,step710,step711,step712]
    · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark0,mark1,G128high1Price,G128gapPrice]
    · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,fee,cut,gate.cross3,mark1,G128high1Price,G128gapPrice]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark0,p0,p1,G128gapPrice]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,gate.short63,fine64,mark0,p0]
    · linarith only[b.n3,b.n0,b.p8,b.p9,b.p11,b.p17,pp,mn,band.cc,band.xx,fee,cut,gate.cross3,fine64,p0,p1,G128high1Price,G128gapPrice]
    · linarith only[b.n0,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,pp,mn,band.cc,band.xx,fee,cut,gate.short41b,fine64,p0,c0]
    · rcases levels70 with heq|heq|large
      · have hh:(P:ℚ)=128:=by exact_mod_cast heq
        have l_quota70g158h128mid:=prices ⟨27444720445,8722361722,-13484026484,2981182562,3760848180,-6742014742,-1831803643,0,164975483,13484034484,0,100000006000,-2025762747,100,199347461,0,136486545⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g158h128mid⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g158h128mid
        have l_quota70g158h128strong:=prices ⟨27444720445,8722361722,-13484026484,3006147007,3735883735,-6742014742,-1820156420,0,99685925,5143361072,0,100000006000,-1993128635,100,180754846,9426358,137981797⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g158h128strong⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g158h128strong
        have l_quota70g158h128top:=prices ⟨27444720445,8722361722,-13484026484,2997079796,3744950946,-6742014742,-1794504737,0,77465158,5000,0,100000006000,-1987180700,100,180212364,9358548,137584622⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g158h128top⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g158h128top
        rcases scoreMiddle128x70 band heq with ⟨geom0,geom1⟩|⟨geom0,geom1⟩|⟨geom0,geom1⟩|geom0
        ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cap,band.cc,band.xx,fee,mark0,pp,mn,cut,l_quota70g158h128mid,geom1]
        ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,fee,pp,mn,p0,cut,l_quota70g158h128mid,geom0,geom1]
        ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,band.xx,fee,pp,mn,p0,cut,l_quota70g158h128strong,l_quota70g158h128top,geom1]
        ·linarith only[gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,fine64,pp,mn,cut,l_quota70g158h128top,geom0]
      · have hh:(P:ℚ)=256:=by exact_mod_cast heq
        have fine256:=band.fine256 (by omega)
        have ge:256≤(P:ℚ):=by exact_mod_cast (show 256≤P by omega)
        have l_quota70g147h256three:=prices ⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact quota70g147h256three⟩
        norm_num[Line53.total,Line53.offset] at l_quota70g147h256three
        rcases scoreMiddle256x70 band heq with ⟨geom0,geom1,geom2,geom3,geom4⟩|⟨geom0,geom1⟩|geom0
        ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,fee,l_Join70G128u147big,cut,hh,geom0,geom1,geom2,geom3]
        ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,fee,cut,hh,l_quota70g147h256three,geom0,geom1,band.mn]
        ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,fee,cut,hh,fine256,l_quota70g147h256three,geom0,band.mn]
      · have ge:512≤(P:ℚ):=by exact_mod_cast large
        have fine256:=band.fine256 (by omega)
        have geom0:=scoreMiddle512x70 band level large
        linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,fee,l_Join70G128u147big,cut,ge,fine256,geom0,band.mn]
    · left
      linarith only[b.n3,b.n0,b.p8,b.p9,b.p11,b.p17,pp,mn,band.cc,band.xx,fee,cut,gate.cross3,fine64,p0,p1,G128high1Price,G128gapPrice]

end
section
theorem caseG32x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .g 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mark0:=prices ⟨35266273,2633261,-30632811,7130991,8186014,-15316406,-4349901,0,216028,10562446,0,5000000000,-4226529,20,478639,0,256891⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG32range0x64⟩
  norm_num[Line53.total,Line53.offset] at mark0
  have mark1:=prices ⟨31351801,15676026,-24569925,5465953,6819610,-12284962,-3221285,0,138180,7981269,0,5000000000,-3741856,20,383907,2944,244161⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG32high0x64⟩
  norm_num[Line53.total,Line53.offset] at mark1
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨245977845,109817879,-415363707,93948152,113733752,-70781547,-55979498,0,2561144,0,0,5000000000,-61012905,20,6278476,0,3988781⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x0x60⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1032950539,792508551,-954105272,245203487,549186489,-273167331,-266524267,-137093273,17001943,0,0,5000000000,-175254952,20,21889642,652568,9526523⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x1x60⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x2x60⟩
  norm_num[Line53.total,Line53.offset] at p2
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    have G32rangei0b068:=prices ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG32rangei0b0x68⟩
    norm_num[Line53.total,Line53.offset] at G32rangei0b068
    constructor
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,fee,gate.short41b,gate.cross13,p0,G32rangei0b068,short]
      · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cc,band.xx,fee,gate.short41b,p2,tall]
      · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cc,band.xx,fee,gate.short41b,gate.cross13,p0,p2,G32rangei0b068,step]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross15,mark1,G32rangei0b068,short]
      · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cc,band.xx,fee,gate.short41b,p2,tall]
      · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cc,band.xx,fee,gate.short41b,gate.cross15,mark1,G32rangei0b068,step]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,p1,p2]
    · rcases rangeJoin32x70 band with u70a|⟨u70a,u70b,u70c⟩|u70a|⟨u70a,u70b⟩
      · linarith only[b.n3,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,gate.cross15,band.cap,band.cc,fee,mn,p0,G32rangei0b068,u70a]
      · linarith only[b.n3,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,gate.cross15,band.cc,fee,mn,p0,G32rangei0b068,u70b,u70c]
      · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,band.cc,band.xx,fee,mn,p2,u70a]
      · linarith only[b.n3,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,gate.cross15,band.cc,band.xx,fee,mn,p0,p2,G32rangei0b068,u70b]
    · linarith only[b.n3,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark1,p0,p1,p2]
    · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,p0,p1,p2]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark0,p1,p2]
    · rcases band.layer32 rfl with next69|next69|next69
      · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.cross15,gate.crossFour68,band.cap,band.cc,fee,mn,G32rangei0b068,next69]
      · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,band.cc,band.xx,fee,mn,p2,next69]
      · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,gate.cross15,band.cc,band.xx,fee,mark0,mn,p2,G32rangei0b068,next69]
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark1,p0,p1,p2]
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.short41b,mark0,p2]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,mn,band.cap,band.cc,fee,gate.short63,gate.cross15,G32rangei0b068,short]
      · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,mn,band.cc,band.xx,fee,gate.short41b,p2,tall]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,gate.cross15,band.cc,band.xx,fee,mark1,mn,G32rangei0b068,step]
    · left
      linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,mark1,p0,p1,p2]
  · rw[max_eq_right cut] at fee
    have G32rangei0b068:=prices ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG32rangei0b0x68⟩
    norm_num[Line53.total,Line53.offset] at G32rangei0b068
    constructor
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,fee,cut,gate.short41b,gate.cross13,p0,G32rangei0b068,short]
      · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,fee,cut,gate.short41b,p2,tall]
      · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,fee,cut,gate.short41b,gate.cross13,p0,p2,G32rangei0b068,step]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross15,mark1,G32rangei0b068,short]
      · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,fee,cut,gate.short41b,p2,tall]
      · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,fee,cut,gate.short41b,gate.cross15,mark1,G32rangei0b068,step]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark0,p1,p2]
    · rcases rangeJoin32x70 band with u70a|⟨u70a,u70b,u70c⟩|u70a|⟨u70a,u70b⟩
      · linarith only[b.n3,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cap,band.cc,fee,mn,p0,cut,G32rangei0b068,u70a]
      · linarith only[b.n3,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cc,fee,mn,p0,cut,G32rangei0b068,u70b,u70c]
      · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cc,band.xx,fee,mn,p2,cut,u70a]
      · linarith only[b.n3,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cc,band.xx,fee,mn,p0,p2,cut,G32rangei0b068,u70b]
    · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark1,p0,p1,p2]
    · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark0,p0,p1,p2]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark0,p1,p2]
    · rcases band.layer32 rfl with next69|next69|next69
      · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.cross15,gate.crossFour68,band.cap,band.cc,fee,mn,cut,G32rangei0b068,next69]
      · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cc,band.xx,fee,mn,p2,cut,next69]
      · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cc,band.xx,fee,mark0,mn,p2,cut,G32rangei0b068,next69]
    · linarith only[b.n3,b.n0,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark1,p0,p1,p2]
    · linarith only[b.n0,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,mark0,p2]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,fee,cut,gate.short63,gate.cross15,G32rangei0b068,short]
      · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,fee,cut,gate.short41b,p2,tall]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cc,band.xx,fee,mark1,mn,cut,G32rangei0b068,step]
    · left
      linarith only[b.n3,b.n0,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,mark1,p0,p1,p2]

end
section
theorem caseP64x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have Join70P64u298low:=prices ⟨34805262,2399847,-30426064,7450674,7762958,17529310,-4931132,2357837,852111,50,0,5000000000,-3821275,1085719,248994,89960,425911⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70P64u298low⟩
  norm_num[Line53.total,Line53.offset] at Join70P64u298low
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨298262753,109817879,-415363707,102202596,105479308,-135875186,-68636716,0,9991474,83547741,0,5000000000,-48871723,10511091,1579502,3481622,5351479⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP64x0x60⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨318909531,204880126,-321993049,82544294,125419409,-153391497,-76910391,-24254499,10101325,0,0,5000000000,-38959972,20,1255291,4726359,3293293⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP64x1x60⟩
  norm_num[Line53.total,Line53.offset] at p1
  have caprange:=prices ⟨35266273,2633261,-30632811,7575410,7741595,-15316406,-5080118,0,616732,11450859,0,5000000000,-3505199,828468,103768,176691,426684⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capP64rangex65⟩
  norm_num[Line53.total,Line53.offset] at caprange
  have capvariation:=prices ⟨276216666,88108458,-134840195,32258905,35161792,-67420097,-23000984,0,3691220,32970528,0,5000000000,-15196810,20,328127,1588746,1519686⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capP64variationx65⟩
  norm_num[Line53.total,Line53.offset] at capvariation
  have P64high0Price:=prices ⟨31351801,15676026,-24569925,5890677,6394885,-12284962,-4225125,0,749309,9190608,0,5000000000,-2774238,20,59686,290323,277429⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperP640x66⟩
  norm_num[Line53.total,Line53.offset] at P64high0Price
  have P64volumePrice:=prices ⟨80652459,30323473,-47251074,19304718,19813251,-39117368,-12163137,2335810,1257436,50,0,5000000000,-9775631,20,420693,664315,1019641⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capP64volumex65⟩
  norm_num[Line53.total,Line53.offset] at P64volumePrice
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    have P64gapi0b068:=prices ⟨86774549,38383218,-47500848,14066687,24316731,-27838845,-13772407,-5271987,1649294,16911715,0,5000000000,-7722151,20,574557,460158,673916⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP64gapi0b0x68⟩
    norm_num[Line53.total,Line53.offset] at P64gapi0b068
    have P64lowi0b068:=prices ⟨10000450,350,-9408920,3846751,3929849,-7776000,-2611683,0,297605,5818668,0,5000000000,-1723971,20,44687,76814,220804⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP64lowi0b0x68⟩
    norm_num[Line53.total,Line53.offset] at P64lowi0b068
    constructor
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,gate.short41b,gate.cross13,band.cap,band.cc,band.xx,fee,p0,P64volumePrice,P64lowi0b068]
    · linarith only[gate.wr72,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,fee,p0,capvariation,P64high0Price]
    · linarith only[b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p0,p1,P64gapi0b068]
    · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.short41b,gate.cross15,p0,caprange,P64volumePrice]
    · linarith only[b.n3,b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,fee,gate.cross3,p0,p1,P64high0Price,P64gapi0b068]
    · linarith only[b.n3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,fee,gate.cross3,p1,P64high0Price,P64gapi0b068]
    · linarith only[b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p0,p1,P64gapi0b068]
    · rcases band.price64 rfl with u70a|u70a|⟨_,_,u70a,u70b⟩
      · linarith only[b.n3,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short63,gate.cross15,band.cap,band.cc,band.xx,fee,mn,P64high0Price,Join70P64u298low,u70a]
      · linarith only[b.n3,u70a,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,fee,capvariation,P64volumePrice]
      · have fin72x0:=prices ⟨11569623253,784813127,-10210967464,2498004044,2607481588,-5105485232,-1797455892,0,316535647,7402002839,0,50000000200,-1103804826,101663167,18848923,73186942,134808085⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpayP64x534⟩
        norm_num[Line53.total,Line53.offset] at fin72x0
        linarith only[gate.short41b,gate.wr72,gate.cross15,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,fee,Join70P64u298low,mn,p0,u70b,fin72x0]
    · linarith only[b.n0,b.n3,b.p9,b.p13,b.p14,b.p16,b.r3,band.cap,band.cc,band.xx,fee,gate.cross3,gate.cross15,p0,p1,capvariation,P64volumePrice]
    · linarith only[b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r2,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.short41b,gate.cross15,P64volumePrice]
    · rcases band.price64 rfl with u70a|u70a|⟨_,_,u70a,u70b⟩
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,gate.short63,band.cap,band.cc,band.xx,fee,P64high0Price,u70a]
      · linarith only[b.n3,u70a,b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,fee,capvariation,P64volumePrice]
      · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,gate.short63,band.cc,band.xx,fee,P64high0Price,u70a,u70b]
    · left
      linarith only[b.n0,b.n3,b.p9,b.p13,b.p14,b.p16,b.r3,band.cap,band.cc,band.xx,fee,gate.cross3,gate.cross15,p0,p1,capvariation,P64volumePrice]
  rw[max_eq_right cut] at fee
  have P64gapi0b068:=prices ⟨86774549,38383218,-47500848,14066687,24316731,-27838845,-13772407,-5271987,1649294,16911715,0,5000000000,-7722151,20,574557,460158,673916⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP64gapi0b0x68⟩
  norm_num[Line53.total,Line53.offset] at P64gapi0b068
  have P64lowi0b068:=prices ⟨10000450,350,-9408920,3846751,3929849,-7776000,-2611683,0,297605,5818668,0,5000000000,-1723971,20,44687,76814,220804⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP64lowi0b0x68⟩
  norm_num[Line53.total,Line53.offset] at P64lowi0b068
  constructor
  · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,gate.short41b,band.cap,band.cc,band.xx,fee,mn,p0,cut,P64lowi0b068]
  · linarith only[gate.wr72,gate.cross15,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,fee,Join70P64u298low,mn,p0,P64high0Price,cut]
  · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p0,p1,P64gapi0b068]
  · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,gate.cross15,p0,caprange,P64volumePrice]
  · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p0,P64high0Price,P64gapi0b068]
  · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,P64high0Price,P64gapi0b068]
  · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p0,p1,P64gapi0b068]
  · rcases band.price64 rfl with u70a|u70a|⟨_,_,u70a,u70b⟩
    · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,gate.cross15,band.cap,band.cc,band.xx,fee,mn,P64high0Price,cut,Join70P64u298low,u70a]
    · linarith only[b.n3,u70a,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,fee,mn,capvariation,P64volumePrice,cut]
    · have fin72x0:=prices ⟨11569623253,784813127,-10210967464,2498004044,2607481588,-5105485232,-1797455892,0,316535647,7402002839,0,50000000200,-1103804826,101663167,18848923,73186942,134808085⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpayP64x534⟩
      norm_num[Line53.total,Line53.offset] at fin72x0
      linarith only[gate.short41b,gate.wr72,gate.cross15,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,Join70P64u298low,mn,p0,cut,u70b,fin72x0]
  · linarith only[b.n3,b.n0,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,gate.cross15,p0,p1,capvariation]
  · linarith only[b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,b.op1,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,gate.cross15,P64volumePrice]
  · rcases band.price64 rfl with u70a|u70a|⟨_,_,u70a,u70b⟩
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cap,band.cc,band.xx,fee,mn,P64high0Price,cut,u70a]
    · linarith only[b.n3,u70a,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,fee,mn,capvariation,P64volumePrice,cut]
    · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,band.cc,band.xx,fee,mn,P64high0Price,cut,u70a,u70b]
  · left
    linarith only[b.n3,b.n0,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,gate.cross15,p0,p1,capvariation]

end
section
theorem caseF64x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .f 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have Join70F64u354w0:=prices ⟨32402856,16200099,-25212982,5595685,7011406,6939190,-2429754,1178919,2153049,50,0,5000000000,-4877768,20,322372,0,119611⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70F64u354w0⟩
  norm_num[Line53.total,Line53.offset] at Join70F64u354w0
  have Join70F64u360:=prices ⟨34911842,2456046,-30632811,6982769,8334237,-5032273,-2950296,0,2585462,50,0,5000000000,-5653392,20,336105,0,143634⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70F64u360⟩
  norm_num[Line53.total,Line53.offset] at Join70F64u360
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨380730093,109819379,-415363107,91827719,115854784,-147998317,-38161470,0,34896208,0,0,5000002400,-78643705,320,5118518,0,1947018⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF64x0x60⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1271269658,1015172944,-1211290587,302142515,706380473,-605645304,-292000284,-119596666,100051681,267091658,0,5000000000,-268791915,35337996,25509784,0,5558427⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF64x1x60⟩
  norm_num[Line53.total,Line53.offset] at p1
  have c0:=prices ⟨100000360,350,-93793538,35526298,42053771,-25297564,-15340958,0,12954346,50,0,150000500,-28028758,0,1609579,0,719683⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableF64_0_63⟩
  norm_num[Line53.total,Line53.offset] at c0
  have c1:=prices ⟨313513874,156757107,-245700146,54133908,68716764,-122850073,-22681936,0,20827349,81661753,0,150000500,-47191225,0,3119778,0,1157072⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableF64_1_63⟩
  norm_num[Line53.total,Line53.offset] at c1
  have c2:=prices ⟨921810308,360905324,-526093084,201980718,233167213,-435147331,-78871641,0,65472412,50,0,150000500,-165066338,0,11187493,2920647,3718483⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableF64_2_63⟩
  norm_num[Line53.total,Line53.offset] at c2
  have caprange:=prices ⟨35266273,2633261,-30632811,6980509,8336497,-15316406,-2944634,0,2587473,10281452,0,5000000000,-5662033,20,337428,0,143746⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capF64rangex65⟩
  norm_num[Line53.total,Line53.offset] at caprange
  have F64gapPrice:=prices ⟨67687430,28840483,-38132058,5780003,25033018,-10426111,-11559606,-6204510,1371013,50,0,5000000000,-5265997,20,745277,0,76165⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planF64gapx66⟩
  norm_num[Line53.total,Line53.offset] at F64gapPrice
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    have F64areai0b068:=prices ⟨22557412,6278831,-25316356,5656995,7001783,-4221496,-2346552,0,2155822,50,0,5000000000,-4830350,20,309362,0,119765⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceF64areai0b0x68⟩
    norm_num[Line53.total,Line53.offset] at F64areai0b068
    constructor
    · linarith only[b.n3,b.hz,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,fee,gate.short41b,gate.cross13,p0,c0,F64areai0b068]
    · rcases band.price64 rfl with u70a|u70a|⟨_,_,u70a,u70b⟩
      · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,gate.cross15,band.cap,band.cc,fee,mn,Join70F64u354w0,u70a]
      · linarith only[b.n3,u70a,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,gate.short41b,band.cap,band.cc,band.xx,fee,p0,c2]
      · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,gate.short63,gate.cross15,band.cc,fee,mn,c1,F64areai0b068,Join70F64u354w0,u70b]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,mn,band.cap,band.cc,fee,gate.cross3,p1,c0,F64gapPrice]
    · linarith only[b.n3,b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,gate.cross13,band.cap,band.cc,fee,mn,p0,F64areai0b068]
    · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,mn,band.cap,band.cc,fee,gate.cross3,c1,F64gapPrice,F64areai0b068]
    · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cap,band.cc,fee,gate.cross3,p0,c1,F64gapPrice]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,mn,band.cap,band.cc,fee,gate.cross3,p1,c0,F64gapPrice]
    · have fin72x0:=prices ⟨11601606892,799835369,-10142051567,2363861577,2707166106,-5071027283,-1031705035,785945816,876791291,10914113949,0,50000000200,-1909364036,10,112011354,0,48710627⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpayF64x612b0⟩
      norm_num[Line53.total,Line53.offset] at fin72x0
      have fin72x1:=prices ⟨11569623253,784813127,-10210967464,2379629865,2725855767,-5105485232,-986428309,0,884747110,6667260352,0,50000000200,-1923385771,10,112201864,0,49152617⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpayF64x612b2⟩
      norm_num[Line53.total,Line53.offset] at fin72x1
      rcases band.price64 rfl with step710|step710|⟨_,_,step710,step711⟩
      ·linarith only[gate.cross15,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cap,band.cc,fee,Join70F64u354w0,mn,F64areai0b068,fin72x0,step710]
      ·by_contra! denied72
       linarith only[gate.short41b,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,band.xx,fee,p0,c2,band.mn,step710,denied72]
      ·linarith only[gate.short41b,gate.wr72,gate.cross15,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,fee,mn,p0,fin72x0,fin72x1,step711]
    · linarith only[b.n3,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p0,c2,F64gapPrice]
    · linarith only[b.n3,b.hz,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.short41b,gate.cross13,p0,c2]
    · rcases band.layer64 rfl with next69|next69|next69
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,gate.cross15,band.cap,band.cc,fee,Join70F64u354w0,mn,next69]
      · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,gate.short41b,band.cap,band.cc,band.xx,fee,p0,c2,next69]
      · linarith only[gate.wr72,gate.cross15,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,fee,Join70F64u354w0,mn,c1,next69]
    · left
      linarith only[b.n3,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p0,c2,F64gapPrice]
  · rw[max_eq_right cut] at fee
    have F64areai0b068:=prices ⟨22557412,6278831,-25316356,5656995,7001783,-4221496,-2346552,0,2155822,50,0,5000000000,-4830350,20,309362,0,119765⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceF64areai0b0x68⟩
    norm_num[Line53.total,Line53.offset] at F64areai0b068
    constructor
    · linarith only[b.n3,b.hz,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,fee,cut,gate.short41b,gate.cross13,p0,c0,F64areai0b068]
    · rcases band.price64 rfl with u70a|u70a|⟨_,_,u70a,u70b⟩
      · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cap,band.cc,fee,mn,cut,Join70F64u354w0,u70a]
      · linarith only[b.n3,u70a,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,band.xx,fee,mn,p0,c2,cut]
      · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.short63,gate.cross15,band.cc,fee,mn,c1,cut,F64areai0b068,Join70F64u354w0,u70b]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,fee,cut,gate.cross3,p1,c0,F64gapPrice]
    · linarith only[b.n3,b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross13,band.cap,band.cc,fee,mn,p0,cut,F64areai0b068]
    · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,fee,cut,gate.cross3,c1,F64gapPrice,F64areai0b068]
    · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,fee,cut,gate.cross3,c1,F64gapPrice]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,fee,cut,gate.cross3,p1,c0,F64gapPrice]
    · have fin72x0:=prices ⟨11601606892,799835369,-10142051567,2363861577,2707166106,-5071027283,-1031705035,785945816,876791291,10914113949,0,50000000200,-1909364036,10,112011354,0,48710627⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpayF64x612b0⟩
      norm_num[Line53.total,Line53.offset] at fin72x0
      have fin72x1:=prices ⟨11569623253,784813127,-10210967464,2379629865,2725855767,-5105485232,-986428309,0,884747110,6667260352,0,50000000200,-1923385771,10,112201864,0,49152617⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpayF64x612b2⟩
      norm_num[Line53.total,Line53.offset] at fin72x1
      rcases band.price64 rfl with step710|step710|⟨_,_,step710,step711⟩
      ·linarith only[gate.cross15,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,fee,Join70F64u354w0,mn,cut,F64areai0b068,fin72x0,step710]
      ·by_contra! denied72
       linarith only[gate.short41b,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,band.xx,fee,p0,c2,band.mn,step710,denied72]
      ·linarith only[gate.short41b,gate.wr72,gate.cross15,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,fee,mn,p0,cut,fin72x0,fin72x1,step711]
    · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p0,c2,F64gapPrice]
    · linarith only[b.n3,b.hz,b.n1,b.p8,b.p10,b.p11,b.p15,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,gate.cross13,p0,c2]
    · rcases band.price64 rfl with u70a|u70a|⟨_,_,u70a,u70b⟩
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,gate.cross15,band.cap,band.cc,fee,Join70F64u354w0,mn,cut,u70a]
      · linarith only[b.n3,u70a,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,band.xx,fee,mn,p0,c2,cut]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short63,gate.cross15,band.cc,fee,Join70F64u354w0,mn,c1,cut,u70b]
    · left
      linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p0,c2,F64gapPrice]

end
section
theorem caseA128x60 {P:ℤ} (hp:128≤P) (level:Levels53 P) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have fine64:=band.fine hp
  have mark0:=prices ⟨32703153,1351701,-29139949,7402007,7168567,-5893670,-1424432,0,4457824,50,0,5000000000,-6811545,2139752,365567,0,356622⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stA128range0x64 hp⟩
  norm_num[Line53.total,Line53.offset] at mark0
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨164695710,109817879,-415363707,101417763,106264140,-95367759,-21948038,0,62073600,10399821,0,5000000000,-95311540,30113978,5172620,0,5018993⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x0x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1393951072,1141820178,-1371387520,455341077,686478942,-439285811,-207018888,-108705092,261636317,0,0,5000000000,-434410131,125585452,30111643,0,20930906⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x1x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨181754480,141255196,-445024176,112044175,110468863,-222512398,-29209640,0,53641486,0,0,5000002400,-95128449,27094384,5683843,2132207,4515678⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA128x2x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p2
  have A128high0Price:=prices ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperA1280x66 hp⟩
  norm_num[Line53.total,Line53.offset] at A128high0Price
  have A128high1Price:=prices ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1081815,0,3846279,50,0,5000000000,-5834758,1846210,304833,0,307698⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact upperA1281x66 hp⟩
  norm_num[Line53.total,Line53.offset] at A128high1Price
  simp only[Fee53] at fee
  have caphigh:=prices ⟨31351801,15676026,-24569925,6142706,6142856,-5098531,-1124719,0,3844184,50,0,5000000000,-5834925,1845204,305504,0,307531⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capA128highx65 hp⟩
  norm_num[Line53.total,Line53.offset] at caphigh
  constructor
  · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,pp,mn,band.cap,band.cc,fee,fine64,gate.short41b,mark0,p0]
  · rcases band.over128 level hp with small|tall
    · linarith only[gate.wr72,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,fee,mark0,pp,mn,p0,A128high0Price,small]
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,pp,mn,band.cc,band.xx,fee,fine64,gate.short63,mark0,p2,A128high1Price,tall]
  · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,pp,mn,band.cc,fee,fine64,gate.cross3,p1,A128high1Price]
  · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,pp,mn,band.cap,band.cc,fee,gate.short63,mark0,p0,caphigh,A128high1Price]
  · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,pp,mn,band.cap,band.cc,fee,gate.cross3,mark0,p1,caphigh,A128high1Price]
  · rcases gate.crossCubic with cubicRoom|cubicPaid
    · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,pp,mn,band.cap,band.cc,fee,gate.cross3,mark0,caphigh,A128high1Price,cubicRoom]
    · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cap,band.cc,fee,pp,mn,p1,A128high1Price,caphigh,cubicPaid]
  · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,pp,mn,band.cc,band.xx,fee,fine64,gate.cross3,mark0,p1,p2]
  · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,pp,mn,band.cap,band.cc,fee,fine64,gate.short41b,gate.short63,mark0,p0]
  · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,pp,mn,band.cc,band.xx,fee,fine64,gate.cross3,p1,p2,A128high1Price]
  · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,pp,mn,band.cc,band.xx,fee,fine64,gate.short41b,p2,A128high1Price]
  · rcases rangeJoin70 band level hp with ⟨u70a,u70b,u70c,u70d,u70e⟩|⟨u70a,u70b,u70c,u70d⟩|⟨u70a,u70b⟩|⟨u70a,u70b⟩|u70a|⟨u70a,u70b,u70c⟩|⟨u70a,u70b,u70c⟩
    · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,gate.short63,fee,pp,A128high0Price,u70a,u70b,u70d]
    · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,gate.short63,fee,pp,A128high0Price,u70a,u70b,u70d]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short63,band.cc,fee,pp,mn,A128high0Price,u70a,u70b]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short63,band.cc,fee,pp,mn,A128high0Price,A128high1Price,u70b]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short63,band.cc,fee,fine64,pp,mn,A128high1Price,u70a]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short63,band.cc,fee,A128high0Price,A128high1Price,u70a,u70c,band.mn]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short63,band.cc,fee,A128high0Price,u70a,u70b,u70c,band.mn]
  · left
    linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,pp,mn,band.cc,band.xx,fee,fine64,gate.cross3,p1,p2,A128high1Price]

end
section
theorem caseA32x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have Join70A32u457w1:=prices ⟨8002633,16322330,-25704523,6426356,6426506,-12852262,-1576027,1375455,3240322,28455583,0,5000000000,-6166884,1555351,569652,0,259222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70A32u457w1⟩
  norm_num[Line53.total,Line53.offset] at Join70A32u457w1
  have Join70A32u457w2:=prices ⟨7844588,16200099,-25212982,6303470,6303620,-12606491,-1540868,1178919,3195229,27570969,0,5000000000,-6047606,1533706,553360,0,255614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70A32u457w2⟩
  norm_num[Line53.total,Line53.offset] at Join70A32u457w2
  have Join70A32u467:=prices ⟨150000450,94397333,-142556882,35639446,35639596,-50427410,-8932888,14147025,17324501,150000050,0,5000000000,-34253239,8315757,3365987,0,1385956⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70A32u467⟩
  norm_num[Line53.total,Line53.offset] at Join70A32u467
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨225650370,109817879,-415363707,94031393,113650510,-125853294,-28711451,0,52380759,46929066,0,5000000000,-88225250,25142785,6342090,0,4190461⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA32x0x60⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1635884991,1106800508,-1243534802,400281737,635087849,-403432423,-199862855,-117403056,235924632,0,0,5000000000,-381407727,113243844,24574548,0,18873971⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA32x1x60⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨143378272,109703944,-269915584,74603930,64694292,-139298182,-26419073,0,13356907,0,0,5000000000,-49593833,7907488,4217432,4598336,1309219⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA32x2x60⟩
  norm_num[Line53.total,Line53.offset] at p2
  have c0:=prices ⟨100000360,350,-93793538,42022439,35557630,-77579469,-9697440,0,20177992,50917874,0,150000500,-33915932,9697440,2424360,0,1616240⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableA32_0_63⟩
  norm_num[Line53.total,Line53.offset] at c0
  have c1:=prices ⟨313513874,156757107,-245700146,61425261,61425411,-48528507,-11275821,0,35991297,50,0,20000000500,-58545712,17275831,3839066,0,2879300⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableA32_1_63⟩
  norm_num[Line53.total,Line53.offset] at c1
  have A32rangePrice:=prices ⟨35266273,2633261,-30632811,8111044,7205962,-5494010,-1763919,0,4133687,50,0,5000000000,-6874871,1984166,478639,0,330691⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planA32rangex66⟩
  norm_num[Line53.total,Line53.offset] at A32rangePrice
  simp only[Fee53] at fee
  have A32variationi0b068:=prices ⟨275626986,87813618,-134840195,33710274,33710424,-67420097,-5769009,0,19752046,23182935,0,5000000000,-32129864,9480978,2106880,0,1580160⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceA32variationi0b0x68⟩
  norm_num[Line53.total,Line53.offset] at A32variationi0b068
  constructor
  · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.short41b,p0,p2,c0]
  · rcases rangeJoin32x70 band with u70a|⟨u70a,u70b,u70c⟩|u70a|⟨u70a,u70b⟩
    · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.crossFour68,band.cap,band.cc,fee,mn,Join70A32u457w1,Join70A32u457w2,Join70A32u467,u70a]
    · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.cross15,band.cc,fee,mn,Join70A32u457w1,Join70A32u457w2,u70b,u70c]
    · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,gate.short41b,band.cc,band.xx,fee,p2,u70a]
    · linarith only[gate.wr72,gate.cross15,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cc,band.xx,fee,Join70A32u457w1,mn,p2,A32variationi0b068,u70b]
  · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c0]
  · have fin72x0:=prices ⟨11333980897,7062372641,-23117747681,5498093153,6060786048,-4496522920,-1303742090,122730103,3166587237,0,0,588293430,-5244761934,1519963994,361214843,0,253326979⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32y60p2⟩
    norm_num[Line53.total,Line53.offset] at fin72x0
    linarith only[gate.wr72,gate.cross15,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,band.xx,fee,mn,p2,A32rangePrice,fin72x0]
  · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,fee,gate.cross3,p1,c1,A32rangePrice,A32variationi0b068]
  · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,fee,gate.cross3,p1,c1,A32rangePrice,A32variationi0b068]
  · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c0]
  · have fin72x0:=prices ⟨11333980897,7062372641,-23117747681,5498093153,6060786048,-4496522920,-1303742090,122730103,3166587237,0,0,588293430,-5244761934,1519963994,361214843,0,253326979⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32y60p2⟩
    norm_num[Line53.total,Line53.offset] at fin72x0
    linarith only[gate.short41b,gate.cross15,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,band.xx,fee,mn,p2,c0,A32rangePrice,fin72x0]
  · linarith only[b.n3,b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,A32rangePrice,A32variationi0b068]
  · linarith only[b.hz,b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.r1,b.r2,mn,band.cap,band.cc,band.xx,fee,gate.short41b,gate.cross15,p2,c0]
  · rcases band.layer32 rfl with next69|next69|next69
    · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.cross15,band.cap,band.cc,fee,mn,next69,Join70A32u457w2,Join70A32u467]
    · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,gate.short41b,band.cc,band.xx,fee,p2,next69]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,gate.cross15,band.cc,fee,Join70A32u457w2,mn,A32variationi0b068,next69]
  · left
    linarith only[b.n3,b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,A32rangePrice,A32variationi0b068]

end
section
theorem caseE32x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have Join70E32u553cv:=prices ⟨150000450,11728999,29228822,18326214,10995958,-17592923,-16859933,0,4398293,35185996,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,certJoin70E32u553cv⟩⟩
  norm_num[Line53.total,Line53.offset] at Join70E32u553cv
  have mark0:=prices ⟨194682818,92332689,-100466933,50738830,30443528,-48709034,-46679539,0,12177321,37558602,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stE32gap0x64⟩⟩
  norm_num[Line53.total,Line53.offset] at mark0
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨3043779282,1552694167,-4572197481,1390858616,1034454662,-992803314,-1374491190,170018314,323669303,657364105,0,50000000000,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE32x0x60⟩⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨49418186956,29640489420,-29692604089,15451326300,9270795820,-4918366499,-14215220104,0,3708318289,0,0,50000000000,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE32x1x60⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨3841928214,2115855192,-2345176817,1166506008,786092945,-990726757,-1115400716,246281655,278202680,0,0,50000000000,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE32x2x60⟩⟩
  norm_num[Line53.total,Line53.offset] at p2
  have c0:=prices ⟨157439337,28708200,-185136344,60427665,39249377,-99676442,-56097491,9602809,12518540,87817156,0,150000500,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE32_0_63⟩⟩
  norm_num[Line53.total,Line53.offset] at c0
  have c1:=prices ⟨319817940,159896971,-247709093,65171688,58683459,-20439507,-70872284,10614011,17503286,50,0,150000500,257874,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE32_1_63⟩⟩
  norm_num[Line53.total,Line53.offset] at c1
  have capden:=prices ⟨204682818,102332689,-116503898,56988830,34193528,-11150482,-52429539,0,13677321,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,capE32denx65⟩⟩
  norm_num[Line53.total,Line53.offset] at capden
  have capspread:=prices ⟨500000450,116756135,-187178156,56383545,48054641,-104437587,-59505004,11884430,13734331,53410724,0,5000000000,558776,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,capE32spreadx65⟩⟩
  norm_num[Line53.total,Line53.offset] at capspread
  have E32den0Price:=prices ⟨242476704,121227999,-119017821,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,peakE32den0x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32den0Price
  have E32den1Price:=prices ⟨184007914,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,peakE32den1x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32den1Price
  have E32den2Price:=prices ⟨242476704,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,peakE32den2x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32den2Price
  have E32gap0Price:=prices ⟨224498208,107239096,-115101627,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,peakE32gap0x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32gap0Price
  have E32gap1Price:=prices ⟨164165031,107239096,-132001973,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,peakE32gap1x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32gap1Price
  have E32gap2Price:=prices ⟨228331811,109155732,-136448701,56819618,37708716,-66580389,-54969961,1643961,15412189,80554161,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,peakE32gap2x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32gap2Price
  have E32spread0Price:=prices ⟨500000450,338353210,-413396877,170975940,117119327,-243099613,-166231801,13307648,44368934,220602186,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE32spread0x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32spread0Price
  have E32spread2Price:=prices ⟨500000450,391308685,-499999900,193693297,154320520,-348013218,-195069341,20374585,36911204,50,0,5000000000,3476224,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE32spread2x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32spread2Price
  have E32volume0Price:=prices ⟨285267800,132620323,-143324356,72449621,46318817,-117511566,-69160102,11106749,19552365,116883530,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE32volume0x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32volume0Price
  have E32volume1Price:=prices ⟨306479754,143225348,-153283468,79442556,47578645,-121498519,-74096373,11878518,21172144,137540900,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE32volume1x66⟩⟩
  norm_num[Line53.total,Line53.offset] at E32volume1Price
  have E32rangei0b068:=prices ⟨34845242,2420213,-30452804,9584708,5642294,-15226402,-8904755,2052879,2583109,30452954,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE32rangei0b0x68⟩⟩
  norm_num[Line53.total,Line53.offset] at E32rangei0b068
  have r757:=prices ⟨233979526530,30036126392,-400472138467,121300362699,78935728534,-23435075389,-112679138830,18725364100,23849893854,10,0,-35597070228,848207729,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,joined71x757h32⟩⟩
  norm_num[Line53.total,Line53.offset] at r757
  have r781:=prices ⟨33329659264,10980515155,-21632463749,6114180757,4702073118,-6131975375,-6149775033,-298143942,1483303212,6102309341,0,676682936,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,joined71x781h32⟩⟩
  norm_num[Line53.total,Line53.offset] at r781
  constructor
  · rcases band.price32 rfl with step710|step710|⟨step710,step711|step711⟩
    ·linarith only[gate.cross15,gate.crossFour68,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,mn,E32rangei0b068,r757,step710]
    ·by_contra! denied72
     linarith only[gate.short41b,gate.cross15,b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,mn,E32spread2Price,step710,denied72]
    ·linarith only[gate.cross15,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cc,mn,p0,c0,E32den1Price,E32rangei0b068,step710]
    ·linarith only[gate.cross15,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cc,mn,p0,E32den1Price,E32rangei0b068,step710,step711]
  · linarith only[gate.wr72,gate.cross15,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cap,band.cc,mn,p0,c1,E32spread2Price,r757]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    · rcases gate.crossCubic with u70a|u70a
      · linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.cross3,band.cap,band.cc,mn,E32den1Price,E32rangei0b068,sm,u70a]
      · rcases band.joint32x71 rfl with lo71|hi71|⟨e71,z71⟩|mid71
        · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cap,band.cc,Join70E32u553cv,mn,E32den1Price,u70a,lo71]
        · linarith only[sm,hi71]
        · rcases band.extra32x71 rfl e71 z71 with j71|c71
          · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cc,Join70E32u553cv,E32den1Price,u70a,e71,z71,j71]
          · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,band.cap,Join70E32u553cv,E32den1Price,u70a,e71,c71]
        · linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cap,band.cc,Join70E32u553cv,mn,E32den0Price,E32den1Price,u70a,mid71]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.cross3,E32gap2Price,E32den1Price,step,above]
    · rcases band.joint32x71 rfl with lo71|hi71|⟨e71,_⟩|mid71
      · linarith only[ml,lo71]
      · linarith only[mh,hi71]
      · linarith only[ml,e71]
      · linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,gate.cross3,band.cc,mn,E32den1Price,E32den2Price,E32gap2Price,ml,mid71]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    · linarith only[b.n3,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32den1Price,E32rangei0b068,sm]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · linarith only[b.n3,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.short41b,gate.cross15,E32den1Price,E32spread0Price,E32rangei0b068,step]
    · linarith only[b.n3,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.cross15,p0,E32den1Price,E32rangei0b068,mh,md]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    · linarith only[gate.cross3,gate.crossFour68,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,mn,E32den1Price,E32rangei0b068,r781,sm]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · linarith only[gate.cross3,gate.crossFour68,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cc,mn,E32den1Price,E32rangei0b068,r781,above,step]
    · linarith only[b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,gate.cross3,gate.crossFour68,band.cc,mn,E32den1Price,E32rangei0b068,mh,md,r781]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    · rcases gate.crossCubic with cubicRoom|cubicPaid
      · linarith only[b.n3,b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.cross3,E32den1Price,E32rangei0b068,sm,cubicRoom]
      · rcases band.joint32x71 rfl with lo71|hi71|⟨e71,z71⟩|mid71
        · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,mn,E32den1Price,E32gap2Price,cubicPaid,lo71]
        · linarith only[sm,hi71]
        · rcases band.extra32x71 rfl e71 z71 with j71|c71
          · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cc,E32den1Price,E32gap2Price,cubicPaid,e71,z71,j71]
          · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,band.cap,E32den1Price,E32gap2Price,cubicPaid,e71,c71]
        · linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cap,band.cc,mn,E32den0Price,E32den2Price,E32gap2Price,cubicPaid,mid71]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.cross3,E32gap2Price,step,above]
    · rcases gate.crossCubic with u70a|u70a
      · linarith only[b.n3,b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.cross3,band.cc,mn,E32den1Price,E32rangei0b068,mh,md,u70a]
      · rcases band.joint32x71 rfl with lo71|hi71|⟨e71,_⟩|mid71
        · linarith only[ml,lo71]
        · linarith only[mh,hi71]
        · linarith only[ml,e71]
        · linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cc,mn,E32den0Price,E32den2Price,E32gap2Price,ml,u70a,mid71]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    · rcases gate.crossCubic with u70a|u70a
      · linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,gate.cross3,band.cap,band.cc,mn,E32den1Price,E32rangei0b068,sm,u70a]
      · rcases band.joint32x71 rfl with lo71|hi71|⟨e71,z71⟩|mid71
        · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,Join70E32u553cv,mn,E32den1Price,u70a,lo71]
        · linarith only[sm,hi71]
        · rcases band.extra32x71 rfl e71 z71 with j71|c71
          · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cc,Join70E32u553cv,E32den1Price,u70a,e71,z71,j71]
          · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,band.cap,Join70E32u553cv,E32den1Price,u70a,e71,c71]
        · linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cap,band.cc,Join70E32u553cv,mn,E32den1Price,E32den2Price,u70a,mid71]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.cross3,E32den1Price,E32rangei0b068,step,above]
    · rcases band.joint32x71 rfl with lo71|hi71|⟨e71,_⟩|mid71
      · linarith only[ml,lo71]
      · linarith only[mh,hi71]
      · linarith only[ml,e71]
      · linarith only[gate.cross3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cc,Join70E32u553cv,mn,E32den0Price,E32den1Price,E32den2Price,ml,mid71]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    · linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.cross13,gate.cross15,band.cap,band.cc,mn,p0,E32rangei0b068,sm]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.short41b,gate.cross15,c0,capspread,E32volume0Price,E32rangei0b068,step]
    · linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.cross15,band.cc,mn,p0,E32rangei0b068,mh,md]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cap,band.cc,gate.cross15,E32gap2Price,E32volume0Price,sm]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.cross15,E32gap2Price,E32volume0Price,step,above]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.cross15,E32gap2Price,E32volume0Price,mh,md]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    · linarith only[b.n3,b.n0,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cap,band.cc,gate.short41b,gate.cross15,E32den1Price,E32volume0Price,E32rangei0b068,sm]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · linarith only[b.n3,b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.short41b,gate.cross15,E32volume0Price,E32rangei0b068,step,above]
    · linarith only[b.n3,b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.short41b,gate.cross15,E32volume0Price,E32rangei0b068,mh,md]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩
    · linarith only[b.n3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32rangei0b068,sm]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross15,band.cc,mn,capspread,E32rangei0b068,step]
    · linarith only[b.n3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cc,gate.short41b,gate.cross15,E32rangei0b068,mh,md]
  · rcases band.medium68 rfl with sm|above|⟨ml,mh,md⟩

    · right
      linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r2,b.r3,gate.cross3,band.cap,band.cc,mn,E32gap2Price,sm]

    · rcases band.layer32 rfl with short|tall|step
      · linarith only[above,short]
      · left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,E32spread2Price,tall]
      · by_contra! blocked72
        obtain ⟨denied72,alt72⟩:=blocked72
        linarith only[gate.cross3,b.n0,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,band.cc,mark0,E32gap1Price,E32spread0Price,step,alt72,denied72]
    · right
      linarith only[b.n3,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.cross3,band.cc,mn,E32gap0Price,E32gap1Price,mh,md]

end
section
theorem caseE128x60 {P:ℤ} (hp:128≤P) (level:Levels53 P) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE128x0x60 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE128x1x60 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  have ranges:P=128 ∨ 256≤P:=by unfold Levels53 at level;omega
  rcases ranges with rfl|h256
  · norm_num at p0 p1
    have c0:=prices ⟨120618320,10299356,-104591076,50107067,35313432,-11408862,-48691922,8229337,11794156,50,0,20000000500,113243,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE128_0_63⟩⟩
    norm_num[Line53.total,Line53.offset] at c0
    have c1:=prices ⟨324969157,162472158,-250649348,71175335,54149939,-125324674,-71690598,10785068,18049058,107146881,0,20000000500,5026,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE128_1_63⟩⟩
    norm_num[Line53.total,Line53.offset] at c1
    have c2:=prices ⟨2278871317,1039323764,-1175189937,543944485,415837544,-959781429,-547214650,92465117,134647870,515896669,0,20000000500,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE128_2_63⟩⟩
    norm_num[Line53.total,Line53.offset] at c2
    have capspread:=prices ⟨500000450,258697841,-347355571,136879242,103460711,-96409151,-137011001,7596276,33682650,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,capE128spreadx65⟩⟩
    norm_num[Line53.total,Line53.offset] at capspread
    have fine64:=band.fine (by decide)
    have E128rangePrice:=prices ⟨17638632,2515766,-30528739,8939157,6325813,-2047446,-8699225,1186881,2111747,50,0,5000000000,14939,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE128rangex66⟩⟩
    norm_num[Line53.total,Line53.offset] at E128rangePrice
    have E128spread0Price:=prices ⟨416319886,418543060,-499999900,208928175,153282740,-288571289,-207391461,8644779,52572607,351316157,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE128spread0x66⟩⟩
    norm_num[Line53.total,Line53.offset] at E128spread0Price
    have E128spread1Price:=prices ⟨420393783,429013406,-499999900,210455547,159160025,-291614635,-209937986,5889071,49984950,50,0,5000000000,184083,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE128spread1x66⟩⟩
    norm_num[Line53.total,Line53.offset] at E128spread1Price
    have E128den67:=prices ⟨83707998,72780253,-135474716,39326998,28410960,-9290281,-38604974,-2887888,9472589,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE128denx67⟩⟩
    norm_num[Line53.total,Line53.offset] at E128den67
    have E128spread67:=prices ⟨430872275,443132935,-499999900,215316931,160710009,-277103578,-215555093,2692026,55083846,340104832,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE128spreadx67⟩⟩
    norm_num[Line53.total,Line53.offset] at E128spread67
    have row_E128_887:=prices ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,joined71x887h128⟩⟩
    norm_num[Line53.total,Line53.offset] at row_E128_887
    have row_E128_896:=prices ⟨3860824311,826056153,-932453802,538075988,360058634,-898118622,-517763914,160536862,137409205,2117315968,0,300000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,joined71x896h128⟩⟩
    norm_num[Line53.total,Line53.offset] at row_E128_896
    have row_E128_898:=prices ⟨2155148617,980705678,-1146334582,535847528,407549030,-943380558,-540253556,85017323,137126554,906063438,0,300000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,joined71x898h128⟩⟩
    norm_num[Line53.total,Line53.offset] at row_E128_898
    constructor
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,mn,band.cc,gate.cross15,fine64,p0,c0,E128rangePrice]
    · linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,mn,band.cap,band.cc,gate.short63,gate.cross15,fine64,c1,E128rangePrice,E128den67]
    · linarith only[gate.cross3,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.r0,b.r1,b.r2,mn,p1,band.cc,fine64,E128den67,row_E128_887]
    · linarith only[b.n3,b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,mn,band.cap,band.cc,gate.short63,gate.cross15,fine64,c1,E128rangePrice]
    · linarith only[b.n3,b.n0,b.p11,b.p13,b.p16,b.p17,b.r0,b.r1,b.r2,mn,band.cc,gate.cross3,gate.cross15,fine64,p0,E128rangePrice,E128den67]
    · rcases gate.crossCubic with cubicRoom|cubicPaid
      · linarith only[b.n3,b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.cross3,fine64,p0,E128rangePrice,E128den67,cubicRoom]
      · linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.r0,b.r1,b.r2,mn,p1,band.cc,fine64,row_E128_887,cubicPaid]
    · rcases gate.crossCubic with cubicRoom|cubicPaid
      · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.cross3,band.cc,mn,p0,fine64,E128rangePrice,cubicRoom]
      · linarith only[b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.r0,b.r1,b.r2,band.cc,mn,p1,fine64,E128spread1Price,cubicPaid,row_E128_887]
    · linarith only[b.n3,b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,mn,band.cc,gate.short41b,gate.cross15,fine64,p0,c0,E128rangePrice]
    · rcases band.over128 level (by decide) with step|tall
      · linarith only[gate.crossFour68,b.n0,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cap,band.cc,c1,E128rangePrice,E128spread67,row_E128_898,step]
      · linarith only[b.n3,b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,gate.cross15,fine64,c1,E128spread1Price,E128den67,tall]
    · rcases band.over128 level (by decide) with step|tall
      · rcases band.p128 rfl with ⟨f0,f1,f2,f3,f4⟩|⟨f0,f1,f2,f3⟩|⟨f0,f1⟩|⟨f0,f1,f2⟩|⟨f0,f1,f2,f3⟩|f0
        · linarith only[gate.short41b,gate.cross15,gate.crossFour68,b.hz,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,E128spread67,row_E128_896,f0,f1,f3]
        · linarith only[gate.short41b,gate.crossFour68,b.n0,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,E128spread67,row_E128_898,f0,f1,f3]
        · linarith only[gate.short41b,gate.crossFour68,b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,E128spread67,row_E128_898,f0,f1]
        · linarith only[gate.short41b,gate.crossFour68,b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,c1,row_E128_898,f0,f2]
        · linarith only[gate.short41b,gate.crossFour68,b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,c1,row_E128_898,f0,f2]
        · linarith only[gate.cross15,gate.crossFour68,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,c2,E128spread1Price,row_E128_898,step,f0]
      · linarith only[gate.cross15,gate.crossFour68,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,c2,fine64,E128rangePrice,E128spread1Price,tall]
    · linarith only[b.n3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,gate.short63,gate.cross15,fine64,c1]
    · right
      linarith only[b.n3,b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,band.cc,gate.cross3,fine64,p1,E128spread1Price,E128den67]
  · have pp:256≤(P:ℚ):=by exact_mod_cast h256
    have mn:4*((x 18-x 19)/2)+2*256≤x 15-2*x 19:=by linarith only[pp,band.mn]
    have fine64:=band.fine hp
    have mark0:=prices ⟨35057084,2527347,-30538998,8709879,6560220,-2169476,-8699656,1069893,2125578,50,0,5000000000,7012,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stE256range0x64 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at mark0
    have mark1:=prices ⟨32402856,16200099,-25212982,7168036,5439055,-1815003,-7198772,1178919,1790730,50,0,5000000000,265,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stE256high0x64 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at mark1
    have mark2:=prices ⟨229649499,104813669,-117211302,55314315,41815163,-44449935,-55445416,9083151,13774512,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stE256volume0x64 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at mark2
    have capspread:=prices ⟨405706762,312919090,-479099731,160755151,120878933,-102253039,-160784122,7759406,39943484,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,capE256spreadx65 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at capspread
    have E256spread0Price:=prices ⟨209198476,134746785,-249929761,83484739,62609566,-135876713,-83455838,7869063,20817971,106042699,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE256spread0x66 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at E256spread0Price
    have E256spread1Price:=prices ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE256spread1x66 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at E256spread1Price
    have prE256fresh644:=prices ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,certE256fresh644 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at prE256fresh644
    have E256gap67:=prices ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE256gapx67 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at E256gap67
    constructor
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.cross15,gate.crossFour68,band.cc,p0,mn,fine64,prE256fresh644]
    · linarith only[b.n3,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,gate.short63,gate.cross15,fine64,p0,mark1]
    · linarith only[gate.cross3,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r1,b.r2,band.cap,band.cc,p1,mn,mark0,E256gap67]
    · linarith only[b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.cross15,gate.crossFour68,band.cc,p0,mn,fine64,mark0,mark1,prE256fresh644]
    · linarith only[b.n3,b.n0,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.cross15,mark0,mark1,E256gap67]
    · linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r1,b.r2,mn,band.cap,band.cc,gate.cross3,E256gap67]
    · by_cases h512x:512≤P
      · by_cases h1024x:1024≤P
        · have px71:1024≤(P:ℚ):=by exact_mod_cast (show 1024≤P by omega)
          have fine71:=band.fine512 (by omega)
          linarith only[gate.cross3,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r2,band.cc,p1,mark0,E256gap67,px71,fine71,band.mn]
        · have px71:512≤(P:ℚ):=by exact_mod_cast (show 512≤P by omega)
          have fine71:=band.fine512 (by omega)
          have eq71:P=512:=by unfold Levels53 at level;omega
          have r887:=prices ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,(by rw[eq71];exact joined71x887h512)⟩⟩
          norm_num[Line53.total,Line53.offset] at r887
          linarith only[b.n0,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r1,b.r2,gate.cross3,band.cc,E256gap67,band.mn,px71,fine71,r887]
      · have eq71:P=256:=by unfold Levels53 at level;omega
        have r887:=prices ⟨9170945234,4130241303,-6155168893,2475753207,1788544950,-584855471,-2430304100,-181801621,596326042,5000,0,1800000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,(by rw[eq71];exact joined71x887h256)⟩⟩
        norm_num[Line53.total,Line53.offset] at r887
        linarith only[b.n0,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r1,b.r2,gate.cross3,band.cap,band.cc,mn,E256gap67,r887]
    · linarith only[gate.wr72,gate.cross15,b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cc,p0,mn,fine64,mark0,prE256fresh644]
    · rcases band.over256 level h256 with step|tall
      · rcases range256next69 band level h256 with ⟨f0,f1,f2,f3,f4⟩|⟨f0,f1⟩|f0
        · by_cases h512x:512≤P
          · have px71:512≤(P:ℚ):=by exact_mod_cast (show 512≤P by omega)
            linarith only[b.p14,f0,band.mn,px71]
          · have eq71:P=256:=by unfold Levels53 at level;omega
            have r898:=prices ⟨2155148617,980705678,-1146334582,535847528,407549030,-943380558,-540253556,85017323,137126554,906063438,0,300000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,(by rw[eq71];exact joined71x898h256)⟩⟩
            norm_num[Line53.total,Line53.offset] at r898
            linarith only[gate.crossFour68,b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,E256gap67,f0,f1,f3,r898]
        · by_cases h512x:512≤P
          · by_cases h1024x:1024≤P
            · have px71:1024≤(P:ℚ):=by exact_mod_cast (show 1024≤P by omega)
              linarith only[gate.crossFour68,b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,E256spread0Price,E256gap67,f1,px71,band.mn]
            · have px71:512≤(P:ℚ):=by exact_mod_cast (show 512≤P by omega)
              have fine71:=band.fine512 (by omega)
              have eq71:P=512:=by unfold Levels53 at level;omega
              have r935:=prices ⟨25321343927,10386111458,-12548558846,5189775515,3840401881,-7776271685,-5165731875,349191324,1800000000020,10040791473,0,1800000000020,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,(by rw[eq71];exact joined71x935h512)⟩⟩
              norm_num[Line53.total,Line53.offset] at r935
              rcases band.p512 eq71 with ⟨ka0,ka1,ka2,ka3,ka4⟩|⟨ka0,ka1,ka2,ka3⟩|⟨ka0,ka1⟩|⟨ka0,ka1,ka2⟩|ka0
              · linarith only[gate.crossFour68,b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,E256spread0Price,E256gap67,f0,r935,ka1,ka3]
              · linarith only[b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,gate.crossFour68,E256spread0Price,E256gap67,r935,ka0,ka1,ka3]
              · linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,gate.crossFour68,band.cc,E256spread0Price,E256gap67,ka0,ka1]
              · linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,gate.crossFour68,band.cc,E256spread0Price,E256spread1Price,fine71,ka0]
              · linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,gate.crossFour68,band.cc,E256spread0Price,E256spread1Price,fine71,ka0]
          · have eq71:P=256:=by unfold Levels53 at level;omega
            have r898:=prices ⟨2155148617,980705678,-1146334582,535847528,407549030,-943380558,-540253556,85017323,137126554,906063438,0,300000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,(by rw[eq71];exact joined71x898h256)⟩⟩
            norm_num[Line53.total,Line53.offset] at r898
            linarith only[gate.crossFour68,b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,E256gap67,f0,f1,r898]
        · linarith only[gate.short41b,gate.crossFour68,b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,E256spread0Price,E256spread1Price,step,f0]
      · linarith only[gate.short41b,gate.crossFour68,b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,fine64,mark1,E256spread1Price,tall]
    · rcases band.over256 level h256 with step|tall
      · rcases range256next69 band level h256 with ⟨f0,f1,f2,f3,f4⟩|⟨f0,f1⟩|f0
        · by_cases h512x:512≤P
          · have px71:512≤(P:ℚ):=by exact_mod_cast (show 512≤P by omega)
            linarith only[b.p14,f0,band.mn,px71]
          · have eq71:P=256:=by unfold Levels53 at level;omega
            have r898:=prices ⟨2155148617,980705678,-1146334582,535847528,407549030,-943380558,-540253556,85017323,137126554,906063438,0,300000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,(by rw[eq71];exact joined71x898h256)⟩⟩
            norm_num[Line53.total,Line53.offset] at r898
            linarith only[gate.short41b,gate.crossFour68,b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,E256spread0Price,f0,f1,f3,r898]
        · by_cases h512x:512≤P
          · by_cases h1024x:1024≤P
            · by_cases h2048x:2048≤P
              · have px71:2048≤(P:ℚ):=by exact_mod_cast (show 2048≤P by omega)
                have fine71:=band.fine2048 (by omega)
                linarith only[b.hz,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,gate.short41b,gate.crossFour68,band.cc,E256spread0Price,band.mn,px71,fine71]
              · have px71:1024≤(P:ℚ):=by exact_mod_cast (show 1024≤P by omega)
                have fine71:=band.fine512 (by omega)
                have eq71:P=1024:=by unfold Levels53 at level;omega
                rcases band.p1024 eq71 with ⟨ka0,ka1,ka2,ka3,ka4⟩|ka0
                · linarith only[gate.short41b,gate.crossFour68,b.hz,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,E256spread0Price,ka0,ka1,ka3]
                · linarith only[gate.short41b,gate.crossFour68,b.hz,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,E256spread0Price,fine71,ka0]
            · have px71:512≤(P:ℚ):=by exact_mod_cast (show 512≤P by omega)
              have fine71:=band.fine512 (by omega)
              have eq71:P=512:=by unfold Levels53 at level;omega
              have r941:=prices ⟨5301686828,2423341544,-2753706240,1299326419,961183006,-2260502405,-1293607833,166213414,1800000000020,2753736250,0,1800000000020,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,(by rw[eq71];exact joined71x941h512)⟩⟩
              norm_num[Line53.total,Line53.offset] at r941
              rcases band.p512 eq71 with ⟨ka0,ka1,ka2,ka3,ka4⟩|⟨ka0,ka1,ka2,ka3⟩|⟨ka0,ka1⟩|⟨ka0,ka1,ka2⟩|ka0
              · linarith only[gate.short41b,gate.crossFour68,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,mark0,E256spread0Price,f0,r941,ka1,ka3]
              · linarith only[gate.short41b,gate.crossFour68,b.n0,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,E256spread0Price,r941,ka0,ka1,ka3]
              · linarith only[gate.short41b,gate.crossFour68,b.hz,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,E256spread0Price,ka0,ka1]
              · linarith only[gate.short41b,gate.crossFour68,b.hz,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,E256spread0Price,fine71,ka0]
              · linarith only[b.hz,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,gate.short41b,gate.crossFour68,band.cc,E256spread0Price,fine71,ka0]
          · have eq71:P=256:=by unfold Levels53 at level;omega
            have r898:=prices ⟨2155148617,980705678,-1146334582,535847528,407549030,-943380558,-540253556,85017323,137126554,906063438,0,300000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,(by rw[eq71];exact joined71x898h256)⟩⟩
            norm_num[Line53.total,Line53.offset] at r898
            linarith only[gate.short41b,gate.crossFour68,b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,E256spread0Price,f0,f1,r898]
        · by_cases h512x:512≤P
          · have fine71:=band.fine512 (by omega)
            linarith only[gate.short41b,gate.crossFour68,b.hz,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,E256spread0Price,f0,fine71]
          · have fine71:=band.fine256 (by omega)
            have eq71:P=256:=by unfold Levels53 at level;omega
            have r898:=prices ⟨2155148617,980705678,-1146334582,535847528,407549030,-943380558,-540253556,85017323,137126554,906063438,0,300000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,(by rw[eq71];exact joined71x898h256)⟩⟩
            norm_num[Line53.total,Line53.offset] at r898
            linarith only[gate.short41b,gate.crossFour68,b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,E256spread0Price,f0,fine71,r898]
      · by_cases h512x:512≤P
        · have fine71:=band.fine512 (by omega)
          linarith only[gate.short41b,gate.crossFour68,b.hz,b.n0,b.n1,b.n3,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,E256spread0Price,tall,fine71]
        · have fine71:=band.fine256 (by omega)
          have eq71:P=256:=by unfold Levels53 at level;omega
          have r898:=prices ⟨2155148617,980705678,-1146334582,535847528,407549030,-943380558,-540253556,85017323,137126554,906063438,0,300000006000,6000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,(by rw[eq71];exact joined71x898h256)⟩⟩
          norm_num[Line53.total,Line53.offset] at r898
          linarith only[gate.short41b,gate.crossFour68,b.n0,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cc,E256spread0Price,tall,fine71,r898]
    · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short63,gate.cross15,band.cc,p0,mn,fine64,mark1]
    · right
      linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,band.cc,gate.cross3,fine64,E256spread1Price,E256gap67]

end
section
theorem caseA64x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have Join70A64u735w1:=prices ⟨43193467,94397333,-142556882,35639446,35639596,-71278441,-7553772,14147025,20905573,127658064,0,5000000000,-33966754,10034671,2220044,0,1672442⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70A64u735w1⟩
  norm_num[Line53.total,Line53.offset] at Join70A64u735w1
  have Join70A64u735w2:=prices ⟨51536180,94734527,-143797368,39756202,32143083,-71898684,-11779729,0,11495864,70042072,0,5000000000,-29243568,5974807,2149175,1903317,995798⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70A64u735w2⟩
  norm_num[Line53.total,Line53.offset] at Join70A64u735w2
  have Join70A64u735w3:=prices ⟨51348654,94734527,-143797368,40017746,31881538,-71898684,-11330658,0,11162989,50,0,5000000000,-28872650,5846412,2038613,2034089,974399⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certJoin70A64u735w3⟩
  norm_num[Line53.total,Line53.offset] at Join70A64u735w3
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨206833299,109817879,-415363707,98924652,108757251,-163301451,-23695308,0,60918365,0,0,5000000000,-93111690,29205283,5060949,0,4867544⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA64x0x60⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1464960135,1261061203,-1478220514,513947569,716821815,-483655891,-203898931,-101437123,304706594,0,0,5000000000,-489571002,146259185,30980778,0,24376528⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA64x1x60⟩
  norm_num[Line53.total,Line53.offset] at p1
  have c0:=prices ⟨775119238,287542544,-459250669,218250967,159723995,-377974362,-69291427,14229108,36960874,50,0,150000500,-141549677,21716055,11130582,14631780,3542137⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableA64_0_63⟩
  norm_num[Line53.total,Line53.offset] at c0
  have c1:=prices ⟨100000360,350,-93793538,40303022,37277047,-30923129,-8115182,0,23612206,50,0,20000000500,-35357946,11347079,1754476,0,1891175⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableA64_1_63⟩
  norm_num[Line53.total,Line53.offset] at c1
  have c2:=prices ⟨313513874,156757107,-245700146,61425261,61425411,-49899751,-11504097,0,37419610,50,0,20000000500,-58431447,17961421,3382006,0,2993565⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableA64_2_63⟩
  norm_num[Line53.total,Line53.offset] at c2
  simp only[Fee53] at fee
  have caprange:=prices ⟨35266273,2633261,-30632811,7871164,7445842,-6243104,-1569501,0,4774206,50,0,5000000000,-7063509,2291615,333643,0,381933⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capA64rangex65⟩
  norm_num[Line53.total,Line53.offset] at caprange
  have A64gapi0b068:=prices ⟨69400428,29696908,-38972872,7330552,24161883,-11020369,-10233386,-6120820,3328937,50,0,5000000000,-7057190,1597886,765644,0,266311⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceA64gapi0b0x68⟩
  norm_num[Line53.total,Line53.offset] at A64gapi0b068
  constructor
  · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,mn,band.cap,band.cc,fee,gate.short41b,p0,c1]
  · linarith only[gate.wr72,gate.cross15,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,fee,Join70A64u735w1,mn,p0,c2]
  · linarith only[b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,fee,gate.cross3,p0,p1,c1,A64gapi0b068]
  · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short63,gate.cross15,band.cap,band.cc,fee,Join70A64u735w1,mn,p0,caprange]
  · linarith only[b.n3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,mn,band.cap,band.cc,fee,gate.cross3,p0,c2,caprange,A64gapi0b068]
  · linarith only[b.n3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,fee,gate.cross3,p0,c2,A64gapi0b068]
  · linarith only[b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,fee,gate.cross3,p0,p1,c1,A64gapi0b068]
  · have fin72x0:=prices ⟨11250003000,625003000,-9999997000,2577144292,2422856108,-2034526414,-516466862,0,1557929153,120,0,704763407,-2298221375,747806003,107176648,0,124634332⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact jpayA64x1150⟩
    norm_num[Line53.total,Line53.offset] at fin72x0
    linarith only[gate.wr72,gate.cross15,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cap,band.cc,fee,Join70A64u735w1,mn,p0,caprange,fin72x0]
  · linarith only[b.n3,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p0,c0,A64gapi0b068]
  · linarith only[b.n3,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.short41b,gate.cross15,p0,c0,c1]
  · rcases band.price64 rfl with u70a|u70a|⟨_,_,u70a,u70b⟩
    · linarith only[b.n3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.cross15,band.cap,band.cc,band.xx,fee,mn,Join70A64u735w1,Join70A64u735w2,u70a]
    · linarith only[u70a,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,fee,c0]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,band.cc,band.xx,fee,Join70A64u735w2,Join70A64u735w3,mn,p0,u70b]
  · left
    linarith only[b.n3,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p0,c0,A64gapi0b068]

end
section
theorem caseE64x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have Join70E64u773:=prices ⟨22415780,6206914,-25238053,7206393,5413234,-12619027,-7198870,892993,1778479,10823149,0,5000000000,206,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,certJoin70E64u773⟩⟩
  norm_num[Line53.total,Line53.offset] at Join70E64u773
  have Join70E64u774:=prices ⟨146106668,48041644,-94501058,28304688,18946441,-21592948,-26906982,-1622633,6563435,15565055,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,certJoin70E64u774⟩⟩
  norm_num[Line53.total,Line53.offset] at Join70E64u774
  have Join70E64u776cv:=prices ⟨150000450,73684039,-115214938,51971588,34700569,-11021748,-49342681,-3122418,12013805,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,certJoin70E64u776cv⟩⟩
  norm_num[Line53.total,Line53.offset] at Join70E64u776cv
  have Join70E64u784hi:=prices ⟨150000450,150000350,-149999900,74650387,57439716,-132089502,-75349813,8955224,17770572,50,0,5000000000,559751,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,certJoin70E64u784hi⟩⟩
  norm_num[Line53.total,Line53.offset] at Join70E64u784hi
  have mark0:=prices ⟨32402856,16200099,-25212982,7176745,5430346,-1874773,-7284340,1178919,1961709,50,0,5000000000,370,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stE64high0x64⟩⟩
  norm_num[Line53.total,Line53.offset] at mark0
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨483223508,166051726,-462289094,139969942,103175996,-108719589,-138795598,19867225,33361410,0,0,5000000000,767165,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE64x0x60⟩⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1005517523,676406247,-717060416,356120739,240905212,-95763555,-339661358,-22444583,82296805,0,0,5000000000,20,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE64x1x60⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  have c0:=prices ⟨113790800,6885905,-101354266,47186337,35590650,-82776387,-47007739,7974662,10863401,71238824,0,150000500,251137,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE64_0_63⟩⟩
  norm_num[Line53.total,Line53.offset] at c0
  have c1:=prices ⟨2353081449,1076425475,-1210371682,564016062,424499012,-988514474,-567149259,95233252,145784044,540642560,0,150000500,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stableE64_1_63⟩⟩
  norm_num[Line53.total,Line53.offset] at c1
  have capgap:=prices ⟨150060278,70023347,-78564244,38028665,25455351,-8098853,-36150847,-2180087,8818279,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,capE64gapx65⟩⟩
  norm_num[Line53.total,Line53.offset] at capgap
  have capspread:=prices ⟨500000450,425886913,-499999900,209661696,157816877,-115074121,-210776955,7301185,54075937,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,capE64spreadx65⟩⟩
  norm_num[Line53.total,Line53.offset] at capspread
  have E64denPrice:=prices ⟨167421866,83703824,-82177633,44207726,32196067,-10743134,-43795930,-1820428,11188665,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,peakE64denx66⟩⟩
  norm_num[Line53.total,Line53.offset] at E64denPrice
  have E64gapPrice:=prices ⟨162612507,76298920,-84725426,39501868,28960655,-9697482,-39264488,-1566833,10067052,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,peakE64gapx66⟩⟩
  norm_num[Line53.total,Line53.offset] at E64gapPrice
  have E64rangePrice:=prices ⟨35060363,2529007,-30540468,8704920,6565914,-15270234,-8671810,1053123,2033175,13132240,0,5000000000,26858,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,planE64rangex66⟩⟩
  norm_num[Line53.total,Line53.offset] at E64rangePrice
  have E64areai0b068:=prices ⟨1008817,350,-1793259,484840,412390,3466807,-523727,370137,150826,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,priceE64areai0b0x68⟩⟩
  norm_num[Line53.total,Line53.offset] at E64areai0b068
  have r1045:=prices ⟨61962718944,19614952401,-29606339524,8499291166,6303900596,-6118975281,-8562011526,2258112930,2230349347,10,0,-3387169375,60333975,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,joined71x1045h64⟩⟩
  norm_num[Line53.total,Line53.offset] at r1045
  constructor
  · linarith only[b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.cross3,gate.cross15,c0,capspread]
  · linarith only[b.n3,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,mark0,p0]
  · linarith only[gate.cross3,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,Join70E64u784hi,mn,E64denPrice,E64gapPrice]
  · linarith only[b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.cross15,band.cap,band.cc,Join70E64u773,Join70E64u784hi,mn,c0,E64areai0b068]
  · linarith only[b.n3,b.n0,b.n1,b.p11,b.p13,b.p16,b.p17,b.r0,b.r1,b.r2,gate.cross3,gate.crossFour68,band.cap,band.cc,mn,Join70E64u774,Join70E64u784hi]
  · linarith only[gate.cross3,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,Join70E64u774,Join70E64u784hi,mn,E64gapPrice]
  · linarith only[gate.cross3,b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,band.cap,band.cc,Join70E64u776cv,Join70E64u784hi,mn,E64denPrice,E64gapPrice]
  · linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,band.cap,band.cc,gate.short41b,gate.cross15,p0,c0,E64rangePrice]
  · linarith only[gate.crossFour68,b.n0,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cap,band.cc,Join70E64u773,mark0,c1,capspread]
  · linarith only[gate.cross15,gate.crossFour68,b.n0,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cap,band.cc,Join70E64u773,Join70E64u784hi,c1]
  · linarith only[gate.wr72,gate.cross15,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,Join70E64u784hi,mn,r1045]
  · apply or_iff_not_imp_left.mpr
    intro leftFail69
    push Not at leftFail69
    have fin72x0:=prices ⟨43166142909,15793429186,-21165737236,7905994172,5950377656,-9982261912,-7887432214,0,1918493000,1498204654,0,50000000200,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,jpayE64x1215⟩⟩
    norm_num[Line53.total,Line53.offset] at fin72x0
    linarith only[gate.cross3,b.n1,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,band.cap,band.cc,Join70E64u774,capspread,E64gapPrice,leftFail69,fin72x0]

end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 1950000
set_option maxRecDepth 6400
private theorem levels60 {P:ℤ} (lp:Levels53 P):P=32∨P=64∨128≤P:=by
 unfold Levels53 at lp
 omega
theorem stationaryCases60 {x:ℕ→ℚ} {z back:ℚ} (base:Core48 x z) (gate:StableGuard63 x z)
 (pr:Strong53 x z 0 0 back 0):Fits60 x z:=by
 have b:=base.plain53
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  by_cases hy:31000≤x 15-2*x 19
  ·exact Tight71.relax (passF267 gate b ri le band fee prices hy band.cap) b.n3
  have cap:320*joint≤2097152+133*(x 15-2*x 19):=((band.joint16 rfl).resolve_left hy).1
  rcases le_total (x 15-2*x 19) 11200 with h|h
  ·exact Tight71.relax (passF067 gate b ri le band fee prices h band.cap) b.n3
  exact Tight71.relax (passF167 gate b ri le band fee prices h (le_of_not_ge hy) cap) b.n3
 ·obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  by_cases hy:31000≤x 15-2*x 19
  ·exact Tight71.relax (passP267 gate b ri le band fee prices hy band.cap) b.n3
  have cap:320*joint≤2097152+133*(x 15-2*x 19):=((band.joint16 rfl).resolve_left hy).1
  rcases le_total (x 15-2*x 19) 11200 with h|h
  ·exact Tight71.relax (passP067 gate b ri le band fee prices h band.cap) b.n3
  exact Tight71.relax (passP167 gate b ri le band fee prices h (lt_of_not_ge hy) cap) b.n3
 rcases pr with ⟨ri,le,early|⟨m,P,ne,lev,pair65,w,_⟩⟩|⟨ri,le,P,lev,_,w⟩
 ·exact early60 gate b ri le early
 ·cases m with
  | g =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseG32x60 gate b ri le w
   ·exact caseG64x60 gate b ri le w
   exact caseG128x60 hp lev gate b ri le (pair65 rfl).2
  | f =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseF32x60 gate b ri le w
   ·exact caseF64x60 gate b ri le w
   exact caseF128x60 hp lev gate b ri le w
  | p =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseP32x60 gate b ri le w
   ·exact caseP64x60 gate b ri le w
   exact caseP128x60 hp lev gate b ri le w
  | a =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseA32x60 gate b ri le w
   ·exact caseA64x60 gate b ri le w
   exact caseA128x60 hp lev gate b ri le w
  | even => exact (ne rfl).elim
 rcases levels60 lev with rfl|rfl|hp
 ·exact caseE32x60 gate b ri le w
 ·exact caseE64x60 gate b ri le w
 exact caseE128x60 hp lev gate b ri le w
