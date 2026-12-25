import ProximityPrize.SubmissionBinaryLower.SharpE128r1400
import ProximityPrize.SubmissionBinaryLower.SharpE128r1421
import ProximityPrize.SubmissionBinaryLower.SharpE32r1361
import ProximityPrize.SubmissionBinaryLower.SharpE32r1367
import ProximityPrize.SubmissionBinaryLower.SharpE32r1368
import ProximityPrize.SubmissionBinaryLower.SharpE64r1477
import ProximityPrize.SubmissionBinaryLower.SharpE64r1480
import ProximityPrize.SubmissionBinaryLower.SharpE64r1483
import ProximityPrize.SubmissionBinaryLower.SharpG128r2117
import ProximityPrize.SubmissionBinaryLower.SharpG128r2130
import ProximityPrize.SubmissionBinaryLower.SharpG256r2117
import ProximityPrize.SubmissionBinaryLower.SharpG256r2130
import ProximityPrize.SubmissionBinaryLower.SharpP64r1213
import ProximityPrize.SubmissionBinaryLower.SharpP64r1214
import ProximityPrize.SubmissionBinaryLower.SharpP64r1226
import ProximityPrize.SubmissionBinaryLower.SharpP64r1227
import ProximityPrize.SubmissionBinaryLower.Fits65
import ProximityPrize.SubmissionBinaryLower.StationaryE256Bound64
import ProximityPrize.SubmissionBinaryLower.StationaryA128Bound64
import ProximityPrize.SubmissionBinaryLower.StationaryE32Bound64
import ProximityPrize.SubmissionBinaryLower.StationaryE64Bound64
import ProximityPrize.SubmissionBinaryLower.StationaryG128Bound64
import ProximityPrize.SubmissionBinaryLower.StationaryG32Bound64
import ProximityPrize.SubmissionBinaryLower.StationaryP128Bound64
import ProximityPrize.SubmissionBinaryLower.StableA3263
import ProximityPrize.SubmissionBinaryLower.StableA6463
import ProximityPrize.SubmissionBinaryLower.StableE12863
import ProximityPrize.SubmissionBinaryLower.StableE3263
import ProximityPrize.SubmissionBinaryLower.StableE6463
import ProximityPrize.SubmissionBinaryLower.StableF6463
import ProximityPrize.SubmissionBinaryLower.StableG12863
import ProximityPrize.SubmissionBinaryLower.StableGuard63
import ProximityPrize.SubmissionBinaryLower.ScoreSiteP64x60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteG128x60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteG32x60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteA128x60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteA32x60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE64x60
import ProximityPrize.SubmissionBinaryLower.ScoreEarly60
import ProximityPrize.SubmissionBinaryLower.ScoreCaseG64x60
import ProximityPrize.SubmissionBinaryLower.ScoreCaseF32x60
import ProximityPrize.SubmissionBinaryLower.ScoreCaseF128x60
import ProximityPrize.SubmissionBinaryLower.ScoreCaseP32x60













set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 1950000
set_option maxRecDepth 6600
variable {x:ℕ→ℚ} {z back:ℚ}
section
theorem caseP128x60 {P:ℤ} (hp:128≤P) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits65 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have fine64:=band.fine hp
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
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,band.xx,pp,p0,fee,gate.short41b,fine64,mark1]
    · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cc,band.xx,pp,p0,fee,gate.short63,fine64,mark0]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cc,band.xx,p1,fee,gate.cross3]
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,pp,mn,band.cap,band.cc,band.xx,p0,p1,fee,gate.short41b]
    · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,band.xx,p0,p1,fee,gate.cross3]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cc,band.xx,p1,fee,gate.cross3]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,band.xx,p0,p1,fee,gate.cross3]
    · linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cc,band.xx,pp,p0,fee,gate.short41b,gate.short63,fine64,mark1]
    · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,pp,mn,band.cap,band.cc,band.xx,p0,p1,fee,gate.cross15,gate.cross18]
    · linarith only[b.hz,b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,pp,mn,band.cap,band.cc,band.xx,p0,p1,fee,gate.short41b]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,mn,band.cc,band.xx,pp,p0,fee,gate.short63,fine64,mark0]
  · rw[max_eq_right cut] at fee
    constructor
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,pp,p0,fee,cut,gate.short41b,fine64,mark1]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,pp,p0,fee,cut,gate.short63,fine64,mark0]
    · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cc,band.xx,p1,fee,cut,gate.cross3]
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,band.xx,p0,p1,fee,cut,gate.short41b]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cap,band.cc,band.xx,p0,p1,fee,cut,gate.cross3]
    · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cc,band.xx,p1,fee,cut,gate.cross3]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cap,band.cc,band.xx,p0,p1,fee,cut,gate.cross3]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,pp,p0,fee,cut,gate.short41b,gate.short63,fine64,mark1]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p17,pp,mn,band.cap,band.cc,band.xx,p0,p1,fee,cut,gate.cross15,gate.cross18]
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,pp,mn,band.cap,band.cc,band.xx,p0,p1,fee,cut,gate.short41b]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,pp,p0,fee,cut,gate.short63,fine64,mark0]
end
section
theorem caseG128x60 {P:ℤ} (hp:128≤P) (level:Levels53 P) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .g P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits65 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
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
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,pp,p0,band.mn,fee,gate.short41b,fine64,mark0]
    · have div65:P=128 ∨ 256≤P:=by unfold Levels53 at level;omega
      rcases div65 with eq65|big65
      ·have rat65:(P:ℚ)=128:=by exact_mod_cast eq65
       have row65:=prices ⟨100000060,81014207,-126981362,28383448,35107423,-22615275,-17119708,4,1011810,0,0,1200000090,-18733507,10,1703028,141573,1277420⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[eq65];exact sharpG128r2117⟩
       norm_num[Line53.total,Line53.offset] at row65
       linarith only[le,mn,b.p9,b.n0,b.p10,pp,b.p8,fee,b.p15,b.p16,band.cc,gate.short63,gate.cross18,b.r0,b.p11,band.xx,ri,row65]
      have rat65:256≤(P:ℚ):=by exact_mod_cast big65
      have row65:=prices ⟨100000060,100000060,-280244339,61754113,78368246,-50144436,-38245947,4,2616473,0,0,1200000090,-41033020,10,3876973,194915,2792929⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];exact sharpG256r2117 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[band.xx,b.p15,row65,b.n1,gate.short63,gate.cross18,fee,b.p11,rat65,band.cc,b.p10,b.p9,p0,band.zn,b.p16,fine64,cut,b.n0,b.r0]
    · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,pp,mn,band.cc,band.xx,p1,fee,gate.cross3]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,band.xx,p0,fee,gate.short41b,c0]
    · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,band.xx,p0,p1,fee,gate.cross3]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cc,band.xx,p1,fee,gate.cross3]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,pp,mn,band.cap,band.cc,band.xx,p0,p1,fee,gate.cross3]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cc,band.xx,pp,p0,fee,gate.short63,fine64,mark0,mark1]
    · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,pp,mn,band.cap,band.cc,band.xx,p0,p1,fee,gate.cross15,c0]
    · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,band.xx,pp,p0,c0,fee,gate.short41b,fine64]
    · linarith only[b.p17,b.p15,mark0,b.p9,fee,b.p10,b.n1,p0,gate.short41b,band.xx,fine64,mn,pp,b.n0,band.cc,cut]
  · rw[max_eq_right cut] at fee
    constructor
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,pp,p0,band.mn,fee,cut,gate.short41b,fine64,mark0]
    · have div65:P=128 ∨ 256≤P:=by unfold Levels53 at level;omega
      rcases div65 with eq65|big65
      ·have rat65:(P:ℚ)=128:=by exact_mod_cast eq65
       have row65:=prices ⟨100000060,75749679,-126981362,28383448,35107423,-22615275,-17119708,4,1011810,0,0,1200000090,-18733507,10,1703028,141573,1277420⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];rw[eq65];exact sharpG128r2130⟩
       norm_num[Line53.total,Line53.offset] at row65
       linarith only[b.n0,gate.cross18,b.p10,b.p15,b.p8,ri,band.xx,row65,b.n1,b.p9,cut,b.p11,pp,mn,band.cc,fee,gate.short63]
      have rat65:256≤(P:ℚ):=by exact_mod_cast big65
      have row65:=prices ⟨100000060,100000060,-280244339,61754113,78368246,-50144436,-38245947,4,2616473,0,0,1200000090,-41033020,10,3876973,194915,2792929⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];exact sharpG256r2130 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[ri,row65,b.p11,b.n0,band.xx,fee,gate.cross18,b.p10,band.mn,b.n1,b.p8,gate.short63,band.cc,rat65,b.p9,b.p15,cut]
    · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cc,band.xx,p1,fee,cut,gate.cross3]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,pp,mn,band.cap,band.cc,band.xx,p0,fee,cut,gate.short41b,c0]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cap,band.cc,band.xx,p0,p1,fee,cut,gate.cross3]
    · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cc,band.xx,p1,fee,cut,gate.cross3]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,pp,mn,band.cap,band.cc,band.xx,p0,p1,fee,cut,gate.cross3]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,pp,p0,band.mn,fee,cut,gate.short63,fine64,mark0,mark1]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p17,pp,mn,band.cap,band.cc,band.xx,p0,p1,fee,cut,gate.cross15,c0]
    · linarith only[b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.p17,mn,band.cc,band.xx,pp,p0,c0,fee,cut,gate.short41b,fine64]
    · linarith only[gate.short41b,b.p15,mark0,b.p9,band.cc,fee,b.p8,b.p10,b.n0,band.xx,b.n1,pp,p0,cut,fine64,mn,b.p11]
end
section
theorem caseG32x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .g 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits65 x z:=by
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
    constructor
    · linarith only[b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,band.xx,p0,p2,fee,gate.short41b,mark0]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,p2,fee,gate.short63,mark1]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cc,band.xx,p0,p1,p2,fee,gate.cross15]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cc,band.xx,p0,p2,fee,gate.short41b]
    · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cc,band.xx,p0,p1,p2,fee,gate.cross3]
    · linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cc,band.xx,p0,p1,p2,fee,gate.cross3,gate.cross15]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cc,band.xx,p0,p1,p2,fee,gate.cross15]
    · linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,band.xx,p0,p2,fee,gate.short41b,mark0]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,mn,band.cc,band.xx,p0,p1,p2,fee,gate.cross15]
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,band.xx,p0,p2,fee,gate.short41b]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cc,band.xx,p0,p2,fee,gate.short63]
  · rw[max_eq_right cut] at fee
    constructor
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,p0,p2,fee,cut,gate.short41b,mark0]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,p2,fee,cut,gate.short63,mark1]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,p0,p1,p2,fee,cut,gate.cross15]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,p0,p2,fee,cut,gate.short41b]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,p0,p1,p2,fee,cut,gate.cross3]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,p0,p1,p2,fee,cut,gate.cross3,gate.cross15]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,p0,p1,p2,fee,cut,gate.cross15]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,p0,p2,fee,cut,gate.short41b,mark0]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p17,mn,band.cc,band.xx,p0,p1,p2,fee,cut,gate.cross3]
    · linarith only[b.n0,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,mn,band.cc,band.xx,p0,p2,fee,cut,gate.short41b]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,p0,p2,fee,cut,gate.short63]
end
section
theorem caseP64x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits65 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨298262753,109817879,-415363707,102202596,105479308,-135875186,-68636716,0,9991474,83547741,0,5000000000,-48871723,10511091,1579502,3481622,5351479⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP64x0x60⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨318909531,204880126,-321993049,82544294,125419409,-153391497,-76910391,-24254499,10101325,0,0,5000000000,-38959972,20,1255291,4726359,3293293⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP64x1x60⟩
  norm_num[Line53.total,Line53.offset] at p1
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[p0,fee,b.n0,b.hz,gate.short41b,cut,band.cap,b.n3,band.xx,b.r0,b.p9,b.p8,b.p11,band.cc,band.zn,b.p16,p1]
    · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,cut]
    · linarith only[fee,band.cc,b.n3,gate.cross3,b.p9,cut,b.n0,b.p16,b.p8,p1,b.r0,band.xx,mn,b.n1,band.zn,b.p11]
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,cut]
    · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,cut]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cc,band.xx,p1,band.zn,fee,gate.cross3]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,cut]
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,cut]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.op1,b.r2,b.r3,mn,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,b.p17,cut]
    · have row65:=prices ⟨100000060,100000060,-133333273,61492174,62205135,-123697108,-38507886,4,5744913,-17282003,0,1200000090,-29335940,10,1379671,2857670,2759341⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];exact sharpP64r1213⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[b.n0,ri,b.n3,cut,p0,band.zn,row65,b.r2,b.p11,fee,b.p16,gate.cross15,b.p13,b.n1,band.cc,band.xx,gate.short41b,b.p17]
    · have row65:=prices ⟨100000060,100000060,60,40,120,47865897,-20,4,5,-155683440,0,1200000090,1684750,10,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];exact sharpP64r1214⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[p0,fee,b.p17,gate.short63,gate.cross18,row65,mn,b.n1,band.zn,b.n0,b.p15,b.p8,b.p10,b.p9,band.xx,band.cc,b.p11]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[b.p10,band.cap,cut,b.p8,p0,gate.short41b,fee,band.xx,b.p9,b.n3,b.n0,mn,b.p15,band.cc,le,b.p11]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,cut]
  · linarith only[fee,b.p8,band.zn,b.p15,band.xx,cut,b.p11,b.n0,gate.cross3,p1,b.p9,mn,band.cc,b.p10,b.n1,b.n3]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,cut]
  · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,cut]
  · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cc,band.xx,p1,fee,cut,gate.cross3]
  · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,cut]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,cut]
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.op1,b.r2,b.r3,mn,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,b.p17,cut]
  · have row65:=prices ⟨100000060,100000060,-133333273,61492174,62205135,-123697108,-38507886,4,5759136,-15461462,0,1200000090,-29364386,10,1379671,2857670,2759341⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];exact sharpP64r1226⟩
    norm_num[Line53.total,Line53.offset] at row65
    linarith only[b.p10,fee,cut,b.p15,p0,row65,gate.short41b,b.p17,mn,b.n3,b.hz,b.n0,p1,band.cc,band.xx,b.n1]
  · have row65:=prices ⟨100000060,100000060,60,40,120,36109215,-20,4,5,-143797283,0,1200000090,1682727,10,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[if_neg (by decide)];exact sharpP64r1227⟩
    norm_num[Line53.total,Line53.offset] at row65
    linarith only[band.cap,fee,b.p11,b.p10,band.xx,b.n1,b.p8,mn,b.p15,p1,b.n0,band.cc,b.p9,row65,gate.short63,p0,cut]
end
section
theorem caseF64x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .f 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits65 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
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
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.hz,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.op1,mn,band.cap,band.cc,p0,c0,fee,gate.short41b]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,p0,fee,gate.short63,c1]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,p0,p1,fee,gate.cross3,c0]
    · linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.r0,mn,band.cap,band.cc,p0,fee,c0]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,mn,band.cap,band.cc,p0,p1,fee,gate.cross3,c1]
    · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,p0,p1,fee,gate.cross3,c1]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,p0,p1,fee,gate.cross3,c0]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,mn,band.cap,band.cc,p0,fee,gate.short41b,c0]
    · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,p0,p1,fee,gate.cross3,c2]
    · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,p0,fee,gate.short41b,c2]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,p0,fee,gate.short63,c1]
  · rw[max_eq_right cut] at fee
    constructor
    · linarith only[b.hz,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,mn,band.cap,band.cc,p0,c0,band.zn,fee,cut,gate.short41b]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,p0,fee,cut,gate.short63,c1]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,p0,p1,fee,cut,gate.cross3,c0]
    · linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,mn,band.cap,band.cc,p0,fee,cut,c0]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,p0,p1,fee,cut,gate.cross3,c1]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,p0,p1,fee,cut,gate.cross3,c1]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,p0,p1,fee,cut,gate.cross3,c0]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,p0,fee,cut,gate.short41b,c0]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,p0,p1,fee,cut,gate.cross3,c2]
    · linarith only[b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.p17,mn,band.cap,band.cc,band.xx,p0,fee,cut,gate.short41b,c2]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,p0,fee,cut,gate.short63,c1]
end
section
theorem caseA128x60 {P:ℤ} (hp:128≤P) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits65 x z:=by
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
  simp only[Fee53] at fee
  constructor
  · linarith only[p0,pp,band.cap,b.p9,fee,b.p15,b.n3,mark0,b.p11,band.cc,gate.short41b,b.p17,b.p10,fine64,mn,b.p8]
  · linarith only[gate.short41b,b.p8,b.p11,band.cc,fee,p0,b.n0,b.n1,fine64,b.p17,b.p10,mark0,b.p15,mn,pp,b.p9]
  · linarith only[pp,b.n0,b.n3,b.p8,b.p17,p0,b.p15,b.n1,b.p11,b.p10,mn,p1,band.cc,gate.cross3,b.p9,fee,fine64]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,band.cap,mn,p0,p2,band.cc,band.xx,fee,pp]
  · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,band.cap,mn,p0,p1,p2,band.cc,band.xx,fee,pp]
  · linarith only[b.p10,b.p17,b.p9,fee,b.n0,p0,b.p15,band.cc,fine64,b.p8,p1,gate.cross3,pp,b.p11,mark0,mn,b.n1]
  · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,band.cap,mn,p0,p1,p2,band.cc,band.xx,fee,pp]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cc,band.xx,pp,p2,fee,fine64,mark0]
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,p1,p2,band.cc,band.xx,fee,pp]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,p2,band.cc,band.xx,fee,pp]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,band.cap,mn,p0,p2,band.cc,band.xx,fee,pp]
end
section
theorem caseA32x60 (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits65 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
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
  simp only[Fee53] at fee
  constructor
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,mn,band.cap,band.cc,band.xx,p2,fee,c0]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,band.cc,band.xx,p2,fee,c1]
  · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,band.cc,band.xx,p1,p2,fee,c0]
  · linarith only[b.hz,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,band.cc,band.xx,p0,p2,fee,c0]
  · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,band.cc,band.xx,p0,p1,p2,fee,c1]
  · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,band.cc,band.xx,p1,p2,fee,c1]
  · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,band.cc,band.xx,p1,p2,fee,c0]
  · linarith only[b.hz,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,band.cc,band.xx,p0,p2,fee,c0]
  · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,band.cap,band.cc,band.xx,p1,p2,fee,c1]
  · linarith only[b.hz,b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,band.cap,band.cc,band.xx,p2,fee,c0]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,mn,band.cap,band.cc,band.xx,p2,fee,c1]
end
section
theorem caseE32x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits65 x z:=by
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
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
  constructor
  · linarith only[b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,p1,gate.cross3,gate.cross15,c0]
  · linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,p0,p2,gate.short41b,gate.cross15,c1]
  · have row65:=prices ⟨100000060,60582420,-54611974,47572973,28520786,364504211,-43300627,4,10507619,-345109964,0,1200000090,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,sharpE32r1361⟩⟩
    norm_num[Line53.total,Line53.offset] at row65
    linarith only[b.p16,b.p17,band.cc,mark0,b.p13,b.n3,band.cap,gate.cross3,band.zn,b.r2,b.p11,b.p9,b.r0,mn,p1,row65]
  · linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,p0,p2,gate.short41b,gate.cross15,c0]
  · linarith only[b.n0,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,p0,p1,gate.cross3,c1]
  · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,c1,gate.cross3,mark0]
  · linarith only[mark0,gate.cross3,p0,b.p9,b.r1,b.p11,c0,b.n3,b.p16,band.cap,mn,b.r2,band.zn,b.p13,band.cc,b.p17]
  · linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,p0,p2,gate.short41b,gate.cross15,c0]
  · have row65:=prices ⟨100000060,77781254,-110003176,37832688,29192009,-24045798,-38121534,4248762,9290284,0,0,1200000090,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,sharpE32r1367⟩⟩
    norm_num[Line53.total,Line53.offset] at row65
    linarith only[band.cc,b.p9,gate.cross15,band.zn,b.p13,row65,b.p17,b.n0,le,p2,gate.cross3,p1,b.p16,b.r3]
  · have row65:=prices ⟨100000060,54757726,-71807031,33133862,21967475,-6757626,-31765020,4898827,8428828,0,0,1200000090,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,sharpE32r1368⟩⟩
    norm_num[Line53.total,Line53.offset] at row65
    linarith only[p1,b.n3,gate.cross3,p2,b.p16,row65,b.p17,b.r3,b.p13,gate.cross15,b.n0,band.cc,b.p9,band.zn]
  · linarith only[band.cc,b.r0,b.p15,b.n0,band.cap,p2,b.n1,c1,gate.short41b,mn,gate.cross18,b.p9,b.p10,b.p11,b.p16,b.p17]
end
section
theorem caseE128x60 {P:ℤ} (hp:128≤P) (level:Levels53 P) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits65 x z:=by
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
    constructor
    · linarith only[b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,p0,p1,gate.cross3,gate.cross15,c0]
    · linarith only[b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,band.cap,band.cc,p0,gate.short41b,gate.cross18,c1]
    · linarith only[b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.r0,b.r1,b.r2,mn,band.cap,band.cc,p0,p1,gate.cross3,c0]
    · linarith only[b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r0,b.r3,ri,mn,band.cap,band.cc,p0,gate.short41b,c0]
    · linarith only[b.n0,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,p0,p1,gate.cross3,c1]
    · linarith only[b.n0,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r1,b.r2,mn,band.cap,band.cc,p0,p1,gate.cross3,c1]
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,p0,p1,gate.cross3,c0]
    · linarith only[b.n0,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,p0,gate.short41b,gate.cross15,c0]
    · have row65:=prices ⟨100000060,76836254,-82042907,40046161,29956163,-5817267,-39940916,4,9830214,-21022493,0,1200000090,68179,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,sharpE128r1400 (by decide)⟩⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[b.p17,ri,b.p13,b.r3,band.cc,b.n1,band.zn,b.p9,c1,b.n3,row65,gate.cross15,p0,b.n0,b.p16]
    · linarith only[b.n0,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.r3,ri,band.cap,band.cc,p0,p1,gate.cross15,c2]
    · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,p0,gate.short41b,gate.cross15,c1]
  · have pp:256≤(P:ℚ):=by exact_mod_cast h256
    have mn:4*((x 18-x 19)/2)+2*256≤x 15-2*x 19:=by linarith only[pp,band.mn]
    have fine64:=band.fine hp
    have mark0:=prices ⟨35057084,2527347,-30538998,8709879,6560220,-2169476,-8699656,1069893,2125578,50,0,5000000000,7012,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stE256range0x64 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at mark0
    have mark1:=prices ⟨32402856,16200099,-25212982,7168036,5439055,-1815003,-7198772,1178919,1790730,50,0,5000000000,265,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stE256high0x64 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at mark1
    have mark2:=prices ⟨229649499,104813669,-117211302,55314315,41815163,-44449935,-55445416,9083151,13774512,50,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,stE256volume0x64 h256⟩⟩
    norm_num[Line53.total,Line53.offset] at mark2
    constructor
    · linarith only[b.hz,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,mn,band.cap,band.cc,p0,p1,gate.cross13,mark0]
    · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,p0,gate.short63,gate.cross15,fine64,mark1]
    · linarith only[b.n0,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r1,mn,band.cap,band.cc,p0,p1,gate.cross3,gate.cross15]
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,mn,band.cc,p0,gate.short41b,gate.cross13]
    · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,p0,p1,gate.cross3]
    · linarith only[b.n0,b.n1,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r1,b.r2,mn,band.cap,band.cc,p0,p1,gate.cross3]
    · linarith only[b.n0,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r1,b.r2,mn,band.cap,band.cc,p0,p1,gate.cross15]
    · linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cc,p0,gate.short41b,gate.short63,gate.cross15,fine64,mark0]
    · have row65:=prices ⟨100000060,80062549,-108613367,40015011,29974734,-32788887,-40047538,4,9811528,-54,0,1200000090,246731,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,sharpE128r1421 (by omega)⟩⟩
      norm_num[Line53.total,Line53.offset] at row65
      linarith only[b.n3,row65,b.n0,b.r3,band.zn,mark2,gate.cross15,ri,mark0,b.p13,band.cc,b.p17,b.n1,b.p9,b.p16]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p16,b.p17,b.r3,band.cc,p0,band.zn,gate.short41b,gate.cross15,fine64,mark2]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p14,b.p16,b.p17,b.r0,mn,band.cc,p0,gate.short63,gate.cross18]
end
section
theorem caseA64x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits65 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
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
  constructor
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,mn,band.cap,band.cc,band.xx,fee,c0,c1]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,mn,band.cap,band.cc,p0,fee,c2]
  · linarith only[band.cc,b.p10,b.p15,fee,p1,b.n3,b.n0,gate.cross3,mn,b.p9,b.p17,b.p8,p0,b.p11,b.n1]
  · linarith only[b.hz,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.op1,mn,band.cap,band.cc,p0,fee,c1]
  · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.op1,mn,band.cap,band.cc,p0,p1,fee,c2]
  · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,p0,p1,c2,fee,gate.cross3]
  · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,mn,band.cap,band.cc,p0,p1,fee,c1]
  · linarith only[b.hz,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.op1,mn,band.cap,band.cc,p0,fee,c1]
  · linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p16,b.p17,b.op1,b.r0,mn,band.cap,band.cc,band.xx,p0,p1,fee,c0]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,c0]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,band.cc,p0,fee,c2]
end
section
theorem caseE64x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits65 x z:=by
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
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
  constructor
  · linarith only[b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,p1,gate.cross3,gate.cross15,c0]
  · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,p0,gate.short41b,gate.cross15,mark0]
  · have row65:=prices ⟨100000060,63358764,-42359850,48110591,34308464,6474211,-46927525,4,11436120,0,0,1200000090,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,sharpE64r1477⟩⟩
    norm_num[Line53.total,Line53.offset] at row65
    linarith only[b.n0,band.cc,row65,b.p17,b.r1,mn,le,b.n3,p1,gate.cross3,b.p8,b.p16,b.p13,b.p9,b.p11]
  · linarith only[b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r0,b.r3,ri,mn,band.cap,band.cc,p0,gate.short41b,c0]
  · linarith only[b.p16,p1,b.n0,c0,band.cc,b.p8,b.r1,b.p13,band.zn,b.p9,mn,band.cap,mark0,b.p11,gate.cross3,le]
  · have row65:=prices ⟨100000060,61544708,-129568136,47015956,32257785,17137519,-45301076,4,11142575,0,0,1200000090,124074,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,sharpE64r1480⟩⟩
    norm_num[Line53.total,Line53.offset] at row65
    linarith only[p1,le,b.p17,b.p16,b.p11,row65,b.p13,gate.cross3,b.r1,b.r0,ri,b.n0,band.cc,mn,b.r2]
  · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,p1,gate.cross3,c0]
  · linarith only[b.n0,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r0,b.r3,mn,band.cap,band.cc,p0,gate.short41b,c0]
  · have row65:=prices ⟨100000060,67836998,-68500645,34250392,24375669,10337626,-33586606,4,7870000,-58853813,0,1200000090,634508,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,sharpE64r1483⟩⟩
    norm_num[Line53.total,Line53.offset] at row65
    linarith only[b.n1,p1,ri,row65,band.cc,c1,band.zn,b.p16,gate.cross15,b.p9,b.p13,b.p17,b.r3,mark0,b.n0]
  · linarith only[b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,p0,p1,gate.cross3,gate.cross15,c1]
  · linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p14,b.p16,b.p17,b.r0,mn,band.cc,p0,gate.short63,gate.cross18]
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
 (pr:Strong53 x z 0 0 back 0):Fits65 x z:=by
 have b:=base.plain53
 rcases pr with ⟨ri,le,early|⟨m,P,ne,lev,_,w⟩⟩|⟨ri,le,P,lev,_,w⟩
 ·exact (early60 gate b ri le early (by norm_num) (by norm_num) (by norm_num)).1
 ·cases m with
  | g =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseG32x60 gate b ri le w
   ·exact caseG64x60 gate b ri le w
   exact caseG128x60 hp lev gate b ri le w
  | f =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseF32x60 gate b ri le w
   ·exact caseF64x60 gate b ri le w
   exact caseF128x60 hp gate b ri le w
  | p =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseP32x60 gate b ri le w
   ·exact caseP64x60 gate b ri le w
   exact caseP128x60 hp gate b ri le w
  | a =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseA32x60 b ri le w
   ·exact caseA64x60 gate b ri le w
   exact caseA128x60 hp gate b ri le w
  | even => exact (ne rfl).elim
 rcases levels60 lev with rfl|rfl|hp
 ·exact caseE32x60 gate b ri le w
 ·exact caseE64x60 gate b ri le w
 exact caseE128x60 hp lev gate b ri le w
