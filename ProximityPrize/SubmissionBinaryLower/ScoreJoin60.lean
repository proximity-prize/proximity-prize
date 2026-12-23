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
theorem caseP128x60 {P:ℤ} (hp:128≤P) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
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
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,cut]
    · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,cut]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,p1,band.cc,band.xx,fee,pp,b.p8,cut]
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,cut]
    · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,b.p8,cut]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,p1,band.cc,band.xx,fee,pp,b.p8,cut]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,b.p8,cut]
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,cut]
    · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r0,b.r3,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,b.p8,cut]
    · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,band.xx,fee,cut,pp]
    · linarith only[b.hz,b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,band.cap,p0,p1,band.cc,band.xx,fee,pp,b.p8,mn,cut]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,cut]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,cut]
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,p1,band.cc,band.xx,fee,pp,b.p8,cut]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,cut]
  · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,b.p8,cut]
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,p1,band.cc,band.xx,fee,pp,b.p8,cut]
  · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,b.p8,cut]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,cut]
  · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r0,b.r3,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,b.p8,cut]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,band.xx,fee,cut,pp]
  · linarith only[b.hz,b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,band.cap,p0,p1,band.cc,band.xx,fee,pp,b.p8,mn,cut]
end
section
theorem caseG128x60 {P:ℤ} (hp:128≤P) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .g P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨251506889,109817879,-415363707,91490545,116191358,-188305586,-57079708,0,3264103,113197927,0,5000000000,-59936693,20,5566440,0,4250860⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x0x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x1x60 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,cut]
    · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,cut]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,p1,band.cc,band.xx,fee,pp,b.p8,cut]
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,cut]
    · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,b.p8,cut]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,p1,band.cc,band.xx,fee,pp,b.p8,cut]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,b.p8,cut]
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,cut]
    · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,band.xx,fee,cut,pp]
    · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,band.xx,fee,cut,pp]
    · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,cut]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,cut]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,cut]
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,p1,band.cc,band.xx,fee,pp,b.p8,cut]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,cut]
  · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,b.p8,cut]
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,p1,band.cc,band.xx,fee,pp,b.p8,cut]
  · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,b.p8,cut]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,cut]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,band.xx,fee,cut,pp]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,band.xx,fee,cut,pp]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,pp,cut]
end
section
theorem caseG32x60 (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .g 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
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
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,p0,p2,band.cc,band.xx,fee,cut]
    · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,p0,p2,band.cc,band.xx,fee,cut]
    · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,p2,band.xx,fee,cut]
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,p0,p2,band.cc,band.xx,fee,cut]
    · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,mn,p0,p1,p2,band.cc,band.xx,fee,b.p8,cut]
    · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,p2,band.xx,fee,cut]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,mn,p0,p1,p2,band.cc,band.xx,fee,b.p8,cut]
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,p0,p2,band.cc,band.xx,fee,cut]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,p1,p2,band.cc,band.xx,fee,b.p8,cut]
    · linarith only[b.hz,b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,p0,p2,band.cc,band.xx,fee,b.p8,cut]
    · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,p0,p2,band.cc,band.xx,fee,cut]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,p0,p2,band.cc,band.xx,fee,cut]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,p0,p2,band.cc,band.xx,fee,cut]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,p2,band.xx,fee,cut]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,p0,p2,band.cc,band.xx,fee,cut]
  · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,mn,p0,p1,p2,band.cc,band.xx,fee,b.p8,cut]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,p2,band.xx,fee,cut]
  · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,mn,p0,p1,p2,band.cc,band.xx,fee,b.p8,cut]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,p0,p2,band.cc,band.xx,fee,cut]
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,p1,p2,band.cc,band.xx,fee,b.p8,cut]
  · linarith only[b.hz,b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,p0,p2,band.cc,band.xx,fee,b.p8,cut]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,p0,p2,band.cc,band.xx,fee,cut]
end
section
theorem caseP64x60 (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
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
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,cut]
    · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,cut]
    · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.r0,mn,p1,band.cc,band.xx,fee,cut]
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,cut]
    · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,cut]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,p1,band.cc,band.xx,fee,b.p8,cut]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,cut]
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,cut]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.op1,b.r2,b.r3,mn,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,b.p17,cut]
    · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,band.xx,fee,cut]
    · linarith only[b.hz,b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,mn,cut]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,cut]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,cut]
  · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.r0,mn,p1,band.cc,band.xx,fee,cut]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,cut]
  · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,cut]
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,p1,band.cc,band.xx,fee,b.p8,cut]
  · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,cut]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,cut]
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.op1,b.r2,b.r3,mn,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,b.p17,cut]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,band.xx,fee,cut]
  · linarith only[b.hz,b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,mn,cut]
end
section
theorem caseF64x60 (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .f 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨380730093,109819379,-415363107,91827719,115854784,-147998317,-38161470,0,34896208,0,0,5000002400,-78643705,320,5118518,0,1947018⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF64x0x60⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1271269658,1015172944,-1211290587,302142515,706380473,-605645304,-292000284,-119596666,100051681,267091658,0,5000000000,-268791915,35337996,25509784,0,5558427⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteF64x1x60⟩
  norm_num[Line53.total,Line53.offset] at p1
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,band.xx,fee,cut]
    · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.r0,mn,p0,band.cc,band.xx,fee,cut]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,cut]
    · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,band.xx,fee,cut]
    · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,cut]
    · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,band.xx,fee,cut]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,cut]
    · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.r0,mn,p0,band.cc,band.xx,fee,cut]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,b.p10,b.p15,cut]
    · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.p16,b.p17,b.op1,b.r0,mn,p0,band.cc,band.xx,fee,b.p10,b.p15,cut]
    · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.r0,mn,p0,band.cc,band.xx,fee,cut]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,band.xx,fee,cut]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.r0,mn,p0,band.cc,band.xx,fee,cut]
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,cut]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,band.xx,fee,cut]
  · linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,cut]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,band.xx,fee,cut]
  · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,cut]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.r0,mn,p0,band.cc,band.xx,fee,cut]
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,band.cap,p0,p1,band.cc,band.xx,fee,b.p8,b.p10,b.p15,cut]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.p16,b.p17,b.op1,b.r0,mn,p0,band.cc,band.xx,fee,b.p10,b.p15,cut]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.r0,mn,p0,band.cc,band.xx,fee,cut]
end
section
theorem caseA128x60 {P:ℤ} (hp:128≤P) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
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
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,band.cap,mn,p0,p2,band.cc,band.xx,fee,pp]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,band.cap,mn,p0,p2,band.cc,band.xx,fee,pp]
  · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,mn,p1,p2,band.cc,band.xx,fee,pp]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,band.cap,mn,p0,p2,band.cc,band.xx,fee,pp]
  · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,band.cap,mn,p0,p1,p2,band.cc,band.xx,fee,pp]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,p2,band.xx,fee,pp]
  · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,band.cap,mn,p0,p1,p2,band.cc,band.xx,fee,pp]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,band.cap,mn,p0,p2,band.cc,band.xx,fee,pp]
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,p1,p2,band.cc,band.xx,fee,pp]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,mn,p2,band.cc,band.xx,fee,pp]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,band.cap,mn,p0,p2,band.cc,band.xx,fee,pp]
end
section
theorem caseA32x60 (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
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
  simp only[Fee53] at fee
  constructor
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,band.cap,mn,p0,p2,band.cc,band.xx,fee]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,band.cap,mn,p0,p2,band.cc,band.xx,fee]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,p2,band.xx,fee]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,band.cap,mn,p0,p2,band.cc,band.xx,fee]
  · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,band.cap,mn,p0,p1,p2,band.cc,band.xx,fee]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,p2,band.xx,fee]
  · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,band.cap,mn,p0,p1,p2,band.cc,band.xx,fee]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,band.cap,mn,p0,p2,band.cc,band.xx,fee]
  · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,band.cap,mn,p0,p1,p2,band.cc,band.xx,fee]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,p2,band.xx,fee]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.op1,band.cap,mn,p0,p2,band.cc,band.xx,fee]
end
section
theorem caseE32x60 (b:Plain53 x z) (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨3043779282,1552694167,-4572197481,1390858616,1034454662,-992803314,-1374491190,170018314,323669303,657364105,0,50000000000,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE32x0x60⟩⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨49418186956,29640489420,-29692604089,15451326300,9270795820,-4918366499,-14215220104,0,3708318289,0,0,50000000000,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE32x1x60⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨3841928214,2115855192,-2345176817,1166506008,786092945,-990726757,-1115400716,246281655,278202680,0,0,50000000000,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE32x2x60⟩⟩
  norm_num[Line53.total,Line53.offset] at p2
  constructor
  · linarith only[b.hz,b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r2,band.cap,mn,p0,p2,band.cc]
  · linarith only[b.hz,b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,band.cap,mn,p0,p2,band.cc]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,p2]
  · linarith only[b.hz,b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,band.cap,mn,p0,p2,band.cc]
  · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r0,b.r3,band.cap,mn,p0,p1,band.cc]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,p2]
  · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r0,b.r3,band.cap,mn,p0,p1,band.cc]
  · linarith only[b.hz,b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.op1,b.r0,b.r3,band.cap,mn,p0,p2,band.cc]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,p2]
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r3,p1,p2,band.cc,b.hz,b.p8,b.p10,b.p12,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r0,b.r1,b.r2,ri,le,band.cap,mn,band.zn,p0]
  · linarith only[b.hz,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,band.cap,mn,p0,p2,band.cc]
end
section
theorem caseE128x60 {P:ℤ} (hp:128≤P) (b:Plain53 x z) (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE128x0x60 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE128x1x60 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  constructor
  · linarith only[b.hz,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r0,b.r3,mn,p0,p1,band.cc,pp,b.n0,b.n1,b.p8,b.p10,b.p12,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,ri,le,band.cap,band.zn]
  · linarith only[b.hz,b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r0,b.r3,mn,p0,band.cc,pp]
  · linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.op1,ri,b.r0,b.r1,band.cap,mn,p0,p1,band.cc,pp]
  · linarith only[b.hz,b.n0,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r0,b.r3,mn,p0,band.cc,pp,b.n1,b.p8,b.p10,b.p12,b.p15,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.r1,b.r2,ri,le,band.cap,band.zn,p1]
  · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r0,b.r3,band.cap,mn,p0,p1,band.cc,pp]
  · linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.op1,ri,b.r0,b.r1,band.cap,mn,p0,p1,band.cc,pp]
  · linarith only[b.n0,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r0,b.r1,b.r2,band.cap,mn,p0,p1,band.cc,pp]
  · linarith only[b.hz,b.n0,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r0,b.r3,mn,p0,band.cc,pp]
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.op1,ri,b.r3,band.cap,p0,p1,band.cc,pp]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p9,b.p13,b.p14,b.p16,b.p17,b.op1,ri,b.r3,p0,band.cc,pp]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p11,b.p14,b.p16,b.p17,b.op1,b.r0,mn,p0,band.cc,pp]
end
section
theorem caseA64x60 (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .a 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨206833299,109817879,-415363707,98924652,108757251,-163301451,-23695308,0,60918365,0,0,5000000000,-93111690,29205283,5060949,0,4867544⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA64x0x60⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1464960135,1261061203,-1478220514,513947569,716821815,-483655891,-203898931,-101437123,304706594,0,0,5000000000,-489571002,146259185,30980778,0,24376528⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteA64x1x60⟩
  norm_num[Line53.total,Line53.offset] at p1
  simp only[Fee53] at fee
  constructor
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.op1,mn,p0,band.cc,band.xx,fee]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.op1,mn,p0,band.cc,band.xx,fee]
  · linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,mn,p0,p1,band.cc,band.xx,fee]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.op1,mn,p0,band.cc,band.xx,fee]
  · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.op1,mn,p0,p1,band.cc,band.xx,fee]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,ri,le,b.r0,b.r1,b.r2,b.r3,mn,band.zn,band.cap,band.cc,p0,p1,band.xx,fee]
  · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.r0,mn,p0,p1,band.cc,band.xx,fee]
  · linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.op1,mn,p0,band.cc,band.xx,fee]
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,mn,p0,p1,band.cc,band.xx,fee]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.op1,b.r0,mn,p0,band.cc,band.xx,fee]
  · linarith only[b.hz,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.op1,mn,p0,band.cc,band.xx,fee]
end
section
theorem caseE64x60 (b:Plain53 x z) (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨483223508,166051726,-462289094,139969942,103175996,-108719589,-138795598,19867225,33361410,0,0,5000000000,767165,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE64x0x60⟩⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1005517523,676406247,-717060416,356120739,240905212,-95763555,-339661358,-22444583,82296805,0,0,5000000000,20,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE64x1x60⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  constructor
  · linarith only[b.hz,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,ri,b.r0,b.r3,mn,p0,band.cc]
  · linarith only[b.hz,b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r0,b.r3,mn,p0,band.cc]
  · linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,ri,b.r0,b.r1,mn,p1,band.cc]
  · linarith only[b.hz,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,ri,b.r0,b.r3,mn,p0,band.cc]
  · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r0,b.r2,mn,p0,p1,band.cc]
  · linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,ri,b.r0,b.r1,mn,p1,band.cc]
  · linarith only[b.n0,b.n3,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r0,b.r1,b.r2,mn,p0,p1,band.cc]
  · linarith only[b.hz,b.n0,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r0,b.r2,mn,p0,band.cc]
  · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r0,b.r3,p0,p1,band.cc]
  · linarith only[b.hz,b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.op1,b.r2,b.r3,p0,band.cc]
  · linarith only[b.hz,b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.r0,mn,p0,band.cc]
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 1950000
set_option maxRecDepth 6400
private theorem levels60 {P:ℤ} (lp:Levels53 P):P=32∨P=64∨128≤P:=by
 unfold Levels53 at lp
 omega
theorem stationaryCases60 {x:ℕ→ℚ} {z back:ℚ} (base:Core48 x z)
 (pr:Strong53 x z 0 0 back 0):Fits60 x z:=by
 have b:=base.plain53
 rcases pr with ⟨ri,le,early|⟨m,P,ne,lev,_,w⟩⟩|⟨ri,le,P,lev,_,w⟩
 ·exact (early60 b ri le early).elim
 ·cases m with
  | g =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseG32x60 b ri le w
   ·exact caseG64x60 b ri le w
   exact caseG128x60 hp b ri le w
  | f =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseF32x60 b ri le w
   ·exact caseF64x60 b ri le w
   exact caseF128x60 hp b ri le w
  | p =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseP32x60 b ri le w
   ·exact caseP64x60 b ri le w
   exact caseP128x60 hp b ri le w
  | a =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseA32x60 b ri le w
   ·exact caseA64x60 b ri le w
   exact caseA128x60 hp b ri le w
  | even => exact (ne rfl).elim
 rcases levels60 lev with rfl|rfl|hp
 ·exact caseE32x60 b ri le w
 ·exact caseE64x60 b ri le w
 exact caseE128x60 hp b ri le w
