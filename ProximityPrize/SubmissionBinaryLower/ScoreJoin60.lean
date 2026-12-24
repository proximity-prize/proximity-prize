import ProximityPrize.SubmissionBinaryLower.PriceSiteA32y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteE32y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteF64y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteG32y60
import ProximityPrize.SubmissionBinaryLower.PriceSiteP64y60
import ProximityPrize.SubmissionBinaryLower.ScoreCapA64xhigh063
import ProximityPrize.SubmissionBinaryLower.ScoreCapA64xrange063
import ProximityPrize.SubmissionBinaryLower.ScoreCapA64xvolume063
import ProximityPrize.SubmissionBinaryLower.ScoreCapE128xhigh063
import ProximityPrize.SubmissionBinaryLower.ScoreCapE128xrange063
import ProximityPrize.SubmissionBinaryLower.ScoreCapE128xvolume063
import ProximityPrize.SubmissionBinaryLower.ScoreCapE32bhigh0063
import ProximityPrize.SubmissionBinaryLower.ScoreCapE32blow0563
import ProximityPrize.SubmissionBinaryLower.ScoreCapE32brange0063
import ProximityPrize.SubmissionBinaryLower.ScoreCapE32xden063
import ProximityPrize.SubmissionBinaryLower.ScoreCapE64bvolume0363
import ProximityPrize.SubmissionBinaryLower.ScoreCapE64bvolume0563
import ProximityPrize.SubmissionBinaryLower.ScoreCapE64xrange063
import ProximityPrize.SubmissionBinaryLower.ScoreCapF64xrange063
import ProximityPrize.SubmissionBinaryLower.ScoreCapF64xvolume063
import ProximityPrize.SubmissionBinaryLower.ScoreCapG128xhigh063
import ProximityPrize.SubmissionBinaryLower.ScoreCapG128xvolume063
import ProximityPrize.SubmissionBinaryLower.ScoreCapP128xvariation063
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
theorem caseP128x60 {P:ℤ} (hp:128≤P) (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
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
  have capP128xvariation0:=prices ⟨686255159432,559098567206,-1372510313722,340457005746,345798152206,-346583633010,-218641560019,0,38544957289,0,0,5000000000030,-167520817589,1986821754,7423591372,14847182744,15998764785⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capP128xvariation0 hp⟩
  norm_num[Line53.total,Line53.offset] at capP128xvariation0
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.hz,b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.short39,b.r0,mn,band.cap,band.cc,band.xx,p0,p1,fee,pp]
    · linarith only[b.n1,b.op1,b.p11,b.r0,b.n0,b.p10,fee,mn,band.cap,b.p9,b.s,band.xx,p0,band.cc,b.p15,b.p16,b.p17,b.hz,pp]
    · linarith only[fee,b.n3,b.p10,b.n0,mn,b.p15,b.r0,b.p11,b.p14,b.p17,band.cc,b.p16,b.op1,b.n1,p1,band.xx,b.p9,pp]
    · linarith only[b.p17,b.n0,b.p15,fee,b.p14,b.p16,band.cc,b.p10,band.xx,p0,b.p11,p1,b.r0,band.cap,b.p9,b.hz,b.short39,mn,pp]
    · linarith only[band.xx,p0,b.p10,b.p11,band.cc,b.p17,b.p14,b.n0,b.p16,mn,p1,b.n1,fee,b.p15,b.r0,band.cap,b.p9,b.op3,pp]
    · linarith only[b.p9,b.p17,b.n1,p1,mn,band.xx,b.n0,b.op1,b.p10,b.p15,b.p16,b.n3,fee,b.p11,b.r0,band.cc,b.p14,pp]
    · linarith only[b.p14,b.r0,b.p9,b.op3,b.n3,p0,fee,b.p17,b.p16,p1,b.p15,b.p11,band.cap,band.xx,b.p10,mn,b.n0,band.cc,pp]
    · linarith only[b.p17,b.p15,b.p10,b.p9,band.xx,b.r0,p0,b.op1,mn,fee,p1,band.cap,b.p11,b.n0,b.p16,b.n3,band.cc,b.hz,pp]
    · linarith only[fee,b.p9,b.p16,b.s,b.op3,b.p14,b.r2,b.n0,b.p11,b.p13,mn,b.n1,p1,b.r1,band.xx,b.hz,band.cc,pp]
    · linarith only[b.p15,b.n3,b.p11,b.short39,b.r1,b.p13,b.r2,band.xx,band.cc,p1,b.p9,b.n0,b.p10,b.op1,fee,b.hz,b.p14,b.p16,pp]
    · linarith only[b.p15,b.n1,b.p17,band.cap,band.cc,b.p10,capP128xvariation0,band.xx,b.p11,p0,b.p14,b.op1,b.p9,b.n0,fee,b.p8,b.hz,pp]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[b.s,cut,band.cap,b.p10,b.p9,band.cc,p0,band.xx,b.p11,b.short39,b.p15,mn,b.p8,b.n3,fee,b.n0,pp]
  · linarith only[b.p17,b.n0,band.cap,mn,b.p15,fee,b.op1,b.s,band.xx,b.p9,p0,b.n1,b.p11,band.cc,b.p8,b.p10,b.hz,pp]
  · linarith only[b.n0,b.p10,b.p8,mn,b.n3,band.cc,b.p9,band.xx,p1,b.p16,b.p11,b.r0,fee,b.n1,b.p15,b.op1,b.p14,pp]
  · linarith only[band.cap,b.p10,b.s,b.p9,p0,band.xx,band.cc,b.p8,fee,b.short39,b.p11,mn,b.p15,cut,b.n0,b.n3,pp]
  · linarith only[b.op1,p0,b.p8,b.n3,cut,b.p10,band.cc,band.cap,mn,b.n1,band.xx,b.s,b.p15,b.p11,b.p9,fee,b.n0,pp]
  · linarith only[b.p9,b.p10,b.op1,cut,p1,b.n3,b.p14,fee,mn,b.n0,band.cc,b.p11,b.n1,b.p15,band.xx,b.p8,pp]
  · linarith only[b.p14,b.p9,band.cc,b.p11,cut,fee,b.p15,b.p8,mn,b.op3,p1,band.xx,b.n0,b.n3,b.p10,b.hz,pp]
  · linarith only[p0,b.n3,mn,b.p8,fee,band.cc,band.cap,b.s,band.xx,b.n0,b.op1,b.p11,cut,b.p15,b.p10,b.p9,b.hz,pp]
  · linarith only[b.p14,b.p8,p1,b.p17,b.n1,fee,b.n0,mn,b.p9,b.op3,cut,b.p11,band.xx,band.cc,b.hz,pp]
  · linarith only[b.p9,p1,b.n1,fee,b.p10,b.p15,mn,b.short39,b.n3,b.n0,cut,b.p17,b.hz,band.cc,band.xx,pp]
  · linarith only[band.cc,band.xx,b.p14,b.short39,b.p11,b.p15,mn,fee,b.p8,b.p9,b.p10,b.n1,b.n0,cut,capP128xvariation0,pp]
end
section
theorem caseG128x60 {P:ℤ} (hp:128≤P) (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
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
  have capG128xhigh0:=prices ⟨103608637587,79969008866,-224349924906,49183795728,62991167816,-41590744630,-30785211697,10614011145,3943585440,0,0,5000000000030,-32439414665,0,3002249513,103652453,2271598573⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capG128xhigh0 hp⟩
  norm_num[Line53.total,Line53.offset] at capG128xhigh0
  have capG128xvolume0:=prices ⟨633913032426,408728946354,-570949024841,208613691267,263635296465,-472248986631,-127457539272,0,16238390392,0,0,5000000000030,-138395328767,0,13527475727,581722267,9365625583⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capG128xvolume0 hp⟩
  norm_num[Line53.total,Line53.offset] at capG128xvolume0
  have crs3:=extra.1
  have endcross:=extra.2
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.p10,fee,b.p11,band.cap,p0,b.n0,b.p9,b.n3,b.s,b.r0,mn,short41b,b.p17,band.cc,b.p16,b.p15,pp]
    · linarith only[endcross,b.p16,b.p8,b.r0,band.cap,band.xx,p0,capG128xhigh0,b.p11,b.n0,b.n1,b.p15,mn,b.p9,fee,band.cc,b.p10,b.s,pp]
    · linarith only[b.r0,b.p14,band.cc,band.xx,b.n1,fee,p1,b.p9,mn,b.p16,b.p11,b.p8,b.n3,b.p15,crs3,b.n0,b.p10,pp]
    · linarith only[b.r0,b.n3,band.cc,b.short39,b.p17,b.p16,b.p9,b.n0,mn,b.p10,p0,band.cap,fee,b.s,b.p11,b.p15,pp]
    · linarith only[b.p16,band.cap,b.n0,b.p15,b.op3,b.p9,b.p10,band.cc,p1,b.r0,band.xx,b.p17,b.n1,p0,b.p11,mn,b.p14,fee,pp]
    · linarith only[b.p11,b.n0,p1,b.n1,b.p10,fee,b.p15,b.p8,b.p9,b.p16,band.cc,b.n3,b.p14,mn,band.xx,crs3,b.r0,pp]
    · linarith only[band.cc,b.p15,p1,b.r0,b.p11,b.p14,mn,b.n3,b.p16,b.p9,band.cap,fee,b.op1,band.xx,p0,b.p17,b.n0,b.p10,pp]
    · linarith only[b.p9,p0,b.s,band.cap,fee,b.p15,b.r0,b.p17,short41b,b.p16,band.cc,b.p10,b.n0,b.p11,b.n3,mn,pp]
    · linarith only[p0,mn,b.r3,band.xx,b.p10,band.cc,b.p13,b.p16,b.n0,fee,b.n1,b.p11,b.p9,b.p8,band.cap,b.p15,b.hz,p1,b.op1,pp]
    · linarith only[b.n1,band.cc,b.p9,band.xx,b.r0,b.op1,b.r1,mn,b.p13,capG128xvolume0,b.n3,b.n0,b.p14,b.p16,fee,b.p11,b.hz,pp]
    · linarith only[b.op1,p0,b.p11,band.xx,b.p8,b.p17,fee,b.p9,capG128xvolume0,band.cc,b.p10,b.n0,b.n1,mn,band.cap,b.p15,b.hz,pp]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[cut,b.n0,band.cc,p0,b.s,b.p11,mn,b.n3,b.p8,b.op1,b.p10,band.cap,fee,b.p15,b.p9,b.hz,pp]
  · linarith only[b.p15,b.p8,b.p10,b.p11,cut,band.cc,capG128xhigh0,fee,mn,band.cap,b.p9,band.xx,endcross,b.n1,b.n0,p0,b.s,pp]
  · linarith only[b.p10,b.p15,fee,b.p8,band.cc,b.p14,crs3,b.n1,p1,b.n0,b.p9,b.p17,b.p11,b.n3,mn,band.xx,pp]
  · linarith only[b.p11,b.p10,b.n3,b.n0,cut,b.s,b.p9,b.p8,b.p15,band.cc,b.short39,band.cap,mn,p0,fee,pp]
  · linarith only[fee,b.p14,band.xx,mn,b.op1,b.p11,b.p9,p1,band.cap,b.p10,p0,b.p15,band.cc,b.n0,b.n1,cut,b.p8,pp]
  · linarith only[crs3,b.n0,b.p11,mn,b.p10,b.n1,band.cc,b.n3,b.p9,b.p8,p1,fee,band.xx,b.p15,b.p14,cut,pp]
  · linarith only[b.n0,b.n3,band.cc,band.xx,p1,b.p14,b.p9,b.p15,band.cap,b.op1,cut,fee,p0,b.p8,b.p11,mn,b.p10,pp]
  · linarith only[p0,b.p10,mn,b.n3,band.cc,band.cap,fee,b.p11,cut,b.p9,b.n0,short41b,b.p15,b.p8,b.s,pp]
  · linarith only[b.p8,p1,b.op3,cut,band.cap,band.cc,band.xx,b.p9,p0,b.p14,b.n1,mn,b.p11,b.p17,b.n0,fee,pp]
  · linarith only[band.cc,b.p11,band.xx,b.n1,fee,mn,cut,b.n3,b.p17,b.n0,b.p9,capG128xvolume0,b.op1,b.hz,b.p8,pp]
  · linarith only[b.p9,band.cc,b.p10,b.op1,b.p8,mn,band.cap,p0,cut,band.xx,b.n0,b.n1,b.p15,capG128xvolume0,b.p11,fee,b.hz,pp]
end
section
theorem caseG32x60 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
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
  have morep4:=prices ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p4⟩
  norm_num[Line53.total,Line53.offset] at morep4
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.p15,mn,b.p11,b.r0,b.p16,b.s,b.n3,fee,short41b,p0,b.n0,b.p9,b.p17,band.cc,b.p10]
    · linarith only[b.n0,b.p11,b.p15,b.p17,b.r0,band.xx,b.p9,morep4,b.n1,b.p14,b.p16,fee,mn,band.cap,b.op1,b.hz,band.cc,b.p10]
    · linarith only[p1,b.p10,p0,band.cc,b.r0,fee,b.s,b.p11,b.p15,b.n0,b.p9,b.n3,b.p16,b.op1,mn,band.xx,b.p17]
    · linarith only[b.op1,b.r0,band.cc,p0,b.p16,fee,b.p17,b.s,b.n3,b.p9,mn,b.p15,b.p11,b.n0,b.p10,b.hz]
    · linarith only[band.cc,b.n1,mn,band.xx,fee,b.p14,b.p15,p1,b.p17,b.p10,band.cap,morep4,b.p16,b.n0,b.p9,b.r0,b.p11,b.op1]
    · linarith only[b.p16,fee,b.p11,b.n3,b.p10,b.s,b.op3,p1,band.xx,b.p9,band.cc,b.n1,b.p15,b.p17,b.r0,mn,b.n0]
    · linarith only[b.s,band.xx,b.n3,b.r0,b.p15,p1,p0,b.p10,b.p17,b.op1,b.n0,band.cc,mn,fee,b.p9,b.p16,b.p11]
    · linarith only[b.p17,short41b,b.p10,b.s,b.r0,band.cc,b.p11,b.n0,p0,b.p15,fee,b.p9,b.p16,b.n3,mn]
    · linarith only[p2,b.r1,p1,fee,mn,b.p13,b.n1,b.op1,band.cc,b.p11,b.p16,b.n0,band.xx,b.n3,b.r0,b.p9,b.r2]
    · linarith only[b.n3,mn,b.p13,b.n0,b.op1,b.p9,b.p16,band.cc,b.r2,p2,band.xx,b.p11,b.r0,b.p14,b.r1,fee,b.hz]
    · linarith only[band.cc,b.p11,b.p8,b.op1,b.p9,b.p10,morep4,b.n1,fee,band.xx,mn,b.p17,p2,b.n0,band.cap,b.p15,b.hz]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[fee,mn,b.p9,b.p8,cut,b.n0,b.p15,b.n3,b.p11,short41b,b.p10,band.cc,b.s,p0]
  · linarith only[cut,b.n1,b.p15,b.p10,morep4,b.p9,b.p8,fee,band.cc,b.op1,mn,band.xx,b.p11,b.p14,band.cap,b.hz,b.n0]
  · linarith only[fee,b.r0,p1,b.p8,mn,b.p11,band.xx,b.n0,b.s,b.p15,band.cc,b.op3,b.p10,b.p9,b.n1,b.n3,b.p16]
  · linarith only[b.s,p0,fee,b.p10,b.p9,b.p15,b.n3,b.short39,mn,b.n0,b.p11,b.p8,cut,band.cc]
  · linarith only[p1,mn,cut,b.p15,b.op1,p0,b.n1,fee,b.p9,b.p10,b.p11,b.s,band.cc,band.xx,b.n0,b.p8]
  · linarith only[b.p15,b.p10,band.xx,mn,b.n3,b.p11,cut,b.n0,b.op1,b.n1,p1,fee,band.cc,b.s,b.p9,b.p8]
  · linarith only[p0,p1,b.n0,b.p10,b.op1,b.p8,b.s,cut,fee,band.cc,mn,b.p15,b.p9,b.p11,b.n3,band.xx]
  · linarith only[cut,b.p11,b.s,b.p15,fee,b.n0,mn,short41b,b.p10,b.n3,b.p9,b.p8,p0,band.cc]
  · linarith only[band.xx,b.n3,b.p10,b.n0,p2,cut,fee,p1,mn,b.op1,b.p9,b.p17,band.cc,b.p15,b.n1]
  · linarith only[cut,band.cc,b.p15,b.n3,b.p9,b.p10,b.n0,p0,b.op1,b.p17,fee,mn,p2,b.hz,band.xx]
  · linarith only[p2,b.p15,mn,band.cc,b.p11,fee,b.p9,b.n1,b.p10,band.xx,b.op1,p0,b.p17,b.hz,b.p8,b.n0]
end
section
theorem caseP64x60 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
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
  have morep1:=prices ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p1 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at morep1
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[band.cc,p1,b.n3,b.p11,b.p9,b.p15,b.n0,b.r0,b.p17,p0,b.p10,fee,band.xx,b.p16,mn,b.short39,band.cap,b.hz]
    · linarith only[b.p11,b.p16,b.s,b.n1,b.p9,fee,band.xx,b.p15,b.p10,b.short39,b.p17,band.cap,mn,b.n0,band.cc,p0,b.r0]
    · linarith only[b.p17,b.op1,b.p10,b.p16,b.p14,mn,band.cc,fee,b.p15,band.xx,b.n3,p1,b.r0,b.p9,b.p11,b.n1,b.n0]
    · linarith only[band.xx,b.p16,b.p15,band.cc,b.n0,p1,b.p11,band.cap,b.p17,b.n3,b.p10,p0,b.p9,b.short39,mn,fee,b.r0,b.hz]
    · linarith only[mn,band.cc,b.p15,b.p10,fee,b.p11,band.xx,b.r0,b.s,b.p16,p0,band.cap,b.n1,b.op1,b.n0,b.p9,b.n3,b.p17]
    · linarith only[b.p15,b.p9,mn,fee,b.p11,b.p16,b.n3,b.n0,band.cc,band.xx,b.p10,b.n1,b.p17,b.r0,b.p14,p1,b.op1]
    · linarith only[fee,b.p16,b.p14,p1,b.p10,b.p17,b.op1,b.p11,band.cc,b.n3,b.p15,b.r0,b.n0,b.p9,b.op2,band.xx,mn]
    · linarith only[band.cap,b.p17,p0,b.n3,b.p16,b.p15,b.short39,b.p9,b.p10,b.s,fee,band.cc,band.xx,b.n0,b.p11,b.r0,mn]
    · linarith only[b.r0,b.p11,b.n0,b.p13,band.xx,b.op1,b.p16,b.p14,fee,b.p9,band.cc,p1,b.hz,mn,b.r2,b.n1,b.n3]
    · linarith only[b.n3,b.r2,b.op1,b.p11,b.p13,b.short39,mn,b.p9,band.cc,b.n0,b.p16,fee,b.r1,p1,band.xx,b.r0,b.hz]
    · linarith only[fee,b.n1,b.p10,band.xx,b.r0,b.p16,p0,b.p14,p1,b.p9,b.p11,band.cap,band.cc,b.op1,b.p17,b.n0,b.hz,b.p15]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[band.cap,b.op1,band.xx,b.p11,mn,band.cc,b.n3,b.n0,cut,p0,b.p9,b.p8,b.p15,fee,b.s,b.p10,b.hz]
  · linarith only[b.p11,band.cc,band.xx,b.p9,b.p8,b.n1,b.n0,band.cap,b.s,b.p15,b.p17,p0,mn,b.p10,b.short39,fee]
  · linarith only[b.r0,b.p16,b.n1,p1,b.p9,b.n0,fee,b.p10,mn,band.xx,band.cc,b.p14,b.op1,b.p15,b.n3,b.p11,b.p8]
  · linarith only[b.p8,b.p9,b.n0,fee,b.p11,mn,p0,b.p15,b.s,band.cap,band.xx,b.short39,b.n3,cut,band.cc,b.p10]
  · linarith only[band.xx,b.p11,morep1,b.n1,band.cap,b.p15,p0,cut,b.s,b.p9,b.p8,mn,b.n0,fee,b.p10,b.op1,band.cc]
  · linarith only[p1,mn,cut,b.p10,b.p8,b.p9,b.n3,band.cc,band.xx,b.p11,b.p14,b.op1,b.n0,fee,b.p15,b.n1]
  · linarith only[cut,b.p9,fee,b.p15,b.op1,b.p8,mn,b.p10,b.p14,b.n3,b.p11,band.cc,p1,b.n0,band.xx,b.hz]
  · linarith only[p0,band.cc,b.p8,b.n3,mn,fee,band.xx,band.cap,b.p11,b.op1,b.p10,cut,b.p15,b.p9,b.n0,b.s,b.hz]
  · linarith only[b.n0,p1,b.n3,b.n1,b.p11,cut,band.cc,b.op3,b.p9,b.p14,mn,fee,b.p17,b.p8,band.xx]
  · linarith only[cut,b.p10,b.p15,p1,b.n3,b.p9,band.xx,b.n0,b.p17,b.op1,mn,band.cc,fee,b.short39,b.hz]
  · linarith only[p1,b.p15,b.n1,b.n0,b.p8,b.p10,band.cc,b.op1,cut,fee,band.cap,b.p11,band.xx,mn,b.hz,p0,b.p9]
end
section
theorem caseF64x60 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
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
  have capF64xrange0:=prices ⟨100972026619,33011854818,-173526656631,47026732101,56888012530,1378338258,-19642462629,0,16950227129,0,0,5000000000030,-39273071458,0,2755673280,0,941679285⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capF64xrange0⟩
  norm_num[Line53.total,Line53.offset] at capF64xrange0
  have capF64xvolume0:=prices ⟨579838923386,377357648398,-541524743049,193870064954,254041220718,-447911284570,-83017302607,0,70186543627,0,0,5000000000030,-166853294554,0,12268727166,0,4022087650⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capF64xvolume0⟩
  norm_num[Line53.total,Line53.offset] at capF64xvolume0
  have morep1:=prices ⟨8186985563,5639395749,-15499543981,3424335887,4325441463,-5608355842,-1454629231,0,1277209468,3028553444,0,279847852,-2944849275,2120,197324002,0,73195494⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF64y60p1⟩
  norm_num[Line53.total,Line53.offset] at morep1
  have crs3:=extra.1
  have endcross:=extra.2
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.p9,b.p17,b.p15,fee,band.cc,b.p11,mn,b.op3,p0,b.n0,b.p10,capF64xrange0,b.p8,b.n3,b.hz]
    · linarith only[band.cap,b.p14,b.n1,fee,b.p8,b.n0,band.cc,b.p9,b.p11,mn,b.p10,b.short39,morep1,b.p17,b.p15]
    · linarith only[band.cc,p1,b.p15,b.n0,b.p9,b.r0,b.s,b.p10,mn,b.n3,b.p17,b.p16,b.op1,b.p11,b.n1,fee,band.cap]
    · linarith only[b.p10,band.cap,b.p9,morep1,b.p8,b.p17,mn,b.p11,band.cc,fee,b.n0,capF64xrange0,b.short39,b.p15,b.n3]
    · linarith only[b.p10,morep1,fee,mn,b.op1,b.n1,band.cc,b.p11,b.p14,b.n3,b.p8,b.p17,b.p9,b.p15,b.n0,band.cap]
    · linarith only[b.n0,crs3,b.r0,b.n3,b.p11,b.n1,fee,p1,morep1,b.p10,mn,band.cc,b.p9,b.p15,band.cap,b.p8,b.p16]
    · linarith only[b.op1,mn,b.n3,b.r0,b.p16,b.p9,b.p17,b.n0,band.cap,fee,capF64xrange0,b.cor,b.p15,p1,b.p10,b.p11,band.cc]
    · linarith only[b.p10,b.p9,capF64xrange0,b.p11,mn,band.cc,b.p17,b.n3,fee,b.p8,b.n0,b.op1,b.p15,b.hz,p0]
    · linarith only[band.cc,b.n0,b.r0,b.p9,b.p10,b.p11,morep1,p0,band.cap,b.p15,b.p16,b.op1,b.n3,mn,fee,b.n1,b.p17]
    · linarith only[capF64xvolume0,b.p16,b.op1,b.n1,b.p17,mn,b.r0,fee,b.p9,b.n0,b.p14,b.n3,band.cc,b.p11,b.hz]
    · linarith only[mn,b.p15,fee,b.p11,b.op1,band.cap,b.p8,p0,b.p17,morep1,band.cc,b.p9,b.p10,b.n0,b.n1,b.hz]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[band.cc,b.p8,b.p15,b.p17,b.n3,b.p11,b.p10,fee,mn,b.op1,capF64xrange0,b.p9,b.n0,p0,b.hz]
  · linarith only[b.p11,band.cc,b.p9,morep1,mn,b.p8,b.p14,b.p10,fee,b.p17,b.n1,band.cap,b.p15,b.op1,b.n0,b.hz]
  · linarith only[b.n3,p1,b.p15,band.cc,fee,b.s,mn,b.n0,b.p9,band.cap,b.p17,b.n1,b.p11,b.op1,b.r0,b.p10,b.p16]
  · linarith only[b.p14,band.cc,b.p9,fee,b.p15,b.p11,p0,b.op1,b.p17,mn,b.p8,b.n1,b.p10,b.hz,b.n3]
  · linarith only[cut,b.p10,b.p15,capF64xrange0,p1,band.cc,b.p8,b.op1,b.p9,b.n0,b.n1,b.p11,band.cap,mn,fee,p0]
  · linarith only[band.cap,cut,b.n1,b.p15,b.p8,b.s,b.p9,fee,endcross,mn,b.p11,band.cc,b.n0,p1,crs3,b.p10]
  · linarith only[b.op1,fee,b.p10,capF64xrange0,cut,b.cor,b.n0,mn,b.p11,p1,b.p8,b.p15,band.cap,b.n3,band.cc,b.p9]
  · linarith only[cut,b.n0,capF64xrange0,fee,b.p8,b.p9,mn,b.p15,b.p10,b.op1,b.hz,b.n3,p0,b.p11,band.cc]
  · linarith only[cut,fee,morep1,b.op1,b.p17,b.p15,b.p9,p0,b.n0,band.cap,mn,band.cc,b.n1,b.n3,b.p10]
  · linarith only[cut,b.p17,b.p11,b.n0,mn,capF64xvolume0,b.op1,band.cc,fee,b.n1,b.p9,b.n3,b.hz,b.p8]
  · linarith only[b.n0,b.p15,band.cc,b.n1,b.op1,fee,b.p14,b.p8,b.p11,b.p9,p0,mn,b.p10,cut,b.hz]
end
section
theorem caseA128x60 {P:ℤ} (hp:128≤P) (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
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
  · linarith only[b.p17,b.n0,b.p10,b.n3,b.p8,b.p9,b.p11,b.p15,b.s,p0,mn,band.cc,band.cap,b.short39,fee,pp]
  · linarith only[b.short39,b.p15,b.p8,b.n0,mn,fee,b.p17,b.p11,band.cap,p0,b.p9,b.s,b.n1,band.cc,b.p10,pp]
  · linarith only[b.n3,b.s,b.op1,fee,b.p8,b.p10,b.n0,b.p9,b.p17,b.n1,mn,b.p11,p1,b.p15,band.cc,pp]
  · linarith only[b.n3,p0,b.n0,b.s,band.cc,b.p10,b.short39,b.p17,b.p11,b.p8,b.p15,fee,band.cap,mn,b.p9,pp]
  · linarith only[band.cc,b.p10,b.p15,b.op1,fee,b.n0,b.p9,b.p17,b.s,band.cap,b.n1,mn,p0,b.p8,b.n3,b.p11,pp]
  · linarith only[b.p11,fee,b.n3,b.p17,band.cc,mn,b.p8,b.p9,b.p15,b.p10,b.op1,b.s,b.n0,b.n1,p1,pp]
  · linarith only[b.s,b.n1,b.op3,b.n3,b.p15,b.p11,band.cc,b.n0,b.p8,b.p17,b.p9,fee,mn,p1,b.p10,pp]
  · linarith only[band.cc,b.n3,band.cap,mn,b.p11,b.short39,b.n0,b.p17,p0,b.p15,fee,b.s,b.p9,b.p10,b.p8,pp]
  · linarith only[b.n3,band.xx,b.p9,p2,fee,b.p11,b.op1,b.p16,band.cc,b.p17,b.n0,mn,b.n1,b.r0,p1,b.hz,pp]
  · linarith only[b.op1,b.n1,b.p11,p2,b.p16,band.cc,b.p14,b.p9,b.n3,b.r0,fee,band.xx,b.n0,b.p17,mn,b.hz,pp]
  · linarith only[b.n1,b.p17,p0,p2,fee,band.xx,mn,b.op1,band.cap,b.p9,b.p10,b.p15,band.cc,b.p8,b.p11,b.n0,b.hz,pp]
end
section
theorem caseA32x60 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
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
  have morep2:=prices ⟨11333980897,7062372641,-23117747681,5498093153,6060786048,-4496522920,-1303742090,122730103,3166587237,0,0,588293430,-5244761934,1519963994,361214843,0,253326979⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rA32y60p2⟩
  norm_num[Line53.total,Line53.offset] at morep2
  simp only[Fee53] at fee
  constructor
  · linarith only[mn,morep2,b.p10,b.p11,b.p17,b.n3,b.n0,band.cc,b.p8,b.p15,fee,b.s,b.p9,b.hz,b.op1]
  · linarith only[band.cc,b.p15,b.p10,b.p11,fee,mn,b.p8,b.s,b.p17,b.n0,morep2,b.op3,b.n1,b.short39,b.p9]
  · linarith only[mn,fee,b.p15,b.n3,b.s,b.n1,p1,b.n0,b.p17,b.p11,b.p10,b.op3,b.p9,band.cc,b.p8]
  · linarith only[b.p15,b.p8,band.cc,p0,b.p11,b.s,b.n0,b.n3,b.p17,mn,fee,b.op1,band.cap,b.hz,b.p10,b.p9]
  · linarith only[b.s,band.cap,b.p11,p0,b.p15,b.n1,b.p9,mn,b.op1,b.p10,b.p8,b.p17,p1,band.cc,b.n0,fee]
  · linarith only[b.p17,b.n1,b.p10,b.op1,b.p15,b.s,b.n0,b.p8,b.p9,band.cc,mn,fee,b.p11,b.n3,p1]
  · linarith only[b.p8,p0,b.p11,b.n3,b.s,b.p15,b.p10,b.p9,b.op1,b.n0,mn,p1,band.cc,band.cap,fee,b.p17]
  · linarith only[b.p9,fee,band.cc,b.s,b.p8,short41b,b.p11,b.r0,morep2,b.op1,b.n0,b.p16,b.n3,b.p10,mn,b.p15]
  · linarith only[band.cap,band.xx,p0,b.p9,b.r0,fee,b.n1,b.p17,mn,b.p11,p2,b.n0,band.cc,b.p16,p1,b.op1,b.hz]
  · linarith only[b.n0,mn,b.n3,band.cc,b.p11,b.p13,b.r1,band.xx,b.r0,b.p9,b.p16,b.op1,b.n1,fee,band.cap,p0,b.hz,p2]
  · linarith only[b.p15,p2,mn,b.p10,b.p9,b.p11,b.p8,p0,b.n1,band.cc,fee,b.n0,band.cap,band.xx,b.op1,b.p17,b.hz]
end
section
theorem caseE32x60 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (b:Plain53 x z) (ri:wall1RowIII x) (le:lossEven72 x)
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
  have capE32bhigh00:=prices ⟨142905190736,124154211771,-248308418400,71801808296,52352401995,-28884083739,-71103381000,9375489483,17510975785,46214534016,0,5000000000030,361051247,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,capE32bhigh00⟩⟩
  norm_num[Line53.total,Line53.offset] at capE32bhigh00
  have capE32blow05:=prices ⟨97949497802,18182244192,-103043629120,49390202967,36437798934,-79767253590,-48559293395,6060747211,8254961471,0,0,5000000000030,3323635768,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,capE32blow05⟩⟩
  norm_num[Line53.total,Line53.offset] at capE32blow05
  have capE32brange00:=prices ⟨171386397145,22661534642,-298692603210,86196913004,63149389692,-38264899126,-85189482701,21418653858,21092616016,122514265799,0,5000000000030,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,capE32brange00⟩⟩
  norm_num[Line53.total,Line53.offset] at capE32brange00
  have capE32xden0:=prices ⟨137222693907,60765281940,-78126787753,67442783509,43069896004,20,-62434655406,-3672626775,14394019009,24706761946,0,5000000000030,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,capE32xden0⟩⟩
  norm_num[Line53.total,Line53.offset] at capE32xden0
  have morep2:=prices ⟨28788011155,18930558093,-31951037070,10621744958,8308796775,-7895739655,-10827504612,1268911596,2724471732,3897898953,0,960,2120,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,rE32y60p2⟩⟩
  norm_num[Line53.total,Line53.offset] at morep2
  have crs3:=extra.1
  have endcross:=extra.2
  simp only[Fee53] at fee
  constructor
  · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[b.r0,b.p9,b.p11,b.p16,p0,b.n3,i1,mn,b.n0,b.r2,band.cap,b.op1,capE32brange00,band.cc,b.p13,b.p17]
    · linarith only[i0,b.p13,b.p11,band.cc,b.r0,p0,b.p16,b.p17,b.p9,b.n0,b.n3,b.r1,mn,i2,b.op1,b.hz]
    · linarith only[b.p13,b.p17,i0,b.n0,b.op1,b.p16,b.r0,b.n3,p0,i2,band.cc,b.r1,b.hz,b.p9,b.p11,mn]
    · linarith only[b.p17,b.p13,b.n3,b.r1,b.n0,i2,b.p11,b.op1,mn,b.p16,p0,b.p9,i0,b.r0,band.cc,b.hz]
    · linarith only[band.cc,b.p13,mn,b.p17,b.n0,b.p16,b.r1,b.p11,b.r0,i2,b.p9,p0,i0,b.op1,b.hz,b.n3]
    · linarith only[b.n0,capE32blow05,b.p16,b.p9,b.op1,b.r0,mn,band.cc,b.p13,p2,i0,b.r2,b.s,b.p11,b.p17]
  · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[capE32bhigh00,b.p16,b.p8,b.p17,b.p14,b.op1,i2,b.p11,b.p9,mn,band.cc,b.r2,b.p13,b.hz,b.n0,b.n1]
    · linarith only[i0,b.p9,i2,p0,b.p17,b.p11,b.r0,b.r2,b.p13,b.n0,b.p16,band.cc,b.p8,b.op1,b.hz,b.n1]
    · linarith only[p0,b.r2,b.p16,b.p11,i0,b.p8,b.p17,band.cc,b.p13,i2,b.n1,b.op1,b.r0,b.p9,b.hz,b.n0]
    · linarith only[b.p8,b.n1,b.r0,i0,b.p17,b.r2,morep2,i2,b.op1,b.p13,b.n0,band.cc,b.p16,b.p9,b.p11,b.hz]
    · linarith only[b.n0,b.p9,i2,i0,morep2,band.cc,b.op1,b.p17,b.p8,b.r0,b.p16,b.n1,b.p13,b.r2,b.p11,b.hz]
    · linarith only[band.cc,b.r0,b.p11,b.r2,b.p9,band.cap,b.n0,b.hz,b.p17,b.p13,b.p16,i0,endcross,morep2,b.n1,mn]
  · linarith only[b.p13,b.p16,b.p17,p1,band.cc,band.cap,b.n3,crs3,capE32xden0,b.p11,b.p9,b.n1,b.r0,b.r2,mn,b.n0]
  · linarith only[b.p11,b.n0,b.p17,b.n3,b.r1,b.p13,b.op1,p0,band.cc,b.p9,b.p16,band.cap,b.cor,b.p8,mn,b.hz]
  · linarith only[b.p11,b.p13,b.r0,b.r2,b.n0,b.p17,band.cap,band.cc,crs3,ri,mn,b.p9,b.n1,b.s,p0,b.p16]
  · linarith only[p0,b.p13,b.n0,b.r2,b.n3,b.p14,b.r0,band.cc,b.p9,mn,b.p17,b.p11,p1,crs3,band.cap,b.p16]
  · linarith only[b.r0,b.n0,mn,capE32xden0,b.p16,band.cap,b.p13,b.op1,band.cc,b.p11,b.r2,b.p9,le,b.p17,b.p14,p1]
  · rcases band.p32 rfl with ⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1,i2,i3⟩|i0
    · linarith only[band.cc,b.p16,capE32brange00,b.n1,b.p17,b.p9,b.r2,b.r0,mn,b.p11,b.s,b.p13,b.op1,i1,band.cap,b.n0]
    · linarith only[i2,band.cc,b.p13,i0,b.p9,b.p16,b.p11,b.n0,mn,b.r2,b.op1,b.p17,b.n3,p0,b.hz,b.r0]
    · linarith only[b.p11,b.op1,b.p9,p0,b.n3,b.r0,b.r2,band.cc,b.p16,i2,b.n0,i0,mn,b.p17,b.p13,b.hz]
    · linarith only[b.p13,mn,b.op1,b.p9,i0,b.p17,b.n3,b.p11,b.r0,i2,b.r2,p0,b.p16,b.n0,band.cc,b.hz]
    · linarith only[b.op1,b.r0,b.p9,b.r2,b.p13,b.n0,p0,b.p16,b.n3,i2,b.p11,i0,b.p17,mn,band.cc,b.hz]
    · linarith only[i0,b.p16,b.r0,b.p13,b.p9,b.r2,band.cap,b.n0,mn,b.p11,b.p17,b.op1,p0,p2,band.cc,b.hz]
  · linarith only[p1,b.p14,crs3,b.p16,b.p9,band.cap,morep2,b.p17,b.r3,b.n1,b.p13,b.n0,b.hz,band.cc,p2]
  · linarith only[b.r3,b.p14,p2,b.p17,band.cc,b.n0,b.p16,p0,b.p9,p1,band.cap,b.p13,b.op1,b.n3,b.hz]
  · linarith only[morep2,mn,b.p16,p2,band.cc,b.p15,b.p11,b.p17,b.n0,b.r0,b.p10,b.n1,b.p9,band.cap,b.op1,b.hz]
end
section
theorem caseE128x60 {P:ℤ} (hp:128≤P) (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (b:Plain53 x z) (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE128x0x60 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE128x1x60 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  have capE128xhigh0:=prices ⟨156454354810,117436946482,-252844500612,72275809549,54146441848,-37005241756,-72313733422,0,17689503188,19072026015,0,5000000000030,374706749,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,capE128xhigh0 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at capE128xhigh0
  have capE128xrange0:=prices ⟨196752725270,50175897709,-328442713117,99024549877,72640226339,-45106279261,-97728173952,0,23432095261,21376720892,0,5000000000030,501764667,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,capE128xrange0 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at capE128xrange0
  have capE128xvolume0:=prices ⟨1398808863183,1063755295610,-1170381883280,560419605425,418725617866,-443626074222,-558753365551,0,136898754634,0,0,5000000000030,1645282742,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,capE128xvolume0 hp⟩⟩
  norm_num[Line53.total,Line53.offset] at capE128xvolume0
  simp only[Fee53] at fee
  constructor
  · linarith only[b.n0,b.n3,b.p14,b.r2,b.p10,capE128xrange0,b.op1,b.p16,band.cc,band.cap,b.p11,b.p9,b.p13,b.p15,b.s,b.p17,b.hz,pp]
  · linarith only[b.r2,band.cc,b.short39,b.p17,mn,b.r0,capE128xhigh0,b.n1,b.s,b.p11,b.p16,b.p9,b.n0,b.p13,band.cap,pp]
  · linarith only[b.cor,b.r0,b.p16,b.r1,b.p11,b.op1,b.n3,b.p13,mn,p1,band.cc,band.cap,b.n0,b.n1,b.p17,b.hz,pp]
  · linarith only[b.n0,b.p11,b.op3,b.n3,b.p16,band.cc,mn,b.r2,b.p14,p0,b.p9,b.p17,b.p13,b.r0,b.hz,pp]
  · linarith only[b.r0,b.n1,b.p16,capE128xhigh0,b.p17,b.r2,b.s,b.p13,b.op1,b.n0,b.p9,b.p11,band.cap,band.cc,mn,b.n3,pp]
  · linarith only[b.p11,b.n1,b.p17,p0,b.n3,b.op1,band.cap,b.r0,b.n0,b.r1,b.p13,b.p16,mn,p1,band.cc,b.hz,pp]
  · linarith only[b.p17,b.n0,b.p14,band.cap,b.p13,b.op1,p1,b.n3,p0,b.p16,b.r2,band.cc,b.p11,mn,b.r0,b.hz,pp]
  · linarith only[b.s,band.cap,mn,b.r0,b.p13,b.p17,b.n3,b.p9,b.p11,b.op1,b.p16,band.cc,b.n0,b.r2,capE128xrange0,b.hz,pp]
  · linarith only[b.p14,band.cc,b.n1,p0,b.r3,b.p13,b.p9,b.n3,b.p11,b.p17,b.p16,b.n0,b.r2,b.op1,ri,pp]
  · linarith only[b.p9,b.n1,b.n0,b.p16,b.p14,b.op1,mn,capE128xvolume0,band.cc,b.p13,b.p17,b.hz,b.r3,p0,pp]
  · linarith only[b.p8,band.cap,mn,b.p17,b.n0,b.op1,b.r0,capE128xhigh0,b.p11,band.cc,b.p16,p0,b.n1,b.p9,b.hz,pp]
end
section
theorem caseA64x60 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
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
  have capA64xhigh0:=prices ⟨24200945711,24200945711,-81816386468,19409894392,21498299933,-16707250073,-4791049879,0,11772878442,31571788781,0,5000000000030,-18468063016,5650981650,1085152274,0,941830275⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capA64xhigh0⟩
  norm_num[Line53.total,Line53.offset] at capA64xhigh0
  have capA64xrange0:=prices ⟨93704957989,29511250341,-166517349865,48650525146,51087512130,-53747427141,-12095708898,0,28364683779,50299122433,0,5000000000030,-44429162771,13786708225,2597885611,0,2269174702⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capA64xrange0⟩
  norm_num[Line53.total,Line53.offset] at capA64xrange0
  have capA64xvolume0:=prices ⟨506703406920,283691944819,-450436913375,204035112161,170935735510,-374970846570,-79656831218,0,25864559753,0,0,5000000000030,-127562800648,19830500882,11347776052,14133763461,2848368711⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact capA64xvolume0⟩
  norm_num[Line53.total,Line53.offset] at capA64xvolume0
  simp only[Fee53] at fee
  constructor
  · linarith only[p0,mn,fee,b.p11,b.p17,b.p9,band.cc,b.p8,b.n0,b.p15,b.p10,b.n3,b.op1,b.hz,band.cap,capA64xhigh0]
  · linarith only[b.op1,capA64xhigh0,b.n1,mn,b.p8,fee,b.p10,b.n0,b.p11,b.p9,band.cap,band.cc,p0,b.p17,b.hz,b.p15]
  · linarith only[b.n0,mn,b.p8,b.n1,fee,b.op1,b.p17,b.p15,b.s,b.p11,band.cc,b.n3,b.p9,b.p10,p1]
  · linarith only[band.cc,b.p15,b.p11,mn,p0,b.op1,b.n3,capA64xhigh0,band.cap,b.p17,b.p10,fee,b.n0,b.p9,b.hz,b.p8]
  · linarith only[capA64xhigh0,b.p8,band.cc,band.cap,p1,p0,mn,b.p15,b.p17,b.p10,b.p9,b.p11,b.n1,fee,b.op1,b.n0]
  · linarith only[b.n3,b.p11,b.n0,mn,b.n1,b.p10,b.p9,fee,b.p15,b.s,b.p17,band.cc,b.op1,p1,b.p8]
  · linarith only[fee,b.s,b.op3,b.p10,b.p17,b.p9,b.p15,b.n1,p1,b.n0,b.n3,b.p11,band.cc,mn,b.p8]
  · linarith only[b.op1,b.p11,b.p17,b.p10,capA64xrange0,b.n3,mn,p0,band.cc,fee,band.cap,b.p9,b.p15,b.n0,b.hz,b.p8]
  · linarith only[b.p10,band.cc,b.r0,b.n3,b.n1,b.op1,p1,b.p16,mn,p0,fee,b.p11,b.p9,b.p17,b.n0,b.p15]
  · linarith only[b.p9,band.cc,b.p14,b.p13,b.op1,b.n0,b.n1,fee,b.p11,b.r1,capA64xvolume0,mn,b.r0,b.n3,band.xx,b.hz,b.p16]
  · linarith only[b.p14,b.n0,b.p11,b.op1,b.p10,p0,mn,fee,b.p15,b.p9,band.cc,b.p17,b.n1,b.p8,b.hz]
end
section
theorem caseE64x60 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (b:Plain53 x z) (ri:wall1RowIII x) (le:lossEven72 x)
  (w:Witness53 .even 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  simp only[wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨483223508,166051726,-462289094,139969942,103175996,-108719589,-138795598,19867225,33361410,0,0,5000000000,767165,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE64x0x60⟩⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1005517523,676406247,-717060416,356120739,240905212,-95763555,-339661358,-22444583,82296805,0,0,5000000000,20,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,siteE64x1x60⟩⟩
  norm_num[Line53.total,Line53.offset] at p1
  have capE64bvolume03:=prices ⟨1386309820742,1038894548015,-1160404832509,553297455446,417454545635,-902609454525,-553739636583,68142545455,137092803036,669882181819,0,5000000000030,200,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,capE64bvolume03⟩⟩
  norm_num[Line53.total,Line53.offset] at capE64bvolume03
  have capE64bvolume05:=prices ⟨1370584617945,1028995806756,-1147981073397,542813986914,417454545635,-894746853126,-548497902317,65521678322,126748747092,0,0,5000000000030,10344056145,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,capE64bvolume05⟩⟩
  norm_num[Line53.total,Line53.offset] at capE64bvolume05
  have capE64xrange0:=prices ⟨198748649568,51740352815,-329910072483,100700341979,72178130983,-23079965276,-98048306149,0,22510176674,0,0,5000000000030,991552375,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,capE64xrange0⟩⟩
  norm_num[Line53.total,Line53.offset] at capE64xrange0
  have crs3:=extra.1
  simp only[Fee53] at fee
  constructor
  · linarith only[b.p16,b.n3,b.n0,band.cc,b.p9,mn,b.p8,b.r1,b.p11,b.p13,b.op1,b.p17,b.cor,b.hz,capE64xrange0]
  · linarith only[band.cc,mn,b.p9,b.p11,b.n1,b.op1,p0,b.p14,b.r2,b.r0,b.p16,b.p13,b.p17,b.n0,b.hz]
  · linarith only[b.p14,b.p13,b.p16,p1,b.p11,b.n0,p0,b.p17,b.hz,b.r0,band.cc,mn,crs3,b.n3,b.r2]
  · linarith only[b.p8,b.n0,b.n1,capE64xrange0,b.p16,b.op1,b.p9,band.cc,mn,b.p13,b.r1,b.cor,b.p17,b.hz,b.p11]
  · linarith only[b.p17,b.p13,b.p11,b.n0,b.p14,b.p9,b.p16,band.cc,b.n1,b.op1,mn,p1,b.r0,capE64xrange0,b.r2]
  · linarith only[b.p17,b.p11,b.r0,b.p16,band.cc,b.p13,b.p14,b.r2,p0,mn,crs3,b.n1,b.n0,b.hz,p1]
  · linarith only[b.p14,b.r2,p0,b.p13,b.r0,b.p11,b.n3,band.cc,b.p16,b.p17,mn,p1,b.op1,b.r1,b.n0]
  · linarith only[b.p17,b.n3,b.p16,b.p13,b.op1,b.n0,b.r2,b.r0,band.cc,b.p11,b.p9,b.hz,b.s,capE64xrange0,mn]
  · linarith only[b.r3,b.p14,b.p17,p1,b.p16,b.n1,capE64bvolume05,band.cc,b.n0,ri,b.p9,b.p13,b.op1,p0]
  · rcases band.p64 rfl with ⟨i0,i1,i2,i3⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    · linarith only[b.p14,b.p17,b.s,b.n1,b.p13,b.op1,b.p9,i0,b.p16,band.cap,b.hz,i2,b.r3,b.n0,capE64bvolume03]
    · linarith only[b.r3,b.p9,ri,b.p16,b.n0,band.zn,b.op1,i0,p0,b.n3,b.p17,b.p13,b.hz,i2]
    · linarith only[b.p17,b.p16,b.op1,p0,b.n0,b.p13,ri,b.r3,band.cc,band.cap,i1,b.p14,capE64bvolume03,b.p9,b.hz]
    · linarith only[i2,b.n0,mn,b.n1,band.cc,b.p17,p0,b.p14,b.p9,capE64bvolume03,b.p13,b.op1,b.p16,b.r3,b.hz]
    · linarith only[b.p14,b.s,band.cc,capE64bvolume03,b.n1,b.p9,b.p17,b.p16,b.p13,b.n0,i2,i0,b.r3,b.op1,b.hz]
    · linarith only[b.p16,b.n0,capE64bvolume05,b.p17,b.r3,b.p13,b.p9,b.n1,p0,b.op1,band.cc,i0,b.p14,b.hz]
  · linarith only[p0,b.p17,b.p14,band.cc,b.r0,b.p11,b.n0,b.p16,mn,b.p9,b.n1,b.op3,b.p8,b.hz]
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 1950000
set_option maxRecDepth 6400
private theorem levels60 {P:ℤ} (lp:Levels53 P):P=32∨P=64∨128≤P:=by
 unfold Levels53 at lp
 omega
theorem stationaryCases60 {x:ℕ→ℚ} {z back:ℚ} (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (base:Core48 x z)
 (pr:Strong53 x z 0 0 back 0):Fits60 x z:=by
 have b:=base.plain53
 rcases pr with ⟨ri,le,early|⟨m,P,ne,lev,_,w⟩⟩|⟨ri,le,P,lev,_,w⟩
 ·exact (early60 short41b b ri le early).elim
 ·cases m with
  | g =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseG32x60 short41b extra b ri le w
   ·exact caseG64x60 b ri le w
   exact caseG128x60 hp short41b extra b ri le w
  | f =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseF32x60 short41b extra b ri le w
   ·exact caseF64x60 short41b extra b ri le w
   exact caseF128x60 hp short41b extra b ri le w
  | p =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseP32x60 short41b extra b ri le w
   ·exact caseP64x60 short41b extra b ri le w
   exact caseP128x60 hp short41b extra b ri le w
  | a =>
   rcases levels60 lev with rfl|rfl|hp
   ·exact caseA32x60 short41b extra b ri le w
   ·exact caseA64x60 short41b extra b ri le w
   exact caseA128x60 hp short41b extra b ri le w
  | even => exact (ne rfl).elim
 rcases levels60 lev with rfl|rfl|hp
 ·exact caseE32x60 short41b extra b ri le w
 ·exact caseE64x60 short41b extra b ri le w
 exact caseE128x60 hp short41b extra b ri le w
